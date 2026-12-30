import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
theorem exists_generalised_inverse_into_submodule {C E F : Type} [Field C] [AddCommGroup E] [Module C E] [AddCommGroup F] [Module C F] (f : E →ₗ[C] F) (S : Submodule C E) : ∃ G : F →ₗ[C] E, (∀ y, G y ∈ S) ∧ ∀ x ∈ S, f (G (f x)) = f x := by
  obtain ⟨g, hg⟩ := (f ∘ₗ S.subtype).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨S.subtype ∘ₗ G, fun y => (G y).2, fun x m => ?_⟩
  rw [LinearMap.comp_apply, show G (f x) = g ⟨_, ⟨x, m⟩, rfl⟩ from LinearMap.congr_fun hG ⟨_, ⟨x, m⟩, rfl⟩]
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, ⟨x, m⟩, rfl⟩)
variable {p : ℕ} [Fact p.Prime] {U Y I K : Type} [Group U] [TopologicalSpace U] [Group Y] [TopologicalSpace Y] {ψ θ : Pt p U}
theorem coboundaries_le_cocycles_of_continuous₃ (c : Continuous θ) : TwistedCoboundaries θ ≤ ContinuousTwistedCocycles θ := span_le.2 (by rintro _ rfl; exact mem_continuousTwistedCocycles_iff₂.2 ⟨c.sub continuous_const, fun u v => by simp; ring⟩)
omit [TopologicalSpace U] in
theorem mem_coboundaries_iff_exists_smul {c} : c ∈ TwistedCoboundaries θ ↔ ∃ a : ℂ_[p], a • (⇑θ - 1) = c := mem_span_singleton
theorem comp_mem_cocycles₂ (k : Y →* U) (c : Continuous k) {ω : Pt p Y} (e : ∀ y, θ (k y) = ω y) {v} (m : v ∈ ContinuousTwistedCocycles θ) : v ∘ k ∈ ContinuousTwistedCocycles ω := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp c, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, e]⟩
omit [TopologicalSpace U] [TopologicalSpace Y] in
theorem comp_mem_coboundaries (k : Y →* U) {ω : Pt p Y} (e : ∀ y, θ (k y) = ω y) {v} (m : v ∈ TwistedCoboundaries θ) : v ∘ k ∈ TwistedCoboundaries ω := (mem_coboundaries_iff_exists_smul.1 m).elim fun a o => mem_coboundaries_iff_exists_smul.2 ⟨a, o ▸ funext fun y => by simp [e]⟩
theorem isCupProductPrimitive_comp₃ (k : Y →* U) (ck : Continuous k) {ψ' θ' : Pt p Y} (e : ∀ y, ψ (k y) = ψ' y) (e' : ∀ y, θ (k y) = θ' y) {v c b} (h : IsCupProductPrimitive₂ ψ θ v c b) : IsCupProductPrimitive₂ ψ' θ' (v ∘ k) (c ∘ k) (b ∘ k) := ⟨h.1.comp ck, fun a b => by simp [h.2, e, e']⟩
theorem isCupProductPrimitive_sum {J : Type} (s : Finset J) {v c b : J → U → ℂ_[p]} {v' c'} (h : ∀ j ∈ s, IsCupProductPrimitive₂ ψ θ (v j) (c j) (b j)) (e : ∀ x y, ∑ j ∈ s, v j x * c j y = v' x * c' y) : IsCupProductPrimitive₂ ψ θ v' c' (∑ j ∈ s, b j) :=
  ⟨by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun j m => (h j m).1, fun x y => by
    simp only [Finset.sum_apply, Finset.sum_congr rfl fun j m => (h j m).2 x y, Finset.sum_add_distrib, ← Finset.mul_sum, mul_right_comm _ (θ x), ← Finset.sum_mul, e]⟩
theorem exists_normalised_cupProductPrimitive (c1 : Continuous ψ) (c2 : Continuous θ) (n1 : ψ ≠ 1) (n2 : θ ≠ 1) (ex : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles θ, ∃ b, IsCupProductPrimitive₂ ψ θ v c b) : ∃ S : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] U → ℂ_[p],
    (∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles θ, IsCupProductPrimitive₂ ψ θ v c (S v c)) ∧ (∀ c, S (⇑ψ - 1) c + c ∈ TwistedCoboundaries (ψ * θ)) ∧ ∀ v, S v (⇑θ - 1) = v * θ := by
  let F : Submodule ℂ_[p] (U → ℂ_[p]) := ⟨⟨⟨{b | Continuous b}, Continuous.add⟩, continuous_zero⟩, fun _ _ h => Continuous.const_smul h _⟩
  let δ : (U → ℂ_[p]) →ₗ[ℂ_[p]] U × U → ℂ_[p] := ⟨⟨fun b x => b (x.1 * x.2) - b x.1 - ψ x.1 * θ x.1 * b x.2, fun _ _ => funext fun _ => by simp; ring⟩, fun _ _ => funext fun _ => by simp; ring⟩
  let κ : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] U × U → ℂ_[p] := LinearMap.mk₂ _ (fun v c x => v x.1 * θ x.1 * c x.2) (fun _ _ _ => funext fun _ => by simp; ring) (fun _ _ _ => funext fun _ => by simp; ring)
    (fun _ _ _ => funext fun _ => by simp; ring) fun _ _ _ => funext fun _ => by simp; ring
  obtain ⟨G, g1, g2⟩ := exists_generalised_inverse_into_submodule δ F
  have k : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles θ, IsCupProductPrimitive₂ ψ θ v c (G (κ v c)) := fun v m c n => by
    obtain ⟨b, o⟩ := ex v m c n
    have e := g2 b o.1
    rw [show δ b = κ v c from funext fun x => by simp [δ, κ, o.2]; ring] at e
    exact ⟨g1 _, fun x y => by
      have : G (κ v c) (x * y) - G (κ v c) x - ψ x * θ x * G (κ v c) y = v x * θ x * c y := congrFun e (x, y)
      linear_combination this⟩
  obtain ⟨l, e1⟩ := exists_linearMap_sub_one_eq_one n1
  obtain ⟨m, e2⟩ := exists_linearMap_sub_one_eq_one n2
  let a : End ℂ_[p] (U → ℂ_[p]) := 1 - l.smulRight (⇑ψ - 1)
  let b : End ℂ_[p] (U → ℂ_[p]) := 1 - m.smulRight (⇑θ - 1)
  have a0 : a (⇑ψ - 1) = 0 := by rw [LinearMap.sub_apply, LinearMap.smulRight_apply, e1, one_smul]; exact sub_self _
  have b0 : b (⇑θ - 1) = 0 := by rw [LinearMap.sub_apply, LinearMap.smulRight_apply, e2, one_smul]; exact sub_self _
  obtain ⟨S, hS⟩ : ∃ S : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] U → ℂ_[p], ∀ v c, S v c = G (κ (a v) (b c)) - l v • b c + m c • (v * θ) :=
    ⟨(κ.compl₁₂ a b).compr₂ G - l.smulRight b + (m.smulRight (LinearMap.mulRight _ ⇑θ)).flip, fun _ _ => rfl⟩
  refine ⟨S, fun v o c u => ?_, fun c => mem_coboundaries_iff_exists_smul.2 ⟨m c, ?_⟩, fun v => by rw [hS, b0, e2, map_zero, map_zero, smul_zero, sub_zero, zero_add, one_smul]⟩
  · have u' : b c ∈ ContinuousTwistedCocycles θ := sub_mem u (smul_mem _ _ (coboundaries_le_cocycles_of_continuous₃ c2 (sub_one_mem_coboundaries _)))
    have := k (a v) (sub_mem o (smul_mem _ _ (coboundaries_le_cocycles_of_continuous₃ c1 (sub_one_mem_coboundaries _)))) (b c) u'
    rw [hS]
    refine ⟨(this.1.sub ((mem_continuousTwistedCocycles_iff₂.1 u').1.const_smul _)).add (((mem_continuousTwistedCocycles_iff₂.1 o).1.mul c2).const_smul _), fun x y => ?_⟩
    replace this := this.2 x y
    generalize G (κ (a v) (b c)) = B at this ⊢
    simp [a, b, (mem_continuousTwistedCocycles_iff₂.1 o).2, (mem_continuousTwistedCocycles_iff₂.1 u).2] at this ⊢
    linear_combination this
  · rw [hS, a0, e1, LinearMap.map_zero₂, map_zero]
    funext y
    simp [b]; ring
omit [TopologicalSpace Y] in
theorem mem_coboundaries_of_sum_comp_mem [Fintype I] {θ : I → Pt p U} (i : θ.Injective) (j : Y →* U) (n : j.range.Normal) {ω : Pt p Y} (n1 : ω ≠ 1) {z : I → U → ℂ_[p]} (m : ∀ η, z η ∈ ContinuousTwistedCocycles (θ η)) (s : ∀ η, (θ η).comp j ≠ ω → z η = 0)
    (h : ∑ η, z η ∘ j ∈ TwistedCoboundaries ω) (η) : z η ∈ TwistedCoboundaries (θ η) := by
  obtain ⟨a, h⟩ := mem_coboundaries_iff_exists_smul.1 h
  obtain ⟨y0, n1⟩ := DFunLike.ne_iff.1 n1
  replace n1 : ω y0 - 1 ≠ 0 := sub_ne_zero.2 n1
  by_cases e : (θ η).comp j = ω; swap
  · rw [s η e]; exact zero_mem _
  have cj : ∀ {θ : Pt p U} {c}, c ∈ ContinuousTwistedCocycles θ → ∀ g x, c (g * x * g⁻¹) = θ g * c x - c g * (θ x - 1) := fun {θ c} m g x => by
    have := (mem_continuousTwistedCocycles_iff₂.1 m).2 (g * x * g⁻¹) g
    rw [inv_mul_cancel_right, (mem_continuousTwistedCocycles_iff₂.1 m).2 g x, map_mul, map_mul, mul_right_comm (θ g), ← map_mul, mul_inv_cancel, map_one] at this
    linear_combination -this
  have k : ∀ g y, ∑ η, θ η g * z η (j y) = (a + ∑ η, z η g) * (ω y - 1) := fun g y => by
    obtain ⟨u, hu⟩ := n.conj_mem _ ⟨y, rfl⟩ g
    have := congrFun h u
    have w : ω u = ω y := by rw [← e, MonoidHom.comp_apply, hu, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]; rfl
    simp only [Finset.sum_apply, Function.comp, hu, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, w, smul_eq_mul] at this
    rw [add_mul, this, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases e : (θ η).comp j = ω
    · rw [cj (m η), ← e]; simp
    · simp [s η e]
  have f : ∀ y, z η (j y) * (ω y0 - 1) - z η (j y0) * (ω y - 1) = 0 := fun y => Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom U ℂ_[p]).comp θ i) (fun η => z η (j y) * (ω y0 - 1) - z η (j y0) * (ω y - 1)) (funext fun g => by
    have := congrArg₂ (· * (ω y0 - 1) - · * (ω y - 1)) (k g y) (k g y0)
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib] at this
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun η _ => by simp; ring).trans (this.trans (by simp; ring))) η
  refine mem_coboundaries_iff_exists_smul.2 ⟨z η (j y0) / (ω y0 - 1), funext fun g => ?_⟩
  obtain ⟨u, hu⟩ := n.conj_mem _ ⟨y0, rfl⟩ g
  have w : ω u = ω y0 := by rw [← e, MonoidHom.comp_apply, hu, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]; rfl
  have := f u
  rw [hu, cj (m η), w, show θ η (j y0) = ω y0 from DFunLike.congr_fun e y0, ← sub_mul, mul_eq_zero] at this
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  field_simp
  linear_combination this.resolve_right n1
theorem mem_adjoin_range_iff_exists_finsupp {C F : Type} [Field C] [AddCommGroup F] [Module C F] [Group K] (a : K →* End C F) {b} : b ∈ Algebra.adjoin C (Set.range a) ↔ ∃ β : K →₀ C, (β.sum fun k c => c • a k) = b := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange, Finsupp.mem_span_range_iff_exists_finsupp]
variable [Group K] {σ : K → U → U} {a : K →* End ℂ_[p] (U → ℂ_[p])} (ha : ∀ k c, a k c = c ∘ σ k)
include ha
omit [TopologicalSpace U] [Group U] in
theorem isStableSubspace_adjoin_iff {T} : isStableSubspace (Algebra.adjoin _ (Set.range a)) T ↔ ∀ k ∈ Set.range σ, ∀ c ∈ T, c ∘ k ∈ T :=
  ⟨by rintro h _ ⟨k, rfl⟩ c m; exact ha k c ▸ h _ (Algebra.subset_adjoin ⟨k, rfl⟩) c m, fun h r m x o => by
    obtain ⟨β, rfl⟩ := (mem_adjoin_range_iff_exists_finsupp a).1 m
    rw [Finsupp.sum, LinearMap.sum_apply]
    exact sum_mem fun k _ => smul_mem _ _ (ha k x ▸ h _ ⟨k, rfl⟩ x o)⟩
theorem isSimpleStep_of_isSimpleStep_adjoin {T' T} (l : TwistedCoboundaries θ ≤ T') (u : T ≤ ContinuousTwistedCocycles θ) (h : isSimpleStep₂ (Algebra.adjoin _ (Set.range a)) T' T) : IsSimpleStep₃ (Set.range σ) θ T' T :=
  ⟨⟨l, h.2.2.1.le.trans u, (isStableSubspace_adjoin_iff ha).1 h.1⟩, ⟨l.trans h.2.2.1.le, u, (isStableSubspace_adjoin_iff ha).1 h.2.1⟩, h.2.2.1, fun X s => h.2.2.2 X ((isStableSubspace_adjoin_iff ha).2 s.2.2)⟩
def g8n (N : Set (U → U)) (ψ : Pt p U) : Prop := ∀ S' S, IsSimpleStep₃ N ψ S' S → ¬ yk N ψ S ≤ S'
variable (s1 : IsStableCocycleSubmodule (Set.range σ) ψ (ContinuousTwistedCocycles ψ) ∧ IsStableCocycleSubmodule (Set.range σ) ψ (TwistedCoboundaries ψ)) (s2 : IsStableCocycleSubmodule (Set.range σ) θ (ContinuousTwistedCocycles θ) ∧ IsStableCocycleSubmodule (Set.range σ) θ (TwistedCoboundaries θ)) [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles θ)] (nt : g8n (Set.range σ) ψ)
include s1 nt
include s2 in
theorem exists_separating_of_onlyTrivialCommonConstituent (d : OnlyTrivialCommonConstituent (Set.range σ) ψ θ) : ∃ b ∈ Algebra.adjoin ℂ_[p] (Set.range a), (∀ x ∈ ContinuousTwistedCocycles θ, b x ∈ TwistedCoboundaries θ) ∧ ∀ x ∈ ContinuousTwistedCocycles ψ, b x - x ∈ TwistedCoboundaries ψ :=
  exists_separating_element_of_ann_ne ((isStableSubspace_adjoin_iff ha).2 s2.2.2.2) ((isStableSubspace_adjoin_iff ha).2 s2.1.2.2) s2.1.1 ((isStableSubspace_adjoin_iff ha).2 s1.2.2.2) ((isStableSubspace_adjoin_iff ha).2 s1.1.2.2) s1.1.1 fun T' T X' X l u c l' u' c' h =>
    nt _ _ (isSimpleStep_of_isSimpleStep_adjoin ha l u c) (d _ _ _ _ (isSimpleStep_of_isSimpleStep_adjoin ha l u c) (isSimpleStep_of_isSimpleStep_adjoin ha l' u' c') (Set.ext fun b => and_congr_right fun m => by
      choose f hf using fun k : b.support => m k.2
      have := h (∑ k : b.support, b k • a (f k)) (sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f k))) _)
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, ha, hf, Finsupp.sum, ← Finset.sum_coe_sort b.support] using this))
theorem exists_mem_adjoin_annihilating_constants : ∃ b ∈ Algebra.adjoin ℂ_[p] (Set.range a), (∀ x ∈ span ℂ_[p] {(1 : U → ℂ_[p])}, b x ∈ (⊥ : Submodule ℂ_[p] _)) ∧ ∀ x ∈ ContinuousTwistedCocycles ψ, b x - x ∈ TwistedCoboundaries ψ :=
  have f : ∀ k : U → U, ∀ x ∈ span ℂ_[p] {(1 : U → ℂ_[p])}, x ∘ k = x := fun k x m => (mem_span_singleton.1 m).elim fun _ o => o ▸ rfl
  exists_separating_element_of_ann_ne ((isStableSubspace_adjoin_iff ha).2 fun k _ x m => by rw [m]; rfl) ((isStableSubspace_adjoin_iff ha).2 fun k _ x m => (f k x m).symm ▸ m) bot_le ((isStableSubspace_adjoin_iff ha).2 s1.2.2.2) ((isStableSubspace_adjoin_iff ha).2 s1.1.2.2) s1.1.1 fun T' T X' X l u c _ u' _ h =>
    nt _ _ (isSimpleStep_of_isSimpleStep_adjoin ha l u c) (sup_le l (span_le.2 (by
      rintro _ ⟨_, ⟨k, rfl⟩, x, m, rfl⟩
      simpa [ha] using (h (a k - 1) (sub_mem (Algebra.subset_adjoin ⟨k, rfl⟩) (one_mem _))).2 (fun y o => by simp [ha, f _ y (u' o)]) x m)))
end ProPGrothendieck.VirtuallySolubleAction

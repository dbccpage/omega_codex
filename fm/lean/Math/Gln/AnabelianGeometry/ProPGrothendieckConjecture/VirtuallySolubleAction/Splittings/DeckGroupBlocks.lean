import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.HullBrackets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {V W O O' : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W]
theorem comp_mem_commonKernelOfForms_killingRegularForms {M : Pt p V → Submodule ℂ_[p] (O → ℂ_[p])} {M' : Pt p W → Submodule ℂ_[p] (O' → ℂ_[p])} {ω : Pt p W → Pt p V} (w : isRegularPointMap ω) {k : O → O'}
    (h : ∀ χ : Pt p W, Continuous χ → ∀ c ∈ M' χ, c ∘ k ∈ M (ω χ)) {ψ c} (m : c ∈ commonKernelOfForms₂ (killingRegularForms M') ψ) : c ∘ k ∈ commonKernelOfForms₂ (killingRegularForms M) (ω ψ) :=
  i2_a.2 fun _ o => i2_a.1 m _ ⟨isRegularForm_comp_isRegularPointMap w o.1 k, fun χ d e n => o.2 _ (w.1 χ d) _ (h χ d e n)⟩
theorem i2_id : isRegularPointMap (_root_.id : Pt p V → _) := ⟨fun _ => _root_.id, fun _ => _root_.id⟩
theorem comp_mem_cocycles_comp_of_continuous {k : V →* W} (c : Continuous k) {ψ : Pt p W} {v} (m : v ∈ ContinuousTwistedCocycles ψ) : v ∘ k ∈ ContinuousTwistedCocycles (ψ.comp k) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp c, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩
theorem exists_finiteOrder_and_exists_genericPoint (bf : BoundedFunctionRingProperties) [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) : (∀ R : Pt p V → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ) ∧ ∃ ψ : Pt p V, IsGenericPointOf Set.univ ψ := by
  obtain ⟨_, _, f3, n, x, χ, f4, f5, f6⟩ := f
  obtain ⟨-, a, b, -⟩ := bf p V _ x χ f3 f4 f5 f6
  exact ⟨fun R h => exists_finiteOrderCharacter_satisfying (a R h), b⟩
theorem i2_t3 [IsTopologicalGroup V] [CompactSpace V] [IsDomain (Br p (V × V))] (f : HasFreeFiniteRankHomology p (V × V)) {R : Pt p V → Prop} (h : HoldsOffThinSet R) :
    HoldsOffThinSet fun Ψ : Pt p (V × V) => R (Ψ.comp (.inl _ _)) ∧ R (Ψ.comp (.inr _ _)) ∧ R (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) :=
  Th_and_of_isDomain (i2_th (isRegularPointMap_inl_inr_mul f).1 (fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, rfl⟩) h) (Th_and_of_isDomain (i2_th (isRegularPointMap_inl_inr_mul f).2.1 (fun ψ c => ⟨ψ.comp (.snd _ _), c.comp continuous_snd, rfl⟩) h)
    (i2_th (isRegularPointMap_inl_inr_mul f).2.2 (fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, by ext; simp⟩) h))
variable [IsDomain (Br p V)] [IsNoetherianRing (Br p V)] [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))] {n : ℕ} (zc : ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p V)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles Ψ.1) = n)
include zc
omit [IsNoetherianRing (Br p V)] [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))] in
theorem saturation_cocycles_eq_of_ne_one (ψ : Pt p V) (c : Continuous ψ) (o : ψ ≠ 1) : sat ContinuousTwistedCocycles ψ = ContinuousTwistedCocycles ψ := by
  have e := sat_eq_coboundaries_sup_vs (M := ContinuousTwistedCocycles) ⟨ψ, c⟩
  have b : CocycleSectionsAlongFamily (uc p V) ≤ sc ContinuousTwistedCocycles := fun _ m => mem_sc_iff.2 ⟨m, Th_of_forall_continuous fun χ _ d => mem_zs_uc_iff.1 m ⟨χ, d⟩⟩
  have a := vs_mono₂ (vl ⟨ψ, c⟩) b
  exact (i2_sz _ ψ c).antisymm ((zc ⟨ψ, c⟩ o).1.le.trans (a.trans (le_sup_right.trans e.ge)))
omit [TopologicalSpace W] in
theorem i2_blk (t1 : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1) (j : W →* V) (L : Set (Pt p V → (W → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])) (l : ∀ f ∈ L, isRegularForm f) (b : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries (ψ.comp j) ≤ commonKernelOfForms₂ L ψ)
    {M : Fa p V} (e : ∀ ψ c, c ∈ M ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ c ∘ j ∈ commonKernelOfForms₂ L ψ) : (∀ ψ : Pt p V, Continuous ψ → sat M ψ ≤ M ψ) ∧ (HoldsOffThinSet fun ψ => M ψ ≤ sat M ψ) ∧ sat (sat M) = sat M := by
  have l' : ∀ f ∈ (fun f ψ => f ψ ∘ₗ funLeft ℂ_[p] ℂ_[p] j) '' L, isRegularForm f := by
    rintro _ ⟨f, m, rfl⟩
    exact isRegularForm_comp_isRegularPointMap i2_id (l f m) j
  have a : ∀ ψ c, c ∈ commonKernelOfForms₂ ((fun f ψ => f ψ ∘ₗ funLeft ℂ_[p] ℂ_[p] j) '' L) ψ ↔ c ∘ j ∈ commonKernelOfForms₂ L ψ := fun ψ c => by
    rw [i2_a, i2_a, Set.forall_mem_image]
    rfl
  generalize (fun f ψ => f ψ ∘ₗ funLeft ℂ_[p] ℂ_[p] j) '' L = L' at l' a
  obtain rfl : M = fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L' ψ := funext fun ψ => Submodule.ext fun c => (e ψ c).trans (and_congr_right' (a ψ c).symm)
  have b' : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ commonKernelOfForms₂ L' ψ := fun ψ c => span_le.2 (by
    rintro _ rfl
    exact (a _ _).2 (b ψ c (subset_span rfl)))
  exact ⟨fun ψ c => le_inf (i2_sz _ ψ c) (i2_sa l' b' ψ c), holdsOffThinSubset_mono (i2_e1 zc t1 l') fun _ _ _ h => h.1, sat_sat₂ fun ψ c => le_inf (twistedCoboundaries_le_cocycles c) (b' ψ c)⟩
end
section
variable {p : ℕ} [Fact p.Prime] {O U J : Type} [Fintype J] (x : J → O) [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [IsDomain (Br p O)] [IsDomain (Br p (O × O))] [IsDomain (Br p (U × U))]
theorem exists_bounded_block_sections (fO : HasFreeFiniteRankHomology p O) (fO' : HasFreeFiniteRankHomology p (O × O)) (fU' : HasFreeFiniteRankHomology p (U × U)) (td : ∀ R : Pt p O → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p O, R ψ) (td' : ∀ R : Pt p (U × U) → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p _, R ψ)
    {n : ℕ} (zc : ∀ Ψ : ContinuousCharacterPoint p O, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p O)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles Ψ.1) = n) (t0 : HoldsOffThinSet fun ψ : Pt p O => ψ ≠ 1) (j : O →* U) (hj : Continuous j) {I : Fa p O} (ss : sat I = I)
    (e2 : HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ (killingRegularForms I) ψ ≤ I ψ) {Φ₀ : Pt p (U × U)} (gp : IsGenericPointOf Set.univ Φ₀) {A D : Fa p U}
    (gD : HoldsOffThinSet fun ψ : Pt p U => ψ.comp j ≠ 1 ∧ ContinuousTwistedCocycles (ψ.comp j) ⊓ commonKernelOfForms₂ (killingRegularForms fun ψ : Pt p U => I (ψ.comp j)) ψ ≤ I (ψ.comp j) ∧ D ψ = ContinuousTwistedCocycles ψ ⊓ (I (ψ.comp j)).comap (funLeft _ _ j))
    (hA : ∀ ψ : Pt p U, Continuous ψ → ∀ v ∈ sat A ψ, v ∘ j ∈ commonKernelOfForms₂ (killingRegularForms I) (ψ.comp j)) {N : Set (O → O)} {N' : Set (U → U)} (l : ∀ k' ∈ N, ∃ k ∈ N', k ∘ j = j ∘ k') (s1 : ∀ ω : Pt p O, Continuous ω → IsStableCocycleSubmodule N ω (I ω))
    (s3 : HoldsOffThinSet fun Ψ : Pt p (O × O) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (I χ) (I (ψ * χ)))
    (sU : ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N' ψ (ContinuousTwistedCocycles ψ) ∧ IsStableCocycleSubmodule N' ψ (sat A ψ)) (s2 : ∀ ω : Pt p O, Continuous ω → IsStableCocycleSubmodule N ω (sat ContinuousTwistedCocycles ω))
    (cx : ∀ Ψ₀ : Pt p (O × O), Continuous Ψ₀ → Ψ₀.comp (.inl _ _) ≠ 1 → Ψ₀.comp (.inr _ _) ≠ 1 → Ψ₀.comp (.inl _ _) * Ψ₀.comp (.inr _ _) ≠ 1 →
      HoldsOffThinSet (fun ω : Pt p O => finrank ℂ_[p] (sat ContinuousTwistedCocycles ω) = finrank ℂ_[p] (sat ContinuousTwistedCocycles (Ψ₀.comp (.inr _ _)))) → TensorHasNoCommonConstituent N (Ψ₀.comp (.inl _ _)) (Ψ₀.comp (.inr _ _)) (sat ContinuousTwistedCocycles (Ψ₀.comp (.inr _ _))) →
      ∃ (n : ℕ) (σ : Fin n → J → J → Pt p (O × O) → O → ℂ_[p]), ∃ φ ∈ BoundedCharacterFunctions p (O × O), φ Ψ₀ ≠ 0 ∧ (∀ j a b y, (σ j a b · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ : Pt p (O × O), Continuous Ψ →
        (∀ j a b, σ j a b Ψ ∈ ContinuousTwistedCocycles (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))) ∧ (φ Ψ ≠ 0 → ∀ A C D, IsStableCocycleSubmodule N (Ψ.comp (.inl _ _)) A → IsStableCocycleSubmodule N (Ψ.comp (.inr _ _)) C → C ≤ sat ContinuousTwistedCocycles (Ψ.comp (.inr _ _)) →
          IsStableCocycleSubmodule N (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) D → (HasInvariantPrimitives N (Ψ.comp (.inl _ _)) (Ψ.comp (.inr _ _)) A (TwistedCoboundaries (Ψ.comp (.inr _ _))) C D ↔ ∀ j, ∀ v ∈ A, ∀ c ∈ C, ∑ a, ∑ b, (v (x a) * c (x b)) • σ j a b Ψ ∈ D)))
    (s4 : ∀ ψ χ, ψ = (Φ₀.comp (.inl _ _)).comp j → χ = (Φ₀.comp (.inr _ _)).comp j → TensorHasNoCommonConstituent N ψ χ (sat ContinuousTwistedCocycles χ))
    (sa : ∀ ψ χ : Pt p U, Continuous ψ → Continuous χ → ψ.comp j ≠ 1 → χ.comp j ≠ 1 → (ψ * χ).comp j ≠ 1 →
      HasInvariantPrimitives N (ψ.comp j) (χ.comp j) ((ContinuousTwistedCocycles ψ).map (funLeft _ _ j)) (TwistedCoboundaries (χ.comp j)) ((sat A χ).map (funLeft _ _ j)) (I ((ψ * χ).comp j)) → HasInvariantPrimitives N' ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (sat A χ) (ContinuousTwistedCocycles (ψ * χ) ⊓ (I ((ψ * χ).comp j)).comap (funLeft _ _ j))) :
    HoldsOffThinSet fun Φ : Pt p (U × U) => ∀ ψ χ, ψ = Φ.comp (.inl _ _) → χ = Φ.comp (.inr _ _) → HasInvariantPrimitives N' ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (sat A χ) (D (ψ * χ)) := by
  have e1 : ∀ Φ : Pt p (U × U), (Φ.comp (j.prodMap j)).comp (.inl _ _) = (Φ.comp (.inl _ _)).comp j := fun Φ => by ext; simp
  have e3 : ∀ Φ : Pt p (U × U), (Φ.comp (j.prodMap j)).comp (.inr _ _) = (Φ.comp (.inr _ _)).comp j := fun Φ => by ext; simp
  have w : isRegularPointMap fun Φ : Pt p (U × U) => Φ.comp (j.prodMap j) := i2_w1 fU' (Prod.map j j) (hj.prodMap hj) fun _ _ => rfl
  obtain ⟨wl, wr, wm⟩ := isRegularPointMap_inl_inr_mul fO'
  obtain ⟨ul, ur, um⟩ := isRegularPointMap_inl_inr_mul fU'
  have t3 := i2_t3 fU' gD
  obtain ⟨g1, g2, g3⟩ := gp.2.2 _ t3
  have c0 := w.1 _ gp.2.1
  have fr : ∀ ω : Pt p O, Continuous ω → ω ≠ 1 → finrank ℂ_[p] (sat ContinuousTwistedCocycles ω) = n := fun ω c o => by rw [saturation_cocycles_eq_of_ne_one zc ω c o]; exact (zc ⟨ω, c⟩ o).2
  obtain ⟨m, σ, φ, f1, f2, f3, f4⟩ := cx _ c0 ((e1 _).trans_ne g1.1) ((e3 _).trans_ne g2.1) (by rw [e1, e3]; exact g3.1)
    (holdsOffThinSubset_mono t0 fun ω _ c o => (fr ω c o).trans (fr _ (wr.1 _ c0) ((e3 _).trans_ne g2.1)).symm) (s4 _ _ (e1 _) (e3 _))
  simp only [← i2_t] at f4
  have key := fun i => @i2_key p _ O U J _ x _ _ _ _ _ _ _ _ _ fO fO' fU' td td' j hj I (ss ▸ i2_ps I) (fun s o => ⟨o.1, fun χ _ => ss ▸ mem_sup_right (subset_span ⟨s, o.1, fun ω d => (o.2 ω d).1,
    holdsOffThinSubset_mono e2 fun ω _ d t => t (o.2 ω d), rfl⟩)⟩) (σ i) (f3 i) (fun Ψ c => (f4 Ψ c).1 i) (holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain s3 (i2_ne f1 c0 f2)) (i2_t3 fO' t0)) fun Ψ _ c t =>
      ((f4 Ψ c).2 t.1.2 _ _ _ (saturation_cocycles_eq_of_ne_one zc _ (wl.1 Ψ c) t.2.1 ▸ s2 _ (wl.1 Ψ c)) (s1 _ (wr.1 Ψ c)) ((s1 _ (wr.1 Ψ c)).2.1.trans (saturation_cocycles_eq_of_ne_one zc _ (wr.1 Ψ c) t.2.2.1).ge) (s1 _ (wm.1 Ψ c))).1 (t.1.1 _ _ rfl rfl) i)
  have mp : ∀ (ψ : Pt p U) W, IsStableCocycleSubmodule N' ψ W → IsStableCocycleSubmodule N (ψ.comp j) (W.map (funLeft _ _ j)) := fun ψ W s => ⟨span_le.2 (by rintro _ rfl; exact ⟨_, s.1 (subset_span rfl), rfl⟩), by
    rintro _ ⟨v, o, rfl⟩
    exact comp_mem_cocycles_comp_of_continuous hj (s.2.1 o), by
    rintro k' o' _ ⟨v, o, rfl⟩
    obtain ⟨k, t, e⟩ := l k' o'
    exact ⟨_, s.2.2 k t v o, congrArg (v ∘ ·) e⟩⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain t3 (i2_ne (w.2 _ f1) gp.2.1 f2)) ?_
  rintro Φ - c ⟨⟨a1, a2, a3⟩, a4⟩ _ _ rfl rfl
  have c1 := ul.1 Φ c
  have c2 := ur.1 Φ c
  have d1 : Continuous ((Φ.comp (.inl _ _)).comp j) := c1.comp hj
  rw [a3.2.2]
  refine sa _ _ c1 c2 a1.1 a2.1 a3.1 ?_
  obtain ⟨b1, b2⟩ := f4 _ (w.1 Φ c)
  replace key := fun i v hv κ hκ a ha => @key i v hv κ hκ a ha Φ c
  rw [e1, e3, ← MonoidHom.mul_comp] at b1 b2
  rw [e1] at key
  have m2 := mp _ _ (sU _ c2).2
  refine (b2 a4 _ _ _ (mp _ _ (sU _ c1).1) m2 (m2.2.1.trans (saturation_cocycles_eq_of_ne_one zc _ (c2.comp hj) a2.1).ge) (s1 _ ((c1.mul c2).comp hj))).2 ?_
  rintro i v hv _ ⟨d, hd, rfl⟩
  refine a3.2.1 ⟨by rw [i2_t]; exact sum_mem fun a _ => sum_mem fun b _ => smul_mem _ _ (b1 i a b), i2_a.2 fun κ hκ => ?_⟩
  refine (span_le (p := ker (κ _ ∘ₗ (coordinateBilinearMap x _).flip _))).2 ?_ (i2_ps ContinuousTwistedCocycles _ d1 ((saturation_cocycles_eq_of_ne_one zc _ d1 a1.1).ge ((mp _ _ (sU _ c1).1).2.1 hv)))
  rintro _ ⟨v, o, rfl⟩
  refine (span_le (p := ker (κ _ ∘ₗ coordinateBilinearMap x _ _ ∘ₗ funLeft _ _ j))).2 ?_ (i2_ps A _ c2 hd)
  rintro _ ⟨s, t, rfl⟩
  exact key i v ⟨o.1, fun χ e => i2_sz _ χ e (o.2 χ e)⟩ κ hκ (fun χ => s χ ∘ j) ⟨fun y => t.1 _, fun χ e => hA χ e _ (t.2 χ e)⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {O U : Subgroup Q}
theorem i2_n1 {h} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) (o : IsOpen (O : Set Q)) (le : O ≤ U) : HoldsOffThinSet fun ψ : Pt p U => ψ.comp (Subgroup.inclusion le) ≠ 1 := by
  obtain ⟨E, c, l, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => p) fun _ => by simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  let i : Fin h ⊕ Fin h := .inl ⟨0, by have := u.2.1.1; omega⟩
  obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O.subgroupOf U) (relIndex_ne_zero_of_isOpen₃ o) (x i)
  refine holdsOffThinSubset_mono (i2_ne (sub_mem (character_apply_mem_boundedFunctions (x i ^ n)) (character_apply_mem_boundedFunctions 1)) (ψ := E.toMonoidHom.comp χ) (c.comp u.2.2.1) ?_) fun ψ _ _ a b => a ?_
  · have : (1 + p) ^ n ≠ 1 := by simp [n0.ne', (Fact.out : p.Prime).ne_zero]
    simp only [Pi.sub_apply, map_pow, map_one, sub_ne_zero]
    rw [show E.toMonoidHom.comp χ (x i) = 1 + p by simp [u.2.2.2, l]]
    exact_mod_cast this
  · exact sub_eq_zero.2 ((DFunLike.congr_fun b ⟨_, m⟩).trans (map_one ψ).symm)
omit [CompactSpace Q] in
theorem exists_conj_hom_comp_inclusion_eq (le : O ≤ U) {k} (m : k ∈ rs (U.map MulAut.conj) O) : ∃ k' : O →* O, ⇑k' = k ∧ Continuous k' ∧ ∀ ψ : Pt p U, (ψ.comp (Subgroup.inclusion le)).comp k' = ψ.comp (Subgroup.inclusion le) := by
  obtain ⟨_, ⟨q, a, rfl⟩, e⟩ := m
  replace e : ∀ y, (k y : Q) = q * y * q⁻¹ := e
  have c : Continuous k := continuous_induced_rng.2 (Continuous.congr (f := fun y : O => q * y * q⁻¹) (by fun_prop) fun y => (e y).symm)
  have m : ∀ y z, k (y * z) = k y * k z := fun y z => Subtype.ext (by simp only [e, Subgroup.coe_mul]; group)
  refine ⟨MonoidHom.mk' k m, rfl, c, fun ψ => MonoidHom.ext fun y => ?_⟩
  have t : Subgroup.inclusion le (k y) = ⟨q, a⟩ * Subgroup.inclusion le y * ⟨q, a⟩⁻¹ := Subtype.ext (e y)
  refine (congrArg ψ t).trans ?_
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rfl
theorem i2_g0 {V W I : Type} [Group V] [TopologicalSpace V] [Group W] [Fintype I] (j : W →* V) {ψ : Pt p V} {ζ : I → Pt p V} (inj : Function.Injective ζ) (k1 : ∀ i y, ζ i (j y) = 1) {d : I → V → ℂ_[p]} (d1 : ∀ i, d i ∈ ContinuousTwistedCocycles (ψ * ζ i))
    {a : ℂ_[p]} {v : W → ℂ_[p]} (d2 : ∀ y, v y = ∑ i, d i (j y) + a * (ψ (j y) - 1)) {S : Submodule ℂ_[p] (W → ℂ_[p])} (b : (fun y => ψ (j y) - 1) ∈ S) (s : ∀ q, ∃ k : W → W, (∀ y, j (k y) = q * j y * q⁻¹) ∧ v ∘ k ∈ S) (i) : d i ∘ j ∈ S := by
  have q1 : ∀ q, ∑ i, (ψ * ζ i) q • d i ∘ j ∈ S := fun q => by
    obtain ⟨k, k2, m⟩ := s q
    convert S.add_mem m (S.smul_mem (∑ i, d i q - a) b) using 1
    ext y
    have e : ∀ i, d i (q * j y * q⁻¹) = (ψ * ζ i) q * d i (j y) - d i q * (ψ (j y) - 1) := fun i => by
      have t := (mem_Zc_iff_continuous_cocycle.1 (d1 i)).2
      have u : (ψ * ζ i) q * (ψ * ζ i) q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [t, t, twistedCocycle_inv t, map_mul, MonoidHom.mul_apply _ _ (j y), k1]
      linear_combination -(ψ (j y) * d i q) * u
    have e' : ψ (q * j y * q⁻¹) = ψ (j y) := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp only [Pi.add_apply, Function.comp, d2, k2, e, e', Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun g o =>
    Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom V ℂ_[p]).comp ζ inj) (fun i => g (d i ∘ j)) (funext fun q => mul_left_cancel₀ ((Group.isUnit q).map ψ).ne_zero (by
      simpa [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using (mem_dualAnnihilator _).1 o _ (q1 q))) i
theorem i2_gr (h : IsOpenAbelianQuotient O U) {ψ : Pt p U} (c : Continuous ψ) {W} (s : IsStableCocycleSubmodule (rs (U.map MulAut.conj) O) (ψ.comp (Subgroup.inclusion h.2.1)) W) :
    W ≤ TwistedCoboundaries (ψ.comp (Subgroup.inclusion h.2.1)) ⊔ up h.2.1 (fun θ => ContinuousTwistedCocycles θ ⊓ W.comap (funLeft _ _ (Subgroup.inclusion h.2.1))) ψ := fun v m => by
  have nm := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have fi : (O.subgroupOf U).FiniteIndex := ⟨relIndex_ne_zero_of_isOpen₃ h.1⟩
  obtain ⟨I, _, _, ζ, inj, z, w⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) (O.subgroupOf U) fun a b => commutator_le_of_isOpenAbelianQuotient h (Subgroup.commutator_mem_commutator trivial trivial)
  have kz := fun i => (z _).1 ⟨i, rfl⟩
  have k1 : ∀ i (y : O), ζ i (Subgroup.inclusion h.2.1 y) = 1 := fun i y => kz i y.2
  have zv : (fun y : O.subgroupOf U => v ⟨y.1.1, y.2⟩) ∈ ContinuousTwistedCocycles (ψ.comp (O.subgroupOf U).subtype) :=
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun a b => (mem_Zc_iff_continuous_cocycle.1 (s.2.1 m)).2 ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩⟩
  obtain ⟨d, d1, a, d2⟩ := sh_holds U ℂ_[p] _ I ψ ζ (.mk0 _ (Nat.cast_ne_zero.2 fi.1)) (h.1.preimage continuous_subtype_val) c rfl fi.1 kz w _ zv
  replace d2 : ∀ y : O, v y = ∑ i, d i (Subgroup.inclusion h.2.1 y) + a * (ψ (Subgroup.inclusion h.2.1 y) - 1) := fun y => d2 ⟨Subgroup.inclusion h.2.1 y, y.2⟩
  have q2 := i2_g0 _ inj k1 d1 d2 (s.1 (subset_span rfl)) fun q => ⟨fun y => ⟨(q * Subgroup.inclusion h.2.1 y * q⁻¹ : U), nm.conj_mem (Subgroup.inclusion h.2.1 y) y.2 q⟩, fun _ => rfl,
    s.2.2 _ ⟨_, ⟨q, q.2, rfl⟩, fun _ => rfl⟩ v m⟩
  rw [up]
  generalize Subgroup.inclusion h.2.1 = j at *
  rw [show v = a • (fun y => ψ.comp j y - 1) + ∑ i, funLeft ℂ_[p] ℂ_[p] j (d i) from funext fun y => (d2 y).trans (by simp [funLeft_apply, add_comm])]
  exact add_mem_sup (smul_mem _ a (subset_span rfl)) (sum_mem fun i _ => mem_iSup_of_mem (ζ i) (mem_iSup_of_mem (MonoidHom.ext (k1 i)) (mem_map_of_mem ⟨d1 i, q2 i⟩)))
end ProPGrothendieck.VirtuallySolubleAction

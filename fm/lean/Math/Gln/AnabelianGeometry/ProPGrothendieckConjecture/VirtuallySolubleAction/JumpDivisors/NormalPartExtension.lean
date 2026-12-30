import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ValueProjection

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap
open scoped Classical
section
variable {A C T V : Type} [CommRing A] [Field C] [Fintype T]
theorem exists_projection_onto_submodule {E : Type} [AddCommGroup E] [Module C E] (W : Submodule C E) : ∃ P : E →ₗ[C] E, (∀ v, P v ∈ W) ∧ ∀ v ∈ W, P v = v :=
  let ⟨g, h⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype; ⟨W.subtype ∘ₗ g, fun v => (g v).2, fun v m => congrArg Subtype.val (LinearMap.congr_fun h ⟨v, m⟩)⟩
theorem sum_bilinear_eq_zero_of_sum_mul_eq_zero (v c : T → V → C) (h : ∀ y z, ∑ t, v t y * c t z = 0) (S : (V → C) →ₗ[C] (V → C) →ₗ[C] C) : ∑ t, S (v t) (c t) = 0 := by
  obtain ⟨P, a, b⟩ := exists_projection_onto_submodule (ker (Fintype.linearCombination C v))
  have e : ∀ t, c t = ∑ u, P (Pi.single u 1) t • c u := fun t => funext fun z => by
    have := congrFun (b (c · z) (funext fun y => by simpa [Fintype.linearCombination_apply, mul_comm] using h y z)) t
    rw [← this, pi_apply_eq_sum_univ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [show (fun j => if u = j then (1 : C) else 0) = Pi.single u 1 from funext fun j => by simp [Pi.single_apply, eq_comm], mul_comm]
  rw [Finset.sum_congr rfl fun t _ => congrArg (S (v t)) (e t)]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => by simpa [Fintype.linearCombination_apply] using congrArg (S · (c u)) (mem_ker.1 (a (Pi.single u 1)))
theorem exists_denominator_lift_linear_solution {I : Type} (e : A →+* C) (M : T → I → A) (β : I → A) (b : T → C) (h : ∀ i, ∑ t, b t * e (M t i) = e (β i)) : ∃ d, e d ≠ 0 ∧ ∃ b' : T → A, ∀ i, e (∑ t, b' t * M t i - d * β i) = 0 := by
  let F := Subfield.closure (e.range : Set C)
  obtain ⟨π, h1⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := C))
  have m : ∀ a u, (π (u * e a) : C) = π u * e a := fun a u => by
    have := π.map_smul ⟨e a, Subfield.subset_closure ⟨a, rfl⟩⟩ u
    rw [mul_comm, mul_comm _ (e a)]
    exact congrArg Subtype.val this
  have : ∀ t, ∃ a z, e z ≠ 0 ∧ e a = π (b t) * e z := fun t => by
    obtain ⟨y, u, z, w, o⟩ := Subfield.mem_closure_iff.1 (π (b t)).2
    rw [Subring.closure_eq] at u w
    obtain ⟨a, rfl⟩ := u
    obtain ⟨z, rfl⟩ := w
    by_cases n : e z = 0
    · exact ⟨0, 1, by simp, by simp [← o, n]⟩
    · exact ⟨a, z, n, by rw [← o, div_mul_cancel₀ _ n]⟩
  choose a z z0 k using this
  refine ⟨∏ t, z t, by simpa [Finset.prod_ne_zero_iff] using z0, fun t => a t * ∏ u ∈ Finset.univ.erase t, z u, fun i => ?_⟩
  have := congrArg (fun u => (π u : C)) (h i)
  rw [← one_mul (e (β i))] at this
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, m, h1, OneMemClass.coe_one] at this
  rw [one_mul] at this
  rw [map_sub, map_mul, ← this, map_sum, Finset.mul_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), map_mul, map_mul, map_mul, k]
  ring
def jw (θ : V → A) (y y' : V) : (V → A) →ₗ[A] A := (θ y' - 1) • proj y - (θ y - 1) • proj y'
theorem jw_apply (θ : V → A) (y y' s) : jw θ y y' s = (θ y' - 1) * s y - (θ y - 1) * s y' := rfl
theorem funLeft_eq_comp {W : Type} (k : W → V) (s : V → A) : funLeft A A k s = s ∘ k := rfl
theorem map_jw (e : A →+* C) (θ : V → A) (y y' s) : e (jw θ y y' s) = jw (e ∘ θ) y y' (e ∘ s) := by simp [jw_apply]
end
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] {N N₀ : Set (V → V)} {ψ χ : Pt p V} {A B C : Submodule ℂ_[p] (V → ℂ_[p])} {S S' : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]}
theorem jw_eq_zero_of_mem_coboundaries {c} (m : c ∈ TwistedCoboundaries ψ) (y y') : jw ψ y y' c = 0 := by
  obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 m
  simp only [jw_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
theorem exists_apply_sub_one_ne_zero_of_ne_one (n : ψ ≠ 1) : ∃ y, ψ y - 1 ≠ 0 := not_forall.1 fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (o y))
theorem mem_coboundaries_of_jw_eq_zero (n : ψ ≠ 1) {c} (h : ∀ y y', jw ψ y y' c = 0) : c ∈ TwistedCoboundaries ψ := by
  obtain ⟨y, o⟩ := exists_apply_sub_one_ne_zero_of_ne_one n
  refine mem_bc_iff_smul.2 ⟨c y / (ψ y - 1), funext fun z => ?_⟩
  have := h z y
  simp only [jw_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at this ⊢
  field_simp
  linear_combination -this
variable [TopologicalSpace V]
theorem ft_spread_of_generic_point {R I J K : Type} [CommRing R] (θ θ' : V → R) (s : I → V → R) (t : J → V → R) (w : K → V → R) (e₀ : R →+* ℂ_[p]) (r : e₀ ∘ θ = ψ) (r' : e₀ ∘ θ' = χ) (h1 : ∀ i, e₀ ∘ s i ∈ ContinuousTwistedCocycles ψ) (h2 : ∀ i, e₀ ∘ t i ∈ C)
    (h3 : ∀ i, e₀ ∘ w i ∈ ContinuousTwistedCocycles (ψ * χ)) (h : TensorHasNoCommonConstituent N ψ χ C) : ∃ d, e₀ d ≠ 0 ∧ ∀ (e : R →+* ℂ_[p]) (ψ χ : Pt p V) B, e ∘ θ = ψ → e ∘ θ' = χ →
      (∀ a, e₀ a = 0 → e a = 0) → e d ≠ 0 → ψ ≠ 1 → χ ≠ 1 → ψ * χ ≠ 1 → ContinuousTwistedCocycles ψ ≤ span _ (Set.range (e ∘ s ·)) → B ≤ span _ (Set.range (e ∘ t ·)) → ContinuousTwistedCocycles (ψ * χ) ≤ span _ (Set.range (e ∘ w ·)) → TensorHasNoCommonConstituent N ψ χ B := by
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := h
  have q : ∀ {e : R →+* ℂ_[p]} {ψ χ : Pt p V}, e ∘ θ = ψ → e ∘ θ' = χ → e ∘ (θ * θ') = ⇑(ψ * χ) := fun {e _ _} u v => funext fun y => (map_mul e _ _).trans (congrArg₂ _ (congrFun u y) (congrFun v y))
  obtain ⟨d, d0, a, ha⟩ := exists_denominator_lift_linear_solution (T := b.support) (I := (K × V × V) ⊕ (I × V × V) × J × V × V) e₀ (fun k => Sum.elim (fun i => jw (θ * θ') i.2.1 i.2.2 (w i.1 ∘ k.1)) fun i => jw θ i.1.2.1 i.1.2.2 (s i.1.1 ∘ k.1) * jw θ' i.2.2.1 i.2.2.2 (t i.2.1 ∘ k.1))
    (Sum.elim 0 fun i => jw θ i.1.2.1 i.1.2.2 (s i.1.1) * jw θ' i.2.2.1 i.2.2.2 (t i.2.1)) (b ·) (by
      rintro (⟨i, y, y'⟩ | ⟨⟨i, y, y'⟩, j, z, z'⟩)
      · have := jw_eq_zero_of_mem_coboundaries (b2 _ (h3 i)) y y'
        rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort] at this
        simpa only [Sum.elim_inl, map_jw, q r r', map_smul, Pi.zero_apply, map_zero, smul_eq_mul, Function.comp_assoc] using this
      · have := b3 ((jw ψ y y').smulRight (jw χ z z')) (by rw [smulRight_apply, jw_eq_zero_of_mem_coboundaries (sub_one_mem_coboundaries₂ ψ) y y', zero_smul])
          (LinearMap.ext fun v => by rw [flip_apply, smulRight_apply, LinearMap.smul_apply, jw_eq_zero_of_mem_coboundaries (sub_one_mem_coboundaries₂ χ) z z', smul_zero, LinearMap.zero_apply]) _ (h1 i) _ (h2 j)
        rw [Finsupp.sum, ← Finset.sum_coe_sort] at this
        simpa only [Sum.elim_inr, map_jw, map_mul, r, r', smulRight_apply, LinearMap.smul_apply, smul_eq_mul, Function.comp_assoc] using this)
  refine ⟨d, d0, ?_⟩
  clear r r' h1 h2 h3 b2 b3
  intro e ψ χ B r r' le n n1 n2 n3 l1 l2 l3
  replace ha := fun i => le _ (ha i)
  simp only [map_sub, map_sum, map_mul, sub_eq_zero] at ha
  have sm : ∀ {M : Type} [AddCommMonoid M] (f : (V → V) → ℂ_[p] → M), (∀ k, f k 0 = 0) → (∀ k u v, f k (u + v) = f k u + f k v) → (∑ k : b.support, Finsupp.single k.1 (e (a k) / e d)).sum f = ∑ k : b.support, f k (e (a k) / e d) := fun f u v => by
    rw [← Finsupp.sum_finsetSum_index u v]
    exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (u _)
  refine ⟨∑ k : b.support, .single k.1 (e (a k) / e d), ⟨fun k m => ?_, fun c m => ?_⟩, fun S s1 s2 v m c m' => ?_⟩
  · obtain ⟨u, -, o⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum m)
    exact b1 (Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ u.2)
  · rw [sm _ (by simp) (by simp [add_smul])]
    have := (span_le (p := (TwistedCoboundaries _).comap (∑ k : b.support, (e (a k) / e d) • funLeft ℂ_[p] ℂ_[p] k.1))).2 (by
      rintro _ ⟨i, rfl⟩
      refine mem_coboundaries_of_jw_eq_zero n3 fun y y' => ?_
      have := ha (.inl (i, y, y'))
      simp only [Sum.elim_inl, map_jw, q r r', Pi.zero_apply, map_zero, mul_zero] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_eq_zero_iff.2 (.inl this)) (l3 m)
    simpa only [mem_comap, LinearMap.sum_apply, LinearMap.smul_apply, funLeft_eq_comp] using this
  rw [sm _ (by simp) (by simp [add_mul])]
  obtain ⟨y, o⟩ := exists_apply_sub_one_ne_zero_of_ne_one n1
  obtain ⟨z, o'⟩ := exists_apply_sub_one_ne_zero_of_ne_one n2
  have pi : ∀ v c, S (jw ψ · y v) (jw χ · z c) = (ψ y - 1) * (χ z - 1) * S v c := fun v c => by
    rw [show (jw ψ · y v) = (ψ y - 1) • v - v y • (⇑ψ - 1) from funext fun _ => by simp [jw_apply, mul_comm],
      show (jw χ · z c) = (χ z - 1) • c - c z • (⇑χ - 1) from funext fun _ => by simp [jw_apply, mul_comm], map_sub S, map_smul S (v y), s1, smul_zero, sub_zero, map_sub, map_smul _ (c z),
      show S _ (⇑χ - 1) = 0 from LinearMap.congr_fun s2 _]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have := bilinear_mem_of_mem_span_range ((∑ k : b.support, (e (a k) / e d) • S.compl₁₂ (funLeft ℂ_[p] ℂ_[p] k.1) (funLeft ℂ_[p] ℂ_[p] k.1)) - S) (P := ⊥) (s := (e ∘ s ·)) (t := (e ∘ t ·)) (fun i j => by
    have := sum_bilinear_eq_zero_of_sum_mul_eq_zero (T := Option b.support) (fun k => k.elim (-e d • (jw ψ · y (e ∘ s i))) fun k => e (a k) • (jw ψ · y ((e ∘ s i) ∘ k.1))) (fun k => k.elim (jw χ · z (e ∘ t j)) fun k => (jw χ · z ((e ∘ t j) ∘ k.1)))
      (fun u u' => by
        have := ha (.inr ((i, u, y), j, u', z))
        simp only [Sum.elim_inr, map_jw, map_mul, r, r', ← Function.comp_assoc] at this
        simp only [Fintype.sum_option, Option.elim, Pi.smul_apply, smul_eq_mul, mul_assoc]
        linear_combination this) S
    simp only [Fintype.sum_option, Option.elim, map_smul, LinearMap.smul_apply, pi, smul_eq_mul, mul_left_comm _ (_ * _), ← Finset.mul_sum, ← mul_add] at this
    simp only [mem_bot, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, compl₁₂_apply, funLeft_eq_comp, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, sub_eq_zero, div_eq_iff n]
    linear_combination (mul_eq_zero.1 this).resolve_left (mul_ne_zero o o')) v (l1 m) c (l2 m')
  simpa only [mem_bot, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero, LinearMap.smul_apply, compl₁₂_apply, funLeft_eq_comp, smul_eq_mul] using this
variable (N ψ χ A C S) in
def SplitsModuloBoundaries : Prop := ∀ v ∈ A, ∀ c ∈ C, IsCupProductPrimitive₂ ψ χ v c (S v c) ∧ (v = ⇑ψ - 1 → ψ ≠ 1 → S v c + c ∈ TwistedCoboundaries (ψ * χ)) ∧ (c = ⇑χ - 1 → S v c - v * χ ∈ TwistedCoboundaries (ψ * χ)) ∧ ∀ k ∈ N, S (v ∘ k) (c ∘ k) - S v c ∘ k ∈ TwistedCoboundaries (ψ * χ)
theorem splitting_top_iff_exists_witness : HasInvariantPrimitives N ψ χ A C C ⊤ ↔ ∃ S, SplitsModuloBoundaries N ψ χ A C S := exists_congr fun _ => forall₄_congr fun _ _ _ m => by rw [if_pos m, top_inf_eq]
theorem splitting_coboundaries_iff_exists_witness : HasInvariantPrimitives N ψ χ A B C (TwistedCoboundaries (ψ * χ)) ↔ ∃ S, SplitsModuloBoundaries N ψ χ A C S := exists_congr fun _ => forall₄_congr fun _ _ _ _ => by rw [inf_eq_left.2 (by split_ifs <;> simp)]
theorem sub_mem_coboundaries_of_wt (f : TensorHasNoCommonConstituent N ψ χ C) (a : IsStableCocycleSubmodule N ψ A) (c : IsStableCocycleSubmodule N χ C) (n : ψ ≠ 1) (h : SplitsModuloBoundaries N ψ χ A C S) (h' : SplitsModuloBoundaries N ψ χ A C S') : ∀ v ∈ A, ∀ w ∈ C, S v w - S' v w ∈ TwistedCoboundaries (ψ * χ) := fun v m w m' => by_contra fun o => by
  obtain ⟨l, l0, l1⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  replace l1 : ∀ u ∈ TwistedCoboundaries (ψ * χ), l u = 0 := fun u k => l1.le (mem_map_of_mem k)
  obtain ⟨P, p1, p2⟩ := exists_projection_onto_submodule A
  obtain ⟨P', q1, q2⟩ := exists_projection_onto_submodule C
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := f
  have := b3 (((S - S').compl₁₂ P P').compr₂ l) (LinearMap.ext fun u => l1 _ (by
      simpa [-map_sub, p2 _ (a.1 (sub_one_mem_coboundaries₂ ψ))] using sub_mem ((h _ (a.1 (sub_one_mem_coboundaries₂ ψ)) _ (q1 u)).2.1 rfl n) ((h' _ (a.1 (sub_one_mem_coboundaries₂ ψ)) _ (q1 u)).2.1 rfl n))) (LinearMap.ext fun u => l1 _ (by
      simpa [-map_sub, q2 _ (c.1 (sub_one_mem_coboundaries₂ χ))] using sub_mem ((h _ (p1 u) _ (c.1 (sub_one_mem_coboundaries₂ χ))).2.2.1 rfl) ((h' _ (p1 u) _ (c.1 (sub_one_mem_coboundaries₂ χ))).2.2.1 rfl))) v (a.2.1 m) w m'
  refine l0 (.trans (by simp [p2 v m, q2 w m']) (this.symm.trans (.trans ?_ (l1 _ (b2 _ (pr_zero_iff_mem_cocycles.1 (sub_self v ▸ pr_sub₂ (h v m w m').1 (h' v m w m').1)))))))
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun k o => ?_
  rw [map_smul, smul_eq_mul, compr₂_apply, compl₁₂_apply, p2 _ (a.2.2 k (b1 o) v m), q2 _ (c.2.2 k (b1 o) w m')]
  refine congrArg _ (sub_eq_zero.1 ((map_sub l _ _).symm.trans (l1 _ ?_)))
  convert sub_mem ((h v m w m').2.2.2 k (b1 o)) ((h' v m w m').2.2.2 k (b1 o)) using 1
  ext; simp; ring
theorem exists_splitting_witness_conj {g : MulAut V} (c : Continuous g) (e : ∀ y, ψ (g y) = ψ y) (e' : ∀ y, χ (g y) = χ y) (n : ∀ k ∈ N, g ∘ k ∘ g.symm ∈ N) (h : SplitsModuloBoundaries N ψ χ B C S) (a : ∀ v ∈ A, v ∘ g.symm ∈ B) (b : ∀ v ∈ C, v ∘ g.symm ∈ C) :
    ∃ S', SplitsModuloBoundaries N ψ χ A C S' ∧ ∀ v w, S' (v ∘ g) (w ∘ g) = S v w ∘ g := by
  have bk : ∀ {u u'}, u ∈ TwistedCoboundaries (ψ * χ) → u' = u ∘ g → u' ∈ TwistedCoboundaries (ψ * χ) := fun m o => by rwa [o, comp_eq_self_of_mem_bc (fun y => by simp [e, e']) m]
  have i : ∀ u : V → ℂ_[p], (u ∘ g) ∘ g.symm = u := fun u => funext fun y => by simp
  refine ⟨(S.compl₁₂ (funLeft _ _ g.symm) (funLeft _ _ g.symm)).compr₂ (funLeft _ _ g), fun v m w m' => ?_, fun v w => show S ((v ∘ g) ∘ g.symm) ((w ∘ g) ∘ g.symm) ∘ g = _ by rw [i, i]⟩
  obtain ⟨h1, h2, h3, h4⟩ := h _ (a v m) _ (b w m')
  refine ⟨⟨h1.1.comp c, fun x y => ?_⟩, fun o u => bk (h2 ?_ u) (funext fun y => ?_), fun o => bk (h3 ?_) (funext fun y => ?_), fun k o => bk (h4 _ (n k o)) (funext fun y => ?_)⟩
  · have := h1.2 (g x) (g y)
    rw [← map_mul g, e, e', Function.comp_apply (f := v), Function.comp_apply (f := w), g.symm_apply_apply, g.symm_apply_apply] at this
    exact this
  · rw [o]; exact comp_eq_self_of_mem_bc (fun y => by rw [← e, g.apply_symm_apply]) (sub_one_mem_coboundaries₂ ψ)
  · simp [funLeft_apply]; rfl
  · rw [o]; exact comp_eq_self_of_mem_bc (fun y => by rw [← e', g.apply_symm_apply]) (sub_one_mem_coboundaries₂ χ)
  · simp [funLeft_apply, e']; rfl
  · simp [funLeft_apply, Function.comp_def]; rfl
theorem exists_stable_splitting_of_normal_part (hN : ∀ k ∈ N₀, ∃ g : MulAut V, ⇑g = k ∧ Continuous g ∧ ⇑g.symm ∈ N₀ ∧ (∀ y, ψ (g y) = ψ y) ∧ (∀ y, χ (g y) = χ y) ∧ (∀ k ∈ N₀, g ∘ k ∈ N₀) ∧ ∀ k ∈ N, g ∘ k ∘ g.symm ∈ N) (le : N ⊆ N₀) (i : id ∈ N₀)
    (L : Submodule ℂ_[p] (V → ℂ_[p])) (cr : ∀ A, IsStableCocycleSubmodule N ψ A → ((∃ S, SplitsModuloBoundaries N ψ χ A C S) ↔ A ≤ L)) (f : TensorHasNoCommonConstituent N ψ χ C) (c : IsStableCocycleSubmodule N₀ χ C) (n : ψ ≠ 1) (b : IsStableCocycleSubmodule N ψ B) (h : SplitsModuloBoundaries N ψ χ B C S) : ∃ A, B ≤ A ∧ IsStableCocycleSubmodule N₀ ψ A ∧ ∃ S, SplitsModuloBoundaries N₀ ψ χ A C S := by
  obtain ⟨A, hA⟩ : ∃ A : Submodule ℂ_[p] (V → ℂ_[p]), ∀ v, v ∈ A ↔ ∀ k ∈ N₀, v ∘ k ∈ ContinuousTwistedCocycles ψ ⊓ L := ⟨⨅ k ∈ N₀, (ContinuousTwistedCocycles ψ ⊓ L).comap (funLeft _ _ k), fun v => by simp only [mem_iInf]; rfl⟩
  have l : B ≤ A := fun v m => (hA v).2 fun k o => by
    obtain ⟨g, rfl, g1, g2, g3, g4, -, g5⟩ := hN k o
    have s : IsStableCocycleSubmodule N ψ (B.map (funLeft _ _ g)) := ⟨fun u w => ⟨u, b.1 w, comp_eq_self_of_mem_bc g3 w⟩, by
      rintro _ ⟨u, w, rfl⟩
      exact mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 (b.2.1 w)).1.comp g1, fun x y => by simp [funLeft_apply, (mem_continuousTwistedCocycles_iff₂.1 (b.2.1 w)).2, g3]⟩, by
      rintro k o _ ⟨u, w, rfl⟩
      exact ⟨_, b.2.2 _ (g5 k o) u w, funext fun y => by simp [funLeft_apply]⟩⟩
    obtain ⟨S', h', -⟩ := exists_splitting_witness_conj (A := B.map (funLeft _ _ g)) g1 g3 g4 g5 h (by rintro _ ⟨u, w, rfl⟩; rwa [funLeft_eq_comp, show (u ∘ g) ∘ g.symm = u from funext fun y => by simp]) (c.2.2 _ g2)
    exact ⟨s.2.1 ⟨v, m, rfl⟩, (cr _ s).1 ⟨S', h'⟩ ⟨v, m, rfl⟩⟩
  have s : IsStableCocycleSubmodule N₀ ψ A := ⟨b.1.trans l, fun v m => ((hA v).1 m _ i).1, fun k o v m => (hA _).2 fun k' o' => by
    obtain ⟨g, rfl, -, -, -, -, g5, -⟩ := hN k o
    exact (hA v).1 m _ (g5 k' o')⟩
  have s' : IsStableCocycleSubmodule N ψ A := ⟨s.1, s.2.1, fun k o => s.2.2 k (le o)⟩
  obtain ⟨S, h⟩ := (cr A s').2 fun v m => ((hA v).1 m _ i).2
  refine ⟨A, l, s, S, fun v m w m' => ⟨(h v m w m').1, (h v m w m').2.1, (h v m w m').2.2.1, fun k o => ?_⟩⟩
  obtain ⟨g, rfl, g1, g2, g3, g4, -, g5⟩ := hN k o
  obtain ⟨S', h', e⟩ := exists_splitting_witness_conj g1 g3 g4 g5 h (s.2.2 _ g2) (c.2.2 _ g2)
  exact e v w ▸ sub_mem_coboundaries_of_wt f s' ⟨c.1, c.2.1, fun k o => c.2.2 k (le o)⟩ n h h' _ (s.2.2 _ o v m) _ (c.2.2 _ o w m')
end ProPGrothendieck.VirtuallySolubleAction

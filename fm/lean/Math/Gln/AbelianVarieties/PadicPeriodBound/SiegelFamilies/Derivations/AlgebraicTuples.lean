import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.BasePointFreeTuples
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.AlgebraicRelations

open Complex Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.Q
open B
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ} {a a' : Mat ℂ g} {O : Set ℂ} {φ : Mx g ℤ}

theorem tuple_of_proportional_forms {τ : Type} [Finite τ] {e} (H : τ → Φ.ι → MP Φ.ι ℂ) (h : ∀ t i, (H t i).IsHomogeneous e ∧ (∀ d, (H t i).coeff d ∈ O) ∧
    ∀ j v, frm Φ z (H t i) v * Φ.θ j z (a *ᵥ v) = frm Φ z (H t j) v * Φ.θ i z (a *ᵥ v)) (h' : ∀ v, ∃ t i, frm Φ z (H t i) v ≠ 0) : Tup Φ z a O := by
  obtain ⟨s, ⟨E⟩⟩ := Finite.exists_equiv_fin τ
  refine ⟨e, s, fun t => H (E.symm t), fun t => h _, fun v => ?_⟩
  obtain ⟨t, ht⟩ := h' v
  exact ⟨E t, by simpa using ht⟩
theorem exists_finiteDimensional_tuple (h : Tup Φ z a Qb) : ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ K ≥ F, Tup Φ z a K := by
  obtain ⟨e, s, H, h1, h2⟩ := h
  let S : Set ℂ := ⋃ t, ⋃ i, (H t i).coeffs
  have : Finite S := Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Finset.finite_toSet _
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin fun x hx => ?_, fun K k => ⟨e, s, H, fun t i => ⟨(h1 t i).1, fun d => ?_, (h1 t i).2.2⟩, h2⟩⟩
  · simp only [S, Set.mem_iUnion, Finset.mem_coe, mem_coeffs_iff] at hx
    obtain ⟨t, i, d, -, rfl⟩ := hx
    exact (h1 t i).2.1 d
  · by_cases e : (H t i).coeff d = 0
    · exact e ▸ K.zero_mem
    · exact k (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨t, i, coeff_mem_coeffs d e⟩))
theorem algebraicTuple_sub (F : Φ.Fam l) (hz : z ∈ Φ.T) (hK : Φ.fld z ≤ K) (nz : ∀ v, ∃ i, Φ.θ i z v ≠ 0) (h : Tup Φ z a K) (h' : Tup Φ z a' K) : Tup Φ z (a - a') K := by
  have sc : ∀ (x : Φ.ι → ℂ) w, (∀ i j, x i * Φ.θ j z w = x j * Φ.θ i z w) → ∃ s, ∀ i, x i = s * Φ.θ i z w := fun x w e => by
    obtain ⟨o, ho⟩ := nz w
    exact ⟨x o / Φ.θ o z w, fun i => by rw [div_mul_eq_mul_div, eq_div_iff ho, e]⟩
  obtain ⟨e, s, H, h1, h2⟩ := h
  obtain ⟨e', s', H', h1', h2'⟩ := h'
  choose c hc using F.add
  choose u hu using fun t v => sc _ _ fun i j => (h1 t i).2.2 j v
  choose u' hu' using fun t v => sc _ _ fun i j => (h1' t i).2.2 j v
  let G := fun (t : Fin s × Fin s' × Φ.ι) j => ∑ p, C ((c t.2.2 j p).1 z) * (H t.1 p.1 * H t.1 p.2.1 * (H' t.2.1 p.2.2.1 * H' t.2.1 p.2.2.2))
  have k : ∀ t j v, frm Φ z (G t j) v = u t.1 v ^ 2 * u' t.2.1 v ^ 2 * (Φ.θ t.2.2 z (a *ᵥ v + a' *ᵥ v) * Φ.θ j z ((a - a') *ᵥ v)) := fun t j v => by
    simp only [frm] at hu hu'
    simp only [frm, G, map_sum, map_mul, eval_C, hu, hu', sub_mulVec, hc _ _ z hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine tuple_of_proportional_forms G (fun t i => ⟨.sum _ _ _ fun p _ => (((h1 _ _).1.mul (h1 _ _).1).mul ((h1' _ _).1.mul (h1' _ _).1)).C_mul _,
    (show G t i ∈ PolynomialsWithCoeffsInField Φ.ι K from sum_mem fun p _ => mul_mem (C_mem_polysWithCoeffIn (hK (LevelRing.Z.reg_fld Φ z (c _ _ p).2)))
      (mul_mem (mul_mem (h1 _ _).2.1 (h1 _ _).2.1) (mul_mem (h1' _ _).2.1 (h1' _ _).2.1))), fun j v => by rw [k, k]; ring⟩) fun v => ?_
  obtain ⟨t, i, x⟩ := h2 v
  obtain ⟨t', i', x'⟩ := h2' v
  obtain ⟨p, y⟩ := nz (a *ᵥ v + a' *ᵥ v)
  obtain ⟨q, y'⟩ := nz ((a - a') *ᵥ v)
  rw [hu] at x
  rw [hu'] at x'
  exact ⟨(t, t', p), q, by simp [k, y, y', left_ne_zero_of_mul x, left_ne_zero_of_mul x']⟩

theorem ev_cut {σ : Type} (L : ℂ →ₗ[K] ℂ) {y : σ → ℂ} (hy : ∀ i, y i ∈ K) (F : MP σ ℂ) : eval y (cut L F) = L (eval y F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [cut_C]
  | add p q a b => simp [cut_add, a, b]
  | mul_X p i a => rw [cut_mul (X_mem_polysWithCoeffIn i), map_mul, map_mul, eval_X, a, mul_comm, mul_comm _ (y i)]; exact (L.map_smul (⟨_, hy i⟩ : K) _).symm
theorem differentiable_matrix_mulVec₂ (a : Mat ℂ g) : Differentiable ℂ fun v : Fin g → ℂ => a *ᵥ v := (LinearMap.toContinuousLinearMap a.mulVecLin).differentiable
theorem ne_comp (h : FibreProperties Φ z K) (u : IsUnit a) (i) : (fun v => Φ.θ i z (a *ᵥ v)) ≠ 0 := fun e => h.ne i (funext fun v => by
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 u v
  exact congrFun e w)
theorem tuple_over_algebraic_numbers (F : Φ.Fam l) (hz : Alg Φ z) (h : FibreProperties Φ z K) (u : IsUnit a) (k : Φ.P z * cm φ = a * Φ.P z) (t : Tup Φ z a Set.univ) : Tup Φ z a Qb := by
  classical
  obtain ⟨e, s, H, h1, h2⟩ := t
  obtain ⟨Θ, eo, -, eP, -, eθ⟩ := F.klein z hz.1
  have := hz.2
  have : NumberField (Φ.fld z) := {}
  have al : ∀ N ≠ 0, ∀ m i, uj Φ z Φ.o (Φ.P z *ᵥ rq N m) i ∈ Qb := fun N hN m i => by
    have := Θ.ratio_algebraic hN m i
    rw [eo, eP, eθ, div_eq_inv_mul] at this
    exact mem_algebraicClosure_iff.2 this
  let b := Module.Basis.ofVectorSpace Qb ℂ
  let L := fun β => Algebra.linearMap Qb ℂ ∘ₗ b.coord β
  let S := Finset.univ.biUnion fun p : Fin s × Φ.ι => (H p.1 p.2).support.biUnion fun d => (b.repr ((H p.1 p.2).coeff d)).support
  have dθ := fun i => (h.th i).1
  refine tuple_of_proportional_forms (τ := Fin s × S) (fun t i => cut (L t.2) (H t.1 i)) (fun ⟨t, β⟩ i => ⟨cut_hom (h1 _ _).1, fun d => by rw [coeff_cut]; exact Subtype.prop _, fun j v => ?_⟩) fun v => ?_
  · have dD := ((h.df (cut (L β) (H t i))).mul ((dθ j).comp (differentiable_matrix_mulVec₂ a))).sub ((h.df (cut (L β) (H t j))).mul ((dθ i).comp (differentiable_matrix_mulVec₂ a)))
    have d2 := ((dθ Φ.o).comp (differentiable_matrix_mulVec₂ a)).mul dD
    refine sub_eq_zero.1 (eq_zero_of_entire_mul_eq_zero ((dθ Φ.o).comp (differentiable_matrix_mulVec₂ a)) dD (ne_comp h u _) (eq_zero_of_entire_mul_eq_zero (dθ Φ.o) d2 (h.ne _) fun w => ?_) v)
    by_contra hw
    obtain ⟨N, m, hN, hm⟩ := Θ.exists_rat (isOpen_ne_fun ((dθ Φ.o).mul d2).continuous continuous_const) ⟨w, hw⟩
    rw [eP] at hm
    have av : a *ᵥ Φ.P z *ᵥ rq N m = Φ.P z *ᵥ rq N (φ *ᵥ m) := by
      rw [mulVec_mulVec, ← k, ← mulVec_mulVec]
      congr 1
      funext r; simp [rq, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    have y := al N hN m
    have y' := al N hN (φ *ᵥ m)
    rw [← av] at y'
    generalize Φ.P z *ᵥ rq N m = x at hm y y'
    simp only [Set.mem_setOf_eq, Pi.mul_apply, Pi.sub_apply, Function.comp, mul_ne_zero_iff] at hm
    have f : ∀ G : MP Φ.ι ℂ, G.IsHomogeneous e → eval (uj Φ z Φ.o x) G = (Φ.θ Φ.o z x)⁻¹ ^ e * frm Φ z G x := fun G a => D.eval_smul a _ _
    have sm : ∀ i (w : ℂ), (⟨_, y' i⟩ : Qb) • w = (Φ.θ Φ.o z (a *ᵥ x))⁻¹ * Φ.θ i z (a *ᵥ x) * w := fun _ _ => rfl
    have q : (⟨_, y' j⟩ : Qb) • eval (uj Φ z Φ.o x) (H t i) = (⟨_, y' i⟩ : Qb) • eval (uj Φ z Φ.o x) (H t j) := by
      rw [sm, sm, f _ (h1 _ _).1, f _ (h1 _ _).1]
      linear_combination (Φ.θ Φ.o z (a *ᵥ x))⁻¹ * (Φ.θ Φ.o z x)⁻¹ ^ e * (h1 t i).2.2 j x
    have q' := congrArg (L β) q
    rw [map_smul, map_smul, ← ev_cut _ y, ← ev_cut _ y, f _ (cut_hom (h1 _ _).1), f _ (cut_hom (h1 _ _).1)] at q'
    rw [sm, sm] at q'
    refine hm.2.2 (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hm.2.1) (pow_ne_zero e (inv_ne_zero hm.1))) ?_)
    linear_combination q'
  · obtain ⟨t, i, x⟩ := h2 v
    have : H t i = ∑ β ∈ S, C (b β) * cut (L β) (H t i) := by
      ext d
      simp only [coeff_sum, coeff_C_mul, coeff_cut]
      by_cases hd : d ∈ (H t i).support
      · conv_lhs => rw [← b.linearCombination_repr ((H t i).coeff d), Finsupp.linearCombination_apply]
        rw [Finsupp.sum_of_support_subset _ (s := S) (fun β hβ => Finset.mem_biUnion.2 ⟨(t, i), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨d, hd, hβ⟩⟩) _ (by simp)]
        exact Finset.sum_congr rfl fun β _ => mul_comm _ _
      · simp [notMem_support_iff.1 hd]
    rw [this, frm, map_sum] at x
    obtain ⟨β, hβ, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero x
    rw [map_mul] at x
    exact ⟨(t, ⟨β, hβ⟩), i, right_ne_zero_of_mul x⟩

end MumfordTateTateForms.LG.LevelRing.Q

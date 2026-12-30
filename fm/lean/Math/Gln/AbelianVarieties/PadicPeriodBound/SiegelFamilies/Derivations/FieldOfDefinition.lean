import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.AlgebraicTuples
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.AnalyticDerivations
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Q
open B
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ} {a Y X' : Mat ℂ g} {φ : Mx g ℤ}
  {f f' f'' : (Fin g → ℂ) → ℂ}

theorem partialDeriv_const_eq_zero₃ (k : Fin g) (c : ℂ) (v) : pd k (fun _ => c) v = 0 := by simp [pd]
def J1 (g : ℕ) (K : IntermediateField ℚ ℂ) : Subring ((Fin g → ℂ) → ℂ) where
  carrier := {f | DifferentiableAt ℂ f 0 ∧ f 0 ∈ K ∧ ∀ k, pd k f 0 ∈ K}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2.1 b.2.1, fun k => (partialDeriv_mul a.1 b.1 k).symm ▸ add_mem (mul_mem (a.2.2 k) b.2.1) (mul_mem a.2.1 (b.2.2 k))⟩
  add_mem' a b := ⟨a.1.add b.1, add_mem a.2.1 b.2.1, fun k => (partialDeriv_add a.1 b.1 k).symm ▸ add_mem (a.2.2 k) (b.2.2 k)⟩
  neg_mem' a := ⟨a.1.neg, neg_mem a.2.1, fun k => by simpa [pd, fderiv_neg] using a.2.2 k⟩
  one_mem' := ⟨differentiableAt_const _, one_mem _, fun k => (partialDeriv_const_eq_zero₃ k 1 0).symm ▸ zero_mem _⟩
  zero_mem' := ⟨differentiableAt_const _, zero_mem _, fun k => (partialDeriv_const_eq_zero₃ k 0 0).symm ▸ zero_mem _⟩
theorem const_mem_oneJetsOver {c} (h : c ∈ K) : (fun _ => c) ∈ J1 g K := ⟨differentiableAt_const _, h, fun k => (partialDeriv_const_eq_zero₃ k c 0).symm ▸ zero_mem _⟩
theorem partialDeriv_quotient_at_zero (d : DifferentiableAt ℂ f 0) (d' : DifferentiableAt ℂ f' 0) (n0 : f' 0 ≠ 0) (e : ∀ᶠ v in 𝓝 0, f' v * f v = f'' v) (k) :
    pd k f 0 = (pd k f'' 0 * f' 0 - f'' 0 * pd k f' 0) / f' 0 ^ 2 := by
  have := partialDeriv_mul d' d k
  rw [pd, EventuallyEq.fderiv_eq e, ← pd] at this
  rw [this, ← e.self_of_nhds]; field_simp; ring
theorem partialDeriv_quotient_mem_field (d : DifferentiableAt ℂ f 0) (a : f' ∈ J1 g K) (b : f'' ∈ J1 g K) (n0 : f' 0 ≠ 0) (e : ∀ᶠ v in 𝓝 0, f' v * f v = f'' v) (k) : pd k f 0 ∈ K :=
  partialDeriv_quotient_at_zero d a.1 n0 e k ▸ div_mem (sub_mem (mul_mem (b.2.2 k) a.2.1) (mul_mem b.2.1 (a.2.2 k))) (pow_mem a.2.1 2)
theorem partialDeriv_comp_mulVec₂ (d : DifferentiableAt ℂ f 0) (a : Mat ℂ g) : DifferentiableAt ℂ (fun v => f (a *ᵥ v)) 0 ∧ ∀ k, pd k (fun v => f (a *ᵥ v)) 0 = ∑ m, pd m f 0 * a m k := by
  have c : HasFDerivAt f (fderiv ℂ f 0) (LinearMap.toContinuousLinearMap a.mulVecLin 0) := by rw [map_zero]; exact d.hasFDerivAt
  have e := c.comp 0 (LinearMap.toContinuousLinearMap a.mulVecLin).hasFDerivAt
  refine ⟨e.differentiableAt, fun k => (congrArg (fun L => L (Pi.single k 1)) e.fderiv).trans ((fderiv_eq_partialDeriv_dotProduct f 0 _).trans ?_)⟩
  simp [dotProduct]

section
variable (F : Φ.Fam l) (hz : z ∈ Φ.T) (hK : Φ.fld z ≤ K) (h : FibreProperties Φ z K) {j} (hj : Φ.θ j z 0 ≠ 0)
include F hz hK
theorem th0 (i) : Φ.θ i z 0 ∈ K := by
  obtain ⟨c, r, e⟩ := F.zero
  exact (e z hz).1 i ▸ hK (LevelRing.Z.reg_fld Φ z (c i).2)
include h hj
omit F hz hK in
theorem eventually_theta_ne_zero_and_mulVec (a : Mat ℂ g) : ∀ᶠ v in 𝓝 0, Φ.θ j z v ≠ 0 ∧ Φ.θ j z (a *ᵥ v) ≠ 0 := ((h.th j).1.continuous.continuousAt.eventually_ne hj).and
  (((h.th j).1.comp (differentiable_matrix_mulVec₂ a)).continuous.continuousAt.eventually_ne (by simpa using hj))
omit F hz hK in
theorem partialDeriv_thetaQuotient (i) : DifferentiableAt ℂ (fun v => uj Φ z j v i) 0 ∧ ∀ k, pd k (fun v => uj Φ z j v i) 0 =
    (pd k (Φ.θ i z) 0 * Φ.θ j z 0 - Φ.θ i z 0 * pd k (Φ.θ j z) 0) / Φ.θ j z 0 ^ 2 :=
  have d := (((h.th j).1 0).inv hj).mul ((h.th i).1 0)
  ⟨d, partialDeriv_quotient_at_zero d ((h.th j).1 0) hj ((eventually_theta_ne_zero_and_mulVec h hj 0).mono fun _ e => mul_inv_cancel_left₀ e.1 _)⟩
theorem thetaQuotient_mem_oneJetsOver (i) : (fun v => uj Φ z j v i) ∈ J1 g K := by
  have t := th0 F hz hK
  refine ⟨(partialDeriv_thetaQuotient h hj i).1, mul_mem (inv_mem (t j)) (t i), fun k => ?_⟩
  obtain ⟨c, e⟩ := h.wr k i j
  rw [(partialDeriv_thetaQuotient h hj i).2, e]
  exact div_mem (sum_mem fun p _ => mul_mem (c p).2 (mul_mem (t _) (t _))) (pow_mem (t _) 2)
theorem eval_thetaQuotient_mem_oneJetsOver {G} (k : G ∈ PolynomialsWithCoeffsInField Φ.ι K) : (fun v => eval (uj Φ z j v) G) ∈ J1 g K := by
  have : (fun v => eval (uj Φ z j v) G) = ∑ d ∈ G.support, (fun _ => G.coeff d) * ∏ i, (fun v => uj Φ z j v i) ^ d i := by
    funext v; simp [eval_eq']
  exact this ▸ sum_mem fun d _ => mul_mem (const_mem_oneJetsOver (k d)) (prod_mem fun i _ => pow_mem (thetaQuotient_mem_oneJetsOver F hz hK h hj i) _)
theorem partialDeriv_logDeriv_mem_field (k) : DifferentiableAt ℂ (fun v => ThetaLogDeriv Φ z j v k) 0 ∧ ∀ m, pd m (fun v => ThetaLogDeriv Φ z j v k) 0 ∈ K := by
  have d : DifferentiableAt ℂ (fun v => ThetaLogDeriv Φ z j v k) 0 := (AH.differentiable_partialDeriv (h.th j).1 k 0).mul (((h.th j).1 0).inv hj)
  refine ⟨d, fun m => ?_⟩
  obtain ⟨c, e⟩ := F.hs m k j
  have t := th0 F hz hK
  rw [partialDeriv_quotient_at_zero d ((h.th j).1 0) hj ((eventually_theta_ne_zero_and_mulVec h hj 0).mono fun _ e => mul_div_cancel₀ _ e.1), mul_comm, mul_comm (pd k _ _), e z hz]
  exact div_mem (sum_mem fun p _ => mul_mem (hK (LevelRing.Z.reg_fld Φ z (c p).2)) (mul_mem (t _) (t _))) (pow_mem (t _) 2)
omit F hz hK h in
theorem pick {e} {H : Φ.ι → MP Φ.ι ℂ} (hom : ∀ i, (H i).IsHomogeneous e) {i} (x : frm Φ z (H i) 0 ≠ 0)
    (p : frm Φ z (H i) 0 * Φ.θ j z (a *ᵥ 0) = frm Φ z (H j) 0 * Φ.θ i z (a *ᵥ 0)) : eval (uj Φ z j 0) (H j) ≠ 0 := by
  rw [mulVec_zero] at p
  rw [uj, D.eval_smul (hom j)]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) (left_ne_zero_of_mul (p ▸ mul_ne_zero x hj))
theorem a_mem (t : Tup Φ z a K) (m k) : a m k ∈ K := by
  obtain ⟨e, s, H, h1, h2⟩ := t
  obtain ⟨t, o, x⟩ := h2 0
  obtain ⟨L, l0, l1⟩ := exists_cut K
  obtain ⟨Θ, -, -, -, -, eθ⟩ := F.klein z hz
  have := Θ.imm 0 (fun m => L (a m k)) ((∑ m, pd m (Φ.θ j z) 0 * L (a m k)) / Φ.θ j z 0) fun i => by
    have d := partialDeriv_comp_mulVec₂ (partialDeriv_thetaQuotient h hj i).1 a
    have b := partialDeriv_quotient_mem_field d.1 (eval_thetaQuotient_mem_oneJetsOver F hz hK h hj (h1 t j).2.1) (eval_thetaQuotient_mem_oneJetsOver F hz hK h hj (h1 t i).2.1) (pick hj (fun i => (h1 t i).1) x ((h1 t o).2.2 j 0))
      ((eventually_theta_ne_zero_and_mulVec h hj a).mono fun v e => by
        have := (h1 t i).2.2 j v
        simp only [uj, D.eval_smul (h1 t _).1, Pi.smul_apply, smul_eq_mul, frm] at this ⊢
        rw [mul_assoc, mul_left_comm (eval _ _), ← this, mul_comm (eval _ _), inv_mul_cancel_left₀ e.2]) k
    have c : L (pd k (fun v => uj Φ z j (a *ᵥ v) i) 0) = 0 := by
      rw [← mul_one (pd _ _ _)]; exact (L.map_smul (⟨_, b⟩ : K) 1).trans (by rw [l0, smul_zero])
    have c' : ∀ m, L (pd m (fun v => uj Φ z j v i) 0 * a m k) = pd m (fun v => uj Φ z j v i) 0 * L (a m k) := fun m =>
      L.map_smul (⟨_, (thetaQuotient_mem_oneJetsOver F hz hK h hj i).2.2 m⟩ : K) _
    rw [d.2, map_sum] at c
    simp only [c'] at c
    simp only [(partialDeriv_thetaQuotient h hj i).2, div_mul_eq_mul_div, ← Finset.sum_div, div_eq_zero_iff, pow_ne_zero 2 hj, or_false, sub_mul, Finset.sum_sub_distrib,
      mul_assoc (Φ.θ i z 0), mul_right_comm _ (Φ.θ j z 0), ← Finset.mul_sum, ← Finset.sum_mul] at c
    rw [eθ, fderiv_eq_partialDeriv_dotProduct, dotProduct, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination c
  simpa [show L (a m k) = 0 from congrFun this m] using l1 (a m k)
theorem Y_mem (u : IsUnit a) (t : Tup Φ z a K) (hP : Φ.P z * cm φ = a * Φ.P z) (hη : Φ.η z * cm φ = Y * Φ.P z + X' * Φ.η z) (kX : ∀ k m, X' k m ∈ K) (k m) :
    Y k m ∈ K := by
  have ka := a_mem F hz hK h hj t
  obtain ⟨e, s, H, h1, h2⟩ := t
  have ne : ∀ t i v, frm Φ z (H t i) v ≠ 0 → ∀ o, frm Φ z (H t o) ≠ 0 := fun t i v x o e => ne_comp h u o (funext
    (eq_zero_of_entire_mul_eq_zero (h.df _) ((h.th o).1.comp (differentiable_matrix_mulVec₂ a)) (Function.ne_iff.2 ⟨v, x⟩) fun v => ((h1 t i).2.2 o v).trans (by simp [e])))
  obtain ⟨c, G, hG⟩ := h.psi (τ := {t // ∀ i, frm Φ z (H t i) ≠ 0}) (H := fun t => H t) hP hη kX (fun t i => (h1 t i).1) (fun t i => (h1 t i).2.1)
    (fun t i => (h1 t i).2.2) (fun t => t.2) (fun v => by obtain ⟨t, i, x⟩ := h2 v; exact ⟨⟨t, ne t i v x⟩, i, x⟩) k
  obtain ⟨t, o, x⟩ := h2 0
  obtain ⟨g1, g2⟩ := hG ⟨t, ne t o 0 x⟩ j j
  have lg := partialDeriv_logDeriv_mem_field F hz hK h hj
  have d1 := partialDeriv_comp_mulVec₂ (lg k).1 a
  have d2 := (analyticEverywhere_mulVec Y k 0).differentiableAt
  have e3 := HasFDerivAt.fun_sum (u := Finset.univ) fun r _ => (lg r).1.hasFDerivAt.const_mul (X' k r)
  have d3 : DifferentiableAt ℂ (fun v => (X' *ᵥ ThetaLogDeriv Φ z j v) k) 0 := e3.differentiableAt
  have p3 : pd m (fun v => (X' *ᵥ ThetaLogDeriv Φ z j v) k) 0 = ∑ r, X' k r * pd m (fun v => ThetaLogDeriv Φ z j v r) 0 :=
    (congrArg (fun L => L (Pi.single m 1)) e3.fderiv).trans (by simp [pd])
  have b := partialDeriv_quotient_mem_field (((d1.1.fun_sub d2).fun_sub d3).fun_sub (differentiableAt_const c)) (eval_thetaQuotient_mem_oneJetsOver F hz hK h hj (h1 t j).2.1) (eval_thetaQuotient_mem_oneJetsOver F hz hK h hj g1)
    (pick hj (fun i => (h1 t i).1) x ((h1 t o).2.2 j 0)) ((eventually_theta_ne_zero_and_mulVec h hj a).mono fun v e => g2 v e.1 e.2) m
  rw [partialDeriv_sub ((d1.1.fun_sub d2).fun_sub d3) (differentiableAt_const c), partialDeriv_sub (d1.1.fun_sub d2) d3, partialDeriv_sub d1.1 d2, d1.2, p3, partialDeriv_const_eq_zero₃, partialDeriv_mulVec] at b
  convert sub_mem (sub_mem (sum_mem fun r (_ : r ∈ Finset.univ) => mul_mem ((lg k).2 r) (ka r m)) (sum_mem fun r (_ : r ∈ Finset.univ) => mul_mem (kX k r) ((lg r).2 m))) b using 1
  ring
end

theorem shift (a : Mat ℂ g) : ∃ N : ℕ, IsUnit (N : Mat ℂ g) ∧ IsUnit ((N : Mat ℂ g) - a) := by
  obtain ⟨_, ⟨N, rfl⟩, h⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finite (a.finite_spectrum.insert 0)
  rw [Set.mem_insert_iff, not_or, spectrum.notMem_iff, map_natCast] at h
  exact ⟨N, map_natCast (algebraMap ℂ (Mat ℂ g)) N ▸ (Ne.isUnit h.1).map _, h.2⟩
theorem nat_cm (P : HalfPeriodMatrix g) (N : ℕ) : P * cm (N : Mx g ℤ) = (N : Mat ℂ g) * P := by
  rw [← nsmul_one, ← nsmul_one, map_nsmul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem deRhamMatrix_eq_block (u : IsUnit (Φ.per z).det) (hP : Φ.P z * cm φ = a * Φ.P z) (hη : Φ.η z * cm φ = Y * Φ.P z + X' * Φ.η z) : dRm Φ z φ = AH.blk a 0 Y X' := by
  rw [dRm, ← mul_nonsing_inv_cancel_right _ (AH.blk a 0 Y X') u]
  congr 1
  refine mulVec_injective (funext fun x => funext fun s => mul_left_cancel₀ two_pi_I_ne_zero ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec.eq_1 (AH.blk a 0 Y X'), dotProduct, Finset.mul_sum, Fin.sum_univ_add]
  simp only [mul_left_comm _ (AH.blk a 0 Y X' _ _), ← P_eq, ← η_eq]
  induction s using Fin.addCases with
  | left s => rw [← P_eq, mulVec_mulVec]; erw [hP]; rw [← mulVec_mulVec]; simp [AH.blk, mulVec.eq_1 a, dotProduct, -Fin.natAdd_eq_addNat, -mulVec_mulVec]
  | right s => rw [← η_eq, mulVec_mulVec]; erw [hη]; rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
               simp [AH.blk, mulVec.eq_1 Y, mulVec.eq_1 X', dotProduct, -Fin.natAdd_eq_addNat, -mulVec_mulVec]
theorem sub_cm {P : HalfPeriodMatrix g} (N : ℕ) (k : P * cm φ = a * P) : P * cm ((N : Mx g ℤ) - φ) = ((N : Mat ℂ g) - a) * P := by
  rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, k, nat_cm]
theorem one_fld {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (T : M → IntermediateField ℚ ℂ → Prop) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (h : ∀ x, ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ K ≥ E, T x K) (s : ∀ K, F ≤ K → ∀ x y, T x K → T y K → T (x - y) K) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ F ≤ K ∧ ∀ x, T x K := by
  choose E hE hE' using h
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  refine ⟨F ⊔ (E 0 ⊔ ⨆ i, E (b i)), inferInstance, le_sup_left, fun x => ?_⟩
  let A : AddSubgroup M := .ofSub {φ | T φ (F ⊔ (E 0 ⊔ ⨆ i, E (b i)))} ⟨0, hE' 0 _ (le_sup_of_le_right le_sup_left)⟩ fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact s _ le_sup_left x y hx hy
  have : Submodule.span ℤ (Set.range b) ≤ A.toIntSubmodule := Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    hE' (b i) _ (le_sup_of_le_right (le_sup_of_le_right (le_iSup (fun i => E (b i)) i))))
  exact this (hb.ge Submodule.mem_top)
theorem fin_le (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] : F ≤ Qb := fun x hx =>
  mem_algebraicClosure_iff.2 ((IntermediateField.isAlgebraic_iff (x := ⟨x, hx⟩)).1 (.of_finite ..))
theorem exists_numberField_forall_endomorphism_tuple (F : Φ.Fam l) (hz : Alg Φ z) (h0 : FibreProperties Φ z K) (L : FactorMatrixRelation (Φ.P z) (Φ.η z) (StandardAlternatingMatrix₂ ℤ g))
    (hT : ∀ (φ : Mx g ℤ) (a : Mat ℂ g), Φ.P z * cm φ = a * Φ.P z → Tup Φ z a Set.univ) : ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ Φ.fld z ≤ K ∧
      ∀ (φ : Mx g ℤ) (a : Mat ℂ g), Φ.P z * cm φ = a * Φ.P z → Tup Φ z a K := by
  have fd := hz.2
  obtain ⟨R, -, -, r, -⟩ := L.inv
  have un : ∀ (φ : Mx g ℤ) (a : Mat ℂ g), Φ.P z * cm φ = a * Φ.P z → a = Φ.P z * cm φ * R := fun φ a k => by rw [k, Matrix.mul_assoc, r, mul_one]
  have q : ∀ φ : ComplexLinearIntegralMatrices (Φ.P z), Tup Φ z (Φ.P z * cm φ.1 * R) Qb := by
    rintro ⟨φ, a, k⟩
    obtain ⟨N, u, u'⟩ := shift a
    have := algebraicTuple_sub F hz.1 (K := Qb) (fin_le _) h0.nz
      (tuple_over_algebraic_numbers F hz h0 u (nat_cm _ N) (hT _ _ (nat_cm _ N))) (tuple_over_algebraic_numbers F hz h0 u' (sub_cm N k) (hT _ _ (sub_cm N k)))
    rwa [sub_sub_cancel, un φ a k] at this
  have : Module.Finite ℤ (ComplexLinearIntegralMatrices (Φ.P z)) := Module.Finite.of_injective (ComplexLinearIntegralMatrices (Φ.P z)).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  obtain ⟨K, k, k0, t⟩ := one_fld (fun (φ : ComplexLinearIntegralMatrices (Φ.P z)) K => Tup Φ z (Φ.P z * cm φ.1 * R) K) (Φ.fld z) (fun φ => exists_finiteDimensional_tuple (q φ)) fun K k0 x y hx hy => by
    have := algebraicTuple_sub F hz.1 k0 h0.nz hx hy
    rwa [← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub, ← AddSubgroupClass.coe_sub] at this
  refine ⟨K, k, k0, fun φ a k => ?_⟩
  rw [un φ a k]
  exact t ⟨φ, a, k⟩
theorem deRhamMatrix_mem_field (F : Φ.Fam l) (hz : z ∈ Φ.T) (k0 : Φ.fld z ≤ K) (h : FibreProperties Φ z K) (L : FactorMatrixRelation (Φ.P z) (Φ.η z) (StandardAlternatingMatrix₂ ℤ g))
    (t : ∀ (φ : Mx g ℤ) (a : Mat ℂ g), Φ.P z * cm φ = a * Φ.P z → Tup Φ z a K) (k : Φ.P z * cm φ = a * Φ.P z) (s s') : dRm Φ z φ s s' ∈ K := by
  obtain ⟨R, S, rs, -, ad⟩ := L.inv
  obtain ⟨j, hj⟩ := h.nz 0
  have e : Φ.η z * cm φ = Φ.η z * cm φ * R * Φ.P z + Φ.η z * cm φ * S * Φ.η z := by
    rw [Matrix.mul_assoc _ R, Matrix.mul_assoc _ S, ← Matrix.mul_add, rs, Matrix.mul_one]
  have ad := ad φ a k
  generalize Φ.η z * cm φ * R = Y, Φ.η z * cm φ * S = X' at e ad
  have kX : ∀ u v, X' u v ∈ K := fun u v => a_mem F hz k0 h hj (t _ _ ad) v u
  obtain ⟨N, -, u⟩ := shift a
  have kY := Y_mem F hz k0 h hj u (t _ _ (sub_cm N k)) (sub_cm N k) (Y := -Y) (X' := (N : Mat ℂ g) - X')
    (by rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, nat_cm, Matrix.neg_mul, e]; abel)
    fun u v => sub_mem (a_mem F hz k0 h hj (t _ _ (nat_cm _ N)) u v) (kX u v)
  rw [deRhamMatrix_eq_block h.unit k e]
  obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective s <;> obtain ⟨s' | s', rfl⟩ := finSumFinEquiv.surjective s' <;>
    simp only [AH.blk, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  exacts [a_mem F hz k0 h hj (t φ a k) s s', K.zero_mem, neg_mem_iff.1 (kY s s'), kX s s']
end Q
open Q B

theorem fldRow_of (hS : Stk) (hH : HeatRow) (hP : SpanRow) (hR : RelRow) (hC : ChowRow) (hT : TupRow) : FldRow := by
  intro K₀ n g Φ Z c l _ hZ F z hz
  have L := lm_of hZ F hz.1
  obtain ⟨K, k, k0, t⟩ := exists_numberField_forall_endomorphism_tuple F hz (fb_of hS hH hP hR hC hZ F hz.1 le_rfl) L (hT _ _ _ Φ Z c l hZ F z hz.1)
  exact ⟨K, k, fun φ a e => ⟨t φ a e, deRhamMatrix_mem_field F hz.1 k0 (fb_of hS hH hP hR hC hZ F hz.1 k0) L t e⟩⟩

end MumfordTateTateForms.LG.LevelRing

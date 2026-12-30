import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.CocycleExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction

noncomputable section

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

variable {p : ℕ} [Fact p.Prime]

theorem continuous_addHom_map_padic_smul₂ {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (t : ℚ_[p])
    (v : padicRationalSpace p h) : f (t • v) = algebraMap ℚ_[p] ℂ_[p] t * f v := by
  have h1 : Continuous fun t : ℚ_[p] => f (t • v) := hf.comp (continuous_id.smul continuous_const)
  have h2 : Continuous fun t : ℚ_[p] => algebraMap ℚ_[p] ℂ_[p] t * f v :=
    AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.mul continuous_const
  have := (Padic.denseRange_ratCast p).equalizer h1 h2 (funext fun q => by
    simp only [Function.comp_apply]
    rw [Rat.cast_smul_eq_qsmul ℚ_[p] q v, map_rat_smul f q v, map_ratCast, Rat.smul_def])
  exact congrFun this t

theorem continuous_addHom_eq_sum_single {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (v : padicRationalSpace p h) :
    f v = ∑ i, algebraMap ℚ_[p] ℂ_[p] (v i) * f (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [continuous_addHom_map_padic_smul₂ f hf]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

variable {e : ℕ} (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p]))

def combinedFunctional (ρ : Fin (1 + e)) : padicRationalSpace p (1 + e) →+ ℂ_[p] :=
  Fin.addCases (motive := fun _ => padicRationalSpace p (1 + e) →+ ℂ_[p]) (fun _ => c0) up ρ

theorem fin_castAdd_zero_one_add : (Fin.castAdd e (0 : Fin 1) : Fin (1 + e)) = 0 := by
  ext
  simp

theorem fin_natAdd_one_ne_zero (l : Fin e) : (Fin.natAdd 1 l : Fin (1 + e)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this

theorem combinedFunctional_act (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hHT : isHodgeTateLatticeAction p e act c0 up) (σ : padicInertiaSubgroup p) (ρ : Fin (1 + e)) (a : padicRationalSpace p (1 + e)) :
    combinedFunctional c0 up ρ (act σ a) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if ρ = 0 then 1 else 0) * σ • combinedFunctional c0 up ρ a := by
  induction ρ using Fin.addCases with
  | left i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp only [combinedFunctional, Fin.addCases_left, fin_castAdd_zero_one_add, if_true, pow_one]
    exact hHT.2.2.2.2.2.1 σ a
  | right l =>
    simp only [combinedFunctional, Fin.addCases_right, if_neg (fin_natAdd_one_ne_zero l), pow_zero, one_mul]
    exact hHT.2.2.2.2.2.2.1 σ l a

theorem combinedFunctional_cont (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hHT : isHodgeTateLatticeAction p e act c0 up) (ρ : Fin (1 + e)) : Continuous (combinedFunctional c0 up ρ) := by
  induction ρ using Fin.addCases with
  | left i =>
    simp only [combinedFunctional, Fin.addCases_left]
    exact hHT.2.2.1
  | right l =>
    simp only [combinedFunctional, Fin.addCases_right]
    exact hHT.2.2.2.1 l

def functionalMatrix : Matrix (Fin (1 + e)) (Fin (1 + e)) ℂ_[p] :=
  fun ρ i => combinedFunctional c0 up ρ (Pi.single i 1)

theorem functionalMatrix_indep (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hHT : isHodgeTateLatticeAction p e act c0 up) (lam : Fin (1 + e) → ℂ_[p])
    (hl : ∀ i, ∑ ρ, lam ρ * functionalMatrix c0 up ρ i = 0) : lam = 0 := by
  have hall : ∀ a, ∑ ρ, lam ρ * combinedFunctional c0 up ρ a = 0 := by
    intro a
    simp_rw [fun ρ => continuous_addHom_eq_sum_single (combinedFunctional c0 up ρ) (combinedFunctional_cont c0 up act hHT ρ) a,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hl i
    simp only [functionalMatrix] at this
    calc ∑ ρ, lam ρ * (algebraMap ℚ_[p] ℂ_[p] (a i) * combinedFunctional c0 up ρ (Pi.single i 1))
        = algebraMap ℚ_[p] ℂ_[p] (a i) * ∑ ρ, lam ρ * combinedFunctional c0 up ρ (Pi.single i 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have hsplit : ∀ a, lam (Fin.castAdd e 0) * c0 a + ∑ l, lam (Fin.natAdd 1 l) * up l a = 0 := by
    intro a
    have := hall a
    rw [Fin.sum_univ_add] at this
    simpa [combinedFunctional] using this
  obtain ⟨h0, hu⟩ := hHT.2.2.2.2.2.2.2 _ _ hsplit
  funext ρ
  induction ρ using Fin.addCases with
  | left i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h0
  | right l => exact congrFun hu l

theorem functionalMatrix_unit (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hHT : isHodgeTateLatticeAction p e act c0 up) : IsUnit (functionalMatrix c0 up).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 hdet
  apply hv0
  refine functionalMatrix_indep c0 up act hHT v fun i => ?_
  have := congrFun hv i
  simpa [Matrix.vecMul, dotProduct] using this

theorem functionalMatrix_act (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hHT : isHodgeTateLatticeAction p e act c0 up) (σ : padicInertiaSubgroup p) (ρ i : Fin (1 + e)) :
    ∑ j, (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i j) * functionalMatrix c0 up ρ j =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if ρ = 0 then 1 else 0) * σ • functionalMatrix c0 up ρ i := by
  have h1 := continuous_addHom_eq_sum_single (combinedFunctional c0 up ρ) (combinedFunctional_cont c0 up act hHT ρ)
    (act σ (Pi.single i 1))
  rw [combinedFunctional_act c0 up act hHT] at h1
  simp only [functionalMatrix]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  show algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom (latticeActionMatrixEntry p act σ i j)) = _
  rw [congruenceLevelSet_mat_coe hHT.1]

open Matrix in
theorem freeRankOneTaylorStatementD_proof : freeRankOneTaylorStatementD p := by
  intro e act c0 up hHT
  classical
  set Φ := functionalMatrix c0 up with hΦ
  have hu : IsUnit Φ.det := functionalMatrix_unit c0 up act hHT
  have huT : IsUnit Φᵀ.det := by rw [Matrix.det_transpose]; exact hu
  have hγΦ : ∀ r ρ, ∑ i, (Φᵀ)⁻¹ r i * Φ ρ i = if r = ρ then 1 else 0 := by
    intro r ρ
    have := congrFun (congrFun (Matrix.nonsing_inv_mul Φᵀ huT) r) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨(Φᵀ)⁻¹, (Matrix.isUnit_nonsing_inv_iff).2 ((Matrix.isUnit_iff_isUnit_det _).2 huT), ?_⟩
  intro σ r
  have hs : ∀ x : ℂ_[p], σ • x = galoisRingHom p σ x := fun _ => rfl
  set D : Fin (1 + e) → ℂ_[p] := fun j => ∑ i, (σ • (Φᵀ)⁻¹ r i) *
    (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i j) -
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if r = 0 then 1 else 0) * (Φᵀ)⁻¹ r j with hD
  have hDΦ : ∀ ρ, ∑ j, D j * Φ ρ j = 0 := by
    intro ρ
    simp only [hD, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e1 : ∀ i, ∑ j, σ • (Φᵀ)⁻¹ r i * (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i j) * Φ ρ j =
        σ • (Φᵀ)⁻¹ r i * ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if ρ = 0 then 1 else 0) *
          σ • Φ ρ i) := by
      intro i
      rw [← functionalMatrix_act c0 up act hHT σ ρ i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [e1]
    have e2 : ∑ i, σ • (Φᵀ)⁻¹ r i * ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if ρ = 0 then 1 else 0) *
        σ • Φ ρ i) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if ρ = 0 then 1 else 0) *
          σ • (∑ i, (Φᵀ)⁻¹ r i * Φ ρ i) := by
      rw [hs, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hs, ← hs]
      ring
    have e3 : ∑ j, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if r = 0 then 1 else 0) * (Φᵀ)⁻¹ r j * Φ ρ j =
        (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (if r = 0 then 1 else 0) * ∑ j, (Φᵀ)⁻¹ r j * Φ ρ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e2, e3, hγΦ r ρ]
    by_cases hrρ : r = ρ
    · subst hrρ
      rw [if_pos rfl, hs, map_one, sub_self]
    · rw [if_neg hrρ, hs, map_zero, mul_zero, mul_zero, sub_self]
  have hD0 : D = 0 := by
    have hv : D ᵥ* Φᵀ = 0 := by
      funext ρ
      simpa [Matrix.vecMul, dotProduct] using hDΦ ρ
    calc D = D ᵥ* (Φᵀ * (Φᵀ)⁻¹) := by rw [Matrix.mul_nonsing_inv _ huT, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
  intro j
  have := congrFun hD0 j
  simp only [hD, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

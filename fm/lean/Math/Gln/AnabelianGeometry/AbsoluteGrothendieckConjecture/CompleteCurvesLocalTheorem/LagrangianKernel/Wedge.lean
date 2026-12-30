import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.InvariantFrame.SeriesCombinations

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame Matrix PowerSeries
noncomputable section

section Ring
variable {S : Type} [CommRing S] {R : ℕ}

def wedgeFixedVectorMap (c : Fin R → S) : (Fin R → S) →ₗ[S] (Fin (R * R) → S) where
  toFun := wg c
  map_add' u v := by funext q; simp only [wg, Pi.add_apply]; ring
  map_smul' a v := by funext q; simp only [wg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem wedge_add_right (c u v : Fin R → S) : wg c (u + v) = wg c u + wg c v := (wedgeFixedVectorMap c).map_add u v
theorem wedge_sub_right₂ (c u v : Fin R → S) : wg c (u - v) = wg c u - wg c v := (wedgeFixedVectorMap c).map_sub u v
theorem wedge_neg_right (c u : Fin R → S) : wg c (-u) = -wg c u := (wedgeFixedVectorMap c).map_neg u
theorem wedge_zero_right (c : Fin R → S) : wg c 0 = 0 := (wedgeFixedVectorMap c).map_zero
theorem wedge_smul_right (c : Fin R → S) (a : S) (v : Fin R → S) : wg c (a • v) = a • wg c v := (wedgeFixedVectorMap c).map_smul a v
theorem wedge_sum_right {ι : Type} (c : Fin R → S) (s : Finset ι) (v : ι → Fin R → S) :
    wg c (∑ i ∈ s, v i) = ∑ i ∈ s, wg c (v i) := map_sum (wedgeFixedVectorMap c) v s
theorem wedge_self_eq_zero (c : Fin R → S) : wg c c = 0 := by funext q; simp only [wg, Pi.zero_apply]; ring
theorem wedge_smul_left₂ (c : Fin R → S) (a : S) (v : Fin R → S) : wg (a • c) v = a • wg c v := by
  funext q; simp only [wg, Pi.smul_apply, smul_eq_mul]; ring
theorem wedge_sub_eq_zero_iff {c u v : Fin R → S} : wg c (u - v) = 0 ↔ wg c u = wg c v := by rw [wedge_sub_right₂, sub_eq_zero]

theorem ringHom_map_wedge {S' : Type} [CommRing S'] (φ : S →+* S') (c v : Fin R → S) (q : Fin (R * R)) :
    φ (wg c v q) = wg (fun r => φ (c r)) (fun r => φ (v r)) q := by simp only [wg, map_sub, map_mul]

theorem wedge_finProdFinEquiv₂ (c v : Fin R → S) (i j : Fin R) : wg c v (finProdFinEquiv (i, j)) = v i * c j - v j * c i := by
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [wg, h.1, h.2]

theorem wedge_eq_zero_iff {c v : Fin R → S} : wg c v = 0 ↔ ∀ i j, v i * c j = v j * c i :=
  ⟨fun h i j => sub_eq_zero.mp (by rw [← wedge_finProdFinEquiv₂, h]; rfl), fun h => funext fun _ => sub_eq_zero.mpr (h _ _)⟩

theorem sum_divNat_modNat_eq_sum_sum₂ (f : Fin R → Fin R → S) : ∑ q : Fin (R * R), f q.divNat q.modNat = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

def matrixTensorProduct (A B : Matrix (Fin R) (Fin R) S) : Matrix (Fin (R * R)) (Fin (R * R)) S :=
  Matrix.of fun q q' => A q.divNat q'.divNat * B q.modNat q'.modNat

theorem kronecker_mulVec_wedge (A B : Matrix (Fin R) (Fin R) S) (c v : Fin R → S) (q : Fin (R * R)) :
    (matrixTensorProduct A B *ᵥ wg c v) q = (A *ᵥ v) q.divNat * (B *ᵥ c) q.modNat - (B *ᵥ v) q.modNat * (A *ᵥ c) q.divNat := by
  refine (sum_divNat_modNat_eq_sum_sum₂ fun i j => A q.divNat i * B q.modNat j * (v i * c j - v j * c i)).trans ?_
  simp only [mulVec, dotProduct]
  rw [mul_comm (∑ i, B q.modNat i * v i), Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem wedge_mulVec_mulVec₂ (A : Matrix (Fin R) (Fin R) S) (c v : Fin R → S) :
    wg (A *ᵥ c) (A *ᵥ v) = matrixTensorProduct A A *ᵥ wg c v := funext fun q => (kronecker_mulVec_wedge A A c v q).symm

theorem kronecker_fin_mul_kronecker (A B A' B' : Matrix (Fin R) (Fin R) S) :
    matrixTensorProduct A B * matrixTensorProduct A' B' = matrixTensorProduct (A * A') (B * B') := by
  ext q q'
  refine (sum_divNat_modNat_eq_sum_sum₂ fun i j => A q.divNat i * B q.modNat j * (A' i q'.divNat * B' j q'.modNat)).trans ?_
  simp only [matrixTensorProduct, of_apply, mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def tensorSumShift (T : Matrix (Fin R) (Fin R) S) (μ : S) : Matrix (Fin (R * R)) (Fin (R * R)) S :=
  matrixTensorProduct T 1 + matrixTensorProduct 1 T - μ • 1

theorem wedgeOperator_mulVec_wedge (T : Matrix (Fin R) (Fin R) S) (μ : S) (c v : Fin R → S) :
    tensorSumShift T μ *ᵥ wg c v = wg c (T *ᵥ v) + wg (T *ᵥ c) v - μ • wg c v := by
  rw [tensorSumShift, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
  funext q
  simp only [Pi.sub_apply, Pi.add_apply, kronecker_mulVec_wedge, one_mulVec, wg]; ring

theorem wedgeOperator_map {S' : Type} [CommRing S'] (φ : S →+* S') (T : Matrix (Fin R) (Fin R) S) (μ : S) :
    (tensorSumShift T μ).map φ = tensorSumShift (T.map φ) (φ μ) := by
  ext q q'
  simp only [tensorSumShift, matrixTensorProduct, map_apply, Matrix.sub_apply, Matrix.add_apply, of_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_add, map_mul, one_apply, apply_ite φ, map_one, map_zero]

theorem wedgeOperator_cube_of_idempotent {P : Matrix (Fin R) (Fin R) S} (hP : P * P = P) :
    tensorSumShift P 1 * tensorSumShift P 1 * tensorSumShift P 1 = tensorSumShift P 1 := by
  have h1 : matrixTensorProduct P 1 * matrixTensorProduct P 1 = matrixTensorProduct P 1 := by rw [kronecker_fin_mul_kronecker, hP, mul_one]
  have h2 : matrixTensorProduct 1 P * matrixTensorProduct 1 P = matrixTensorProduct 1 P := by rw [kronecker_fin_mul_kronecker, hP, mul_one]
  have h3 : matrixTensorProduct 1 P * matrixTensorProduct P 1 = matrixTensorProduct P 1 * matrixTensorProduct 1 P := by simp only [kronecker_fin_mul_kronecker, mul_one, one_mul]
  rw [tensorSumShift, one_smul]
  generalize matrixTensorProduct P 1 = a at *
  generalize matrixTensorProduct 1 P = b at *
  have h4 : ∀ z, a * (a * z) = a * z := fun z => by rw [← mul_assoc, h1]
  have h5 : ∀ z, b * (b * z) = b * z := fun z => by rw [← mul_assoc, h2]
  have h6 : ∀ z, b * (a * z) = a * (b * z) := fun z => by rw [← mul_assoc, h3, mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h1, h2, h3, h4, h5, h6]
  abel

theorem wedge_contraction (c v l : Fin R → S) (j : Fin R) :
    ∑ i, wg c v (finProdFinEquiv (i, j)) * l i = (∑ i, v i * l i) * c j - (∑ i, c i * l i) * v j := by
  simp only [wedge_finProdFinEquiv₂, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end Ring

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {R m : ℕ}

theorem wedge_ThP_eq_ThP_wedge {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {c : Fin R → IteratedPowerSeries K} {μ : IteratedPowerSeries K} (hc : ThP T c = μ • c)
    (v : Fin R → IteratedPowerSeries K) : wg c (ThP T v) = ThP (tensorSumShift T μ) (wg c v) := by
  have h : ∀ i, (T *ᵥ c) i = μ * c i - PlaneEulerOperator (c i) := fun i => eq_sub_of_add_eq' (congrFun hc i)
  have hs : ∀ f g : IteratedPowerSeries K, PlaneEulerOperator (f - g) = PlaneEulerOperator f - PlaneEulerOperator g := fun f g => by simp [PlaneEulerOperator, mul_sub]
  funext q
  simp only [ThP, wedgeOperator_mulVec_wedge, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wg, h, hs, planeEulerOperator_mul]
  ring

theorem eigQ_iff_eigP_wedge {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {c : Fin R → IteratedPowerSeries K} {μ : IteratedPowerSeries K} (hc : ThP T c = μ • c)
    (x : K) (v : Fin R → IteratedPowerSeries K) : IsPlaneEigenvectorModulo T c x v ↔ IsThetaEigenvector (tensorSumShift T μ) x (wg c v) := by
  rw [IsPlaneEigenvectorModulo, wedge_sub_eq_zero_iff, wedge_ThP_eq_ThP_wedge hc, wedge_smul_right, funext_iff]; rfl

omit [CharZero K] in
theorem wedge_ivC (c : Fin R → IteratedPowerSeries K) (e : Fin m → Fin R → IteratedPowerSeries K) (G : Matrix (Fin m) (Fin m) (PowerSeries K))
    (i : Fin m) : wg c (ivC e G i) = ivC (fun l => wg c (e l)) G i := by
  simp only [ivC, wedge_sum_right, wedge_smul_right]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel

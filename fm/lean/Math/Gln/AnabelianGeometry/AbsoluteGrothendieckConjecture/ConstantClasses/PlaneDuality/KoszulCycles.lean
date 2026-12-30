import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormMatrix

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open Matrix
noncomputable section
variable {A : Type} [CommRing A] {R : ℕ}

def koszulCycleMatrix (φ : Fin R → A) (r0 : Fin R) : Matrix (Fin R) (Fin R) A :=
  φ r0 • (1 : Matrix (Fin R) (Fin R) A) - vecMulVec φ (Pi.single r0 1)

theorem K_cyc (φ : Fin R → A) (r0 l : Fin R) : koszulCycleMatrix φ r0 l ⬝ᵥ φ = 0 := by
  have : koszulCycleMatrix φ r0 *ᵥ φ = 0 := by
    unfold koszulCycleMatrix
    rw [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
    funext i
    simp [mul_comm]
  exact congrFun this l

theorem K_vec (φ : Fin R → A) (r0 : Fin R) {v : Fin R → A} (hv : v ⬝ᵥ φ = 0) : v ᵥ* koszulCycleMatrix φ r0 = φ r0 • v := by
  unfold koszulCycleMatrix
  rw [vecMul_sub, vecMul_smul, vecMul_one, vecMul_vecMulVec, hv, zero_smul, sub_zero]

theorem koszulCycleMatrix_map {S : Type} [CommRing S] (j : S →+* A) (φ : Fin R → S) (r0 l : Fin R) :
    j ∘ koszulCycleMatrix φ r0 l = koszulCycleMatrix (j ∘ φ) r0 l := by
  funext i
  simp only [koszulCycleMatrix, Function.comp_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, one_apply,
    Pi.single_apply, smul_eq_mul, map_sub, map_mul, apply_ite j, map_one, map_zero]

theorem leibniz_defect_eq_dotProduct_mulVec (E : A → A) (hEa : ∀ a b, E (a + b) = E a + E b) (hEm : ∀ a b, E (a * b) = E a * b + a * E b)
    (ι : A →+* A) (hιE : ∀ a, ι (E a) = E (ι a)) (B T : Matrix (Fin R) (Fin R) A) (v v' : Fin R → A) :
    E (v ⬝ᵥ (B *ᵥ (ι ∘ v'))) + v ⬝ᵥ (B *ᵥ (ι ∘ v')) - ((E ∘ v + T *ᵥ v) ⬝ᵥ (B *ᵥ (ι ∘ v')) +
      v ⬝ᵥ (B *ᵥ (ι ∘ (E ∘ v' + T *ᵥ v')))) = v ⬝ᵥ ((B.map E + B - Tᵀ * B - B * T.map ι) *ᵥ (ι ∘ v')) := by
  have e : ι ∘ (E ∘ v' + T *ᵥ v') = E ∘ (ι ∘ v') + T.map ι *ᵥ (ι ∘ v') := by
    rw [← ringHom_comp_mulVec₂]
    funext i
    simp [hιE]
  rw [e, AbsoluteGrothendieck.W71.Du.derivation_dotProduct E hEa hEm, AbsoluteGrothendieck.W71.Du.E_mulVec E hEa hEm]
  simp only [sub_mulVec, add_mulVec, mulVec_add, ← mulVec_mulVec, dotProduct_add, dotProduct_sub, add_dotProduct]
  rw [dotProduct_mulVec v Tᵀ, vecMul_transpose]
  ring

theorem form_eq_zero_of_koszulCycleMatrix [IsDomain A] (ι : A →+* A) (hι : Function.Injective ι) (Md : Matrix (Fin R) (Fin R) A)
    (φ : Fin R → A) (r0 : Fin R) (h0 : φ r0 ≠ 0)
    (hK : ∀ l l', koszulCycleMatrix φ r0 l ⬝ᵥ (Md *ᵥ (ι ∘ koszulCycleMatrix φ r0 l')) = 0) (v v' : Fin R → A) (hv : v ⬝ᵥ φ = 0)
    (hv' : v' ⬝ᵥ φ = 0) : v ⬝ᵥ (Md *ᵥ (ι ∘ v')) = 0 := by
  have e : koszulCycleMatrix φ r0 * (Md * ((koszulCycleMatrix φ r0).map ι)ᵀ) = 0 := by
    ext l l'
    exact hK l l'
  have e2 : (v ᵥ* koszulCycleMatrix φ r0) ⬝ᵥ (Md *ᵥ (ι ∘ (v' ᵥ* koszulCycleMatrix φ r0))) = 0 := by
    rw [ringHom_comp_vecMul₂, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, e,
      zero_mulVec, dotProduct_zero]
  rw [K_vec φ r0 hv, K_vec φ r0 hv'] at e2
  have e3 : ι ∘ (φ r0 • v') = ι (φ r0) • (ι ∘ v') := by
    funext i
    simp
  rw [e3, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e2
  exact (mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left h0)).resolve_left ((map_ne_zero_iff ι hι).2 h0)

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual

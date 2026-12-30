import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineComparison.ComparisonMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped TensorProduct Matrix Classical
noncomputable section
namespace ArtinAllFieldsProofs.InvariantBasisComparison
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def cyc {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (φ : R →+* R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | k + 1 => M * (cyc M φ k).map φ

theorem cmpInv {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p)
    (hGa : ∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a)
    (hGσ : ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) {n : ℕ} (ρV : Γ p → GL (Fin n) (OE E))
    (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (g : Γ p)
    (h : (ρV g).val.map ((rB p _).comp (aR p _)) * P.map (mσ _ g).B = P) :
    act σB (toL ρV) g (P.map G) = P.map G := by
  have e := congrArg (fun M => M.map G) h
  simp only [Matrix.map_mul] at e
  rw [Matrix.map_map, Matrix.map_map] at e
  unfold act
  conv_rhs => rw [← e]
  congr 1
  · ext i j
    simp only [Matrix.map_apply, Function.comp_apply, RingHom.coe_comp]
    rw [hGa]
    rfl
  · ext i j
    simp only [Matrix.map_apply, Function.comp_apply]
    rw [hGσ]

theorem cmpPhi {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p)
    (hGφ : ∀ z, G ((mφ p _).B z) = coeffTensorMap (Qp p) φB (G z)) {n : ℕ}
    (P A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (h : P.map (mφ p _).B = P * A0) (f : ℕ) :
    (P.map G).map (⇑(coeffTensorMap (Qp p) φB))^[f] = P.map G * cyc (A0.map G) (coeffTensorMap (Qp p) φB).toRingHom f := by
  have h1 : (P.map G).map (coeffTensorMap (Qp p) φB) = P.map G * A0.map G := by
    have e := congrArg (fun M => M.map G) h
    simp only [Matrix.map_mul] at e
    rw [← e, Matrix.map_map, Matrix.map_map]
    congr 1
    funext z
    exact (hGφ z).symm
  induction f with
  | zero => simp [cyc]
  | succ k ih =>
    rw [Function.iterate_succ', ← Matrix.map_map, ih, cyc]
    have : ((P.map G * cyc (A0.map G) (coeffTensorMap (Qp p) φB).toRingHom k)).map (coeffTensorMap (Qp p) φB) =
        (P.map G * cyc (A0.map G) (coeffTensorMap (Qp p) φB).toRingHom k).map (coeffTensorMap (Qp p) φB).toRingHom := rfl
    rw [this, Matrix.map_mul]
    have h2 : (P.map G).map (coeffTensorMap (Qp p) φB).toRingHom = P.map G * A0.map G := h1
    rw [h2, mul_assoc]

theorem cmpUnit {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p)
    (hGt : IsUnit (G (tB p (OE E)))) {n : ℕ} (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (c : ℕ)
    (h : P * Q = tB p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))) : IsUnit (P.map G) := by
  obtain ⟨u, hu⟩ := hGt
  have e := congrArg (fun M => M.map G) h
  simp only [Matrix.map_mul] at e
  have hM : (tB p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))).map G =
      (G (tB p (OE E)) ^ c) • (1 : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p)) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have key : P.map G * (Q.map G * ((↑(u⁻¹ ^ c) : Qp p ⊗[ℤ_[p]] Bcris p) •
      (1 : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p)))) = 1 := by
   rw [← mul_assoc, e, hM, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← hu, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse key)
end ArtinAllFieldsProofs.InvariantBasisComparison

import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CompletionSplitting.Equivariance
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus Module
open scoped TensorProduct
namespace ArtinGaloisProofs.CircleQuotientSplitting
noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]
  {z : Fl p} {n : ℕ}

theorem circleQuotientMk_eq_zero_of_mem (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (hx : x ∈ UniformiserPowSubgroup z n) : mkC z n x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 hx

section Shift
variable (hn : PolynomialVariableImage p R ^ n ∣ (p : R)) (hnt : ∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) (hX : PolynomialVariableImage p R ∣ (p : R))

theorem mk_mul_mk (a b : R) : (Ideal.Quotient.mk (Ideal.span {PolynomialVariableImage p R ^ n, (p : R)}) a) * Ideal.Quotient.mk _ b =
    Ideal.Quotient.mk _ (a * b) := (map_mul _ a b).symm

def mulXLinear : TruncatedResidueRing p R n →ₗ[ZMod p] TruncatedResidueRing p R n where
  toFun v := Ideal.Quotient.mk _ (PolynomialVariableImage p R) * v
  map_add' := mul_add _
  map_smul' c v := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [RingHom.id_apply, zsmul_mk, mk_mul_mk, mk_mul_mk, zsmul_mk]
    congr 1; ring

theorem mulXLinear_apply (v : TruncatedResidueRing p R n) : mulXLinear (p := p) v = Ideal.Quotient.mk _ (PolynomialVariableImage p R) * v := rfl

theorem Psi_X (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (r : R) :
    Psi (z := z) (TruncatedResidueBasis hn hnt hX) x (Ideal.Quotient.mk _ (PolynomialVariableImage p R * r)) =
      Psi (TruncatedResidueBasis hn hnt hX) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 x) (Ideal.Quotient.mk _ r) := by
  have key : (Psi (z := z) (TruncatedResidueBasis hn hnt hX) x) ∘ₗ mulXLinear =
      Psi (TruncatedResidueBasis hn hnt hX) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 x) := by
    refine (TruncatedResidueBasis hn hnt hX).ext fun j => ?_
    rw [LinearMap.comp_apply, Psi_basis, mulX_mulX, Bn_apply_eq_ee]
    rw [mulXLinear_apply, ee, mk_mul_mk, ← mul_assoc, ← pow_succ']
    by_cases hk : (j.1 : ℕ) + 1 < n
    · have e : (Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ ((j.1:ℕ) + 1) * bb p R j.2) : TruncatedResidueRing p R n) =
          TruncatedResidueBasis hn hnt hX (⟨(j.1:ℕ)+1, hk⟩, j.2) := by rw [Bn_apply_eq_ee]; rfl
      rw [e, Psi_basis]
    · have e : (j.1:ℕ) + 1 = n := by omega
      rw [e, mk_Xn, map_zero, circleQuotientMk_eq_zero_of_mem _ (mulX_mem_uniformiserPowSubgroup z n x), Finsupp.single_zero]
  have := LinearMap.congr_fun key (Ideal.Quotient.mk _ r)
  rw [LinearMap.comp_apply, mulXLinear_apply, mk_mul_mk] at this
  exact this

theorem splittingMap_X_pow (k : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) (r : R) :
    Psi (z := z) (TruncatedResidueBasis hn hnt hX) x (Ideal.Quotient.mk _ (PolynomialVariableImage p R ^ k * r)) =
      Psi (TruncatedResidueBasis hn hnt hX) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z k x) (Ideal.Quotient.mk _ r) := by
  induction k generalizing x with
  | zero => rw [pow_zero, one_mul, mulX_zero]
  | succ k ih =>
    rw [pow_succ', mul_assoc, Psi_X, ih, mulX_mulX, add_comm]

theorem Psi_nsmul (m : ℕ) (x : ArtinGalois.FrobeniusAnnulusCircle.Circ p) :
    Psi (z := z) (TruncatedResidueBasis hn hnt hX) (m • x) = m • Psi (TruncatedResidueBasis hn hnt hX) x :=
by
  induction m with
  | zero => rw [zero_smul, zero_smul, Psi_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, Psi_add, ih]

end Shift
end
end ArtinGaloisProofs.CircleQuotientSplitting

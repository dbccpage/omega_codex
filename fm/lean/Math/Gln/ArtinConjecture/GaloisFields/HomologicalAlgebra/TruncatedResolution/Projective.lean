import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.TruncatedComplex
set_option autoImplicit false
open scoped Matrix
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.FreeResolutionFromExactness
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)

theorem hYk (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn) : Fr.d nn * DifferentialInnerInverse Fr nn * Fr.d nn = Fr.d nn := by
  rw [DifferentialInnerInverse, dif_pos hex]; exact hex.choose_spec

variable (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn)
include hex

theorem differentialInnerInverse_mul_idempotent : DifferentialInnerInverse Fr nn * Fr.d nn * (DifferentialInnerInverse Fr nn * Fr.d nn) = DifferentialInnerInverse Fr nn * Fr.d nn := by
  calc DifferentialInnerInverse Fr nn * Fr.d nn * (DifferentialInnerInverse Fr nn * Fr.d nn) = DifferentialInnerInverse Fr nn * (Fr.d nn * DifferentialInnerInverse Fr nn * Fr.d nn) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hYk Fr nn hex]

theorem Em_idem (k : ℕ) : TruncationIdempotent Fr nn k * TruncationIdempotent Fr nn k = TruncationIdempotent Fr nn k := by
  rcases lt_trichotomy k nn with h | h | h
  · rw [Em_lt Fr nn h, Matrix.one_mul]
  · subst h
    rw [Em_eq]
    have h := differentialInnerInverse_mul_idempotent Fr k hex
    simp only [sub_mul, mul_sub, one_mul, mul_one, h]
    abel
  · rw [Em_gt Fr nn h, Matrix.zero_mul]

theorem kill (z : Fin (Fr.m (nn + 1)) → MonoidAlgebra ℤ Γ) : (z ᵥ* Fr.d nn) ᵥ* TruncationIdempotent Fr nn nn = 0 := by
  rw [Em_eq, Matrix.vecMul_vecMul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hYk Fr nn hex, sub_self,
    Matrix.vecMul_zero]

omit hex in
theorem pass {c : ℕ} (M : Matrix (Fin (Fr.m nn)) (Fin c) (MonoidAlgebra ℤ Γ)) (hM : Fr.d nn * M = 0) :
    TruncationIdempotent Fr nn nn * M = M := by
  rw [Em_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hM, Matrix.mul_zero, sub_zero]

theorem img_mem (k : ℕ) (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) : (mF (TruncationIdempotent Fr nn k)).hom x ∈ TruncationTerm Fr nn k := by
  rw [mem_truncationTerm_iff, mF_hom_eq_vecMul, Matrix.vecMul_vecMul, Em_idem Fr nn hex]

def rT (k : ℕ) : Rep.free ℤ Γ (Fin (Fr.m k)) ⟶ TruncatedResolutionTerm Fr nn k :=
  Rep.ofHom ⟨(mF (TruncationIdempotent Fr nn k)).hom.toLinearMap.codRestrict (TruncationTerm Fr nn k) (img_mem Fr nn hex k),
    fun g => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun ((mF (TruncationIdempotent Fr nn k)).hom.isIntertwining' g) x)⟩

abbrev iT (k : ℕ) : TruncatedResolutionTerm Fr nn k ⟶ Rep.free ℤ Γ (Fin (Fr.m k)) :=
  Rep.subtype (Rep.free ℤ Γ (Fin (Fr.m k))) (TruncationTerm Fr nn k) (Wk_le_comap_free_action Fr nn k)

omit hex in
theorem iT_hom_apply (k : ℕ) (x : TruncatedResolutionTerm Fr nn k) : (iT Fr nn k).hom x = (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) := rfl

theorem truncationRetraction_apply (k : ℕ) (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) :
    (((rT Fr nn hex k).hom x : TruncationTerm Fr nn k) : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) = (mF (TruncationIdempotent Fr nn k)).hom x := rfl

theorem iT_comp_rT_eq_id (k : ℕ) : iT Fr nn k ≫ rT Fr nn hex k = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => Subtype.ext ?_))
  exact LinearMap.mem_eqLocus.1 x.2

theorem projective_truncationTerm (k : ℕ) : Projective (TruncatedResolutionTerm Fr nn k) :=
  Retract.projective ⟨iT Fr nn k, rT Fr nn hex k, iT_comp_rT_eq_id Fr nn hex k⟩

end ArtinGaloisProofs.HomComplexMatrixModel

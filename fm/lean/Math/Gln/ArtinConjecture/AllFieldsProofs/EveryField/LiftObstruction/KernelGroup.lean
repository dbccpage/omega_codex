import Gln.ArtinConjecture.AllFieldsProofs.EveryField.LiftObstruction.MatrixIdeals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction
open ArtinAllFields.EF.EveryFieldAutomorphy
variable {n : ℕ} {R : Type} [CommRing R]


variable (n) in
abbrev IdealMatrixQuotient (I I' : Ideal R) : Type :=
  ↥(I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) ⧸
    (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)).comap (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)).subtype

open Classical in
def toA (I I' : Ideal R) (m : ArtinAllFields.Gal.Mat n R) : IdealMatrixQuotient n I I' :=
  if h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) then Submodule.Quotient.mk ⟨m, h⟩ else 0

variable {I I' : Ideal R}

theorem toA_of {m : ArtinAllFields.Gal.Mat n R} (h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : toA I I' m = Submodule.Quotient.mk ⟨m, h⟩ := dif_pos h

theorem toA_add {m m' : ArtinAllFields.Gal.Mat n R} (h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (h' : m' ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    toA I I' (m + m') = toA I I' m + toA I I' m' := by
  rw [toA_of h, toA_of h', toA_of (add_mem h h'), ← Submodule.Quotient.mk_add]; rfl

theorem toA_sub {m m' : ArtinAllFields.Gal.Mat n R} (h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (h' : m' ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    toA I I' (m - m') = toA I I' m - toA I I' m' := by
  rw [toA_of h, toA_of h', toA_of (sub_mem h h'), ← Submodule.Quotient.mk_sub]; rfl

theorem toA_eq_iff {m m' : ArtinAllFields.Gal.Mat n R} (h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (h' : m' ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    toA I I' m = toA I I' m' ↔ m - m' ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  rw [toA_of h, toA_of h', Submodule.Quotient.eq]; rfl

theorem toA_eq_zero_iff {m : ArtinAllFields.Gal.Mat n R} (h : m ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : toA I I' m = 0 ↔ m ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  rw [toA_of h, Submodule.Quotient.mk_eq_zero]; rfl

def idealMatrixQuotientOut (t : IdealMatrixQuotient n I I') : ArtinAllFields.Gal.Mat n R := ((Submodule.Quotient.mk_surjective _ t).choose : (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))).1

theorem idealMatrixQuotientOut_mem (t : IdealMatrixQuotient n I I') : idealMatrixQuotientOut t ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := ((Submodule.Quotient.mk_surjective _ t).choose : (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))).2

theorem toQuotient_idealMatrixQuotientOut (t : IdealMatrixQuotient n I I') : toA I I' (idealMatrixQuotientOut t) = t := by
  rw [toA_of (idealMatrixQuotientOut_mem t)]; exact (Submodule.Quotient.mk_surjective _ t).choose_spec

instance [Finite R] : Finite (IdealMatrixQuotient n I I') := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)

theorem torsion_kernelQuotient_nsmul_eq_zero {𝔫 : Ideal R} {q : ℕ} (hq : (q : R) ∈ 𝔫) (h : 𝔫 * I ≤ I') (t : IdealMatrixQuotient n I I') : q • t = 0 := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  have e : q • (Submodule.Quotient.mk ⟨m, hm⟩ : IdealMatrixQuotient n I I') = Submodule.Quotient.mk (q • ⟨m, hm⟩) :=
    (map_nsmul (Submodule.mkQ _) q _).symm
  rw [e, Submodule.Quotient.mk_eq_zero]
  show q • m ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))
  rw [← Nat.cast_smul_eq_nsmul R]
  exact scal_mem (fun i hi => h (Ideal.mul_mem_mul hq hi)) hm

theorem near_left {𝔫 : Ideal R} (hI : 𝔫 * I ≤ I') {y e : ArtinAllFields.Gal.Mat n R} (hy : y - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (he : e ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    y * e - e ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  have : y * e - e = (y - 1) * e := by rw [sub_mul, one_mul]
  rw [this]; exact mono hI (mul_mem_mul hy he)

theorem near_right {𝔫 : Ideal R} (hI : 𝔫 * I ≤ I') {y e : ArtinAllFields.Gal.Mat n R} (hy : y - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (he : e ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    e * y - e ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  have : e * y - e = e * (y - 1) := by rw [mul_sub, mul_one]
  rw [this]; exact mono (by rw [mul_comm]; exact hI) (mul_mem_mul he hy)

theorem sq_small {𝔫 : Ideal R} (hI : 𝔫 * I ≤ I') (hI𝔫 : I ≤ 𝔫) {e e' : ArtinAllFields.Gal.Mat n R} (he : e ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)))
    (he' : e' ∈ (I • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) : e * e' ∈ (I' • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) :=
  mono ((Ideal.mul_mono_left hI𝔫).trans hI) (mul_mem_mul he he')

theorem one_near {𝔫 : Ideal R} {y y' : ArtinAllFields.Gal.Mat n R} (hy : y - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) (hy' : y' - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R))) :
    y * y' - 1 ∈ (𝔫 • ⊤ : Submodule R (ArtinAllFields.Gal.Mat n R)) := by
  have : y * y' - 1 = (y - 1) * y' + (y' - 1) := by noncomm_ring
  rw [this]; exact add_mem (mul_right_mem hy y') hy'

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftObstruction

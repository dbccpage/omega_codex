import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.RamificationAwayFromP
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TransposeSemisimple
set_option autoImplicit false
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties
variable {p n : ℕ} [Fact p.Prime]

def inverseTransposeGL₃ (A : GL (Fin n) (Ql p)) : GL (Fin n) (Ql p) :=
  ⟨(A⁻¹).valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem inverseTransposeGL_val (A : GL (Fin n) (Ql p)) : (inverseTransposeGL₃ A).val = (A⁻¹).valᵀ := rfl

theorem inverseTransposeGL_mul (A B : GL (Fin n) (Ql p)) : inverseTransposeGL₃ (A * B) = inverseTransposeGL₃ A * inverseTransposeGL₃ B :=
  Units.ext (by simp [inverseTransposeGL_val, mul_inv_rev, Matrix.transpose_mul])

theorem inverseTransposeGL_one : inverseTransposeGL₃ (1 : GL (Fin n) (Ql p)) = 1 := Units.ext (by simp [inverseTransposeGL_val])

theorem rep_one {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) : ρ 1 = 1 := by
  have := hr.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  simpa using this.symm

theorem rep_inv {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) {g : AbsGaloisRat} (hg : g ∈ Gal F) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have := hr.1 g hg g⁻¹ ((Gal F).inv_mem hg)
  rw [mul_inv_cancel, rep_one hr] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem cc_inv {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_right (RegularReciprocity.PolarisationSign.cc_sq' hc)

theorem complexConj_mul_mul_mem_gal₃ {F : Fld} [NumberField F] [IsCMField F] {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ Gal F) :
    c * g * c ∈ Gal F :=
  RegularReciprocity.PolarisationSign.conj_mem RegularReciprocity.basic (Or.inr inferInstance) c hc g hg

theorem dual_rep {F : Fld} [NumberField F] [IsCMField F] {ρ : Rep p n} (hr : IsRep F ρ) (hs : RegularReciprocity.St.IsSemisimpleOver F ρ)
    {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) :
    AutomorphicRepresentationsGL.IsRepQ (Gal F) (fun g => inverseTransposeGL₃ (ρ (c * g * c))) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (fun g => inverseTransposeGL₃ (ρ (c * g * c))) := by
  have hcc := RegularReciprocity.PolarisationSign.cc_sq' hc
  have hci := cc_inv hc
  have hval : ∀ g ∈ Gal F, (inverseTransposeGL₃ (ρ (c * g * c))).val = (ρ (c * g⁻¹ * c)).valᵀ := fun g hg => by
    have e : (c * g * c)⁻¹ = c * g⁻¹ * c := by rw [mul_inv_rev, mul_inv_rev, hci, ← mul_assoc]
    rw [inverseTransposeGL_val, ← rep_inv hr (complexConj_mul_mul_mem_gal₃ hc hg), e]
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ?_⟩
  · show inverseTransposeGL₃ (ρ (c * (a * b) * c)) = inverseTransposeGL₃ (ρ (c * a * c)) * inverseTransposeGL₃ (ρ (c * b * c))
    have e : c * (a * b) * c = (c * a * c) * (c * b * c) := by
      rw [show (c * a * c) * (c * b * c) = c * a * (c * c) * b * c by group, hcc]; group
    rw [← inverseTransposeGL_mul, ← hr.1 _ (complexConj_mul_mul_mem_gal₃ hc ha) _ (complexConj_mul_mul_mem_gal₃ hc hb), e]
  · refine ContinuousOn.congr (f := fun g => (ρ (c * g⁻¹ * c)).valᵀ) ?_ fun g hg => hval g hg
    have h1 : ContinuousOn (fun g => (ρ (c * g⁻¹ * c)).val) (Gal F) :=
      hr.2.comp (Continuous.continuousOn (by fun_prop)) fun g hg => complexConj_mul_mul_mem_gal₃ hc (inv_mem hg)
    have h2 := (continuous_id (X := Matrix (Fin n) (Fin n) (Ql p))).matrix_transpose.comp_continuousOn h1
    exact h2
  · have h1 : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) ρ := fun V hV => hs V hV
    have h2 := UnitarySimilitudeShimura.SemisimpleMatrixFamilies.semisimple_conj₂ (s := c) (fun g hg => by rw [hci]; exact complexConj_mul_mul_mem_gal₃ hc hg)
      (fun g hg => by rw [hci]; exact complexConj_mul_mul_mem_gal₃ hc hg) h1
    refine UnitarySimilitudeShimura.SemisimpleMatrixFamilies.semisimple_inverse_transpose (R := fun g => ρ (c⁻¹ * g * c)) (fun g hg => ?_) h2
    rw [hval g hg, hci]

end ArtinGaloisProofs.FormLocalProperties

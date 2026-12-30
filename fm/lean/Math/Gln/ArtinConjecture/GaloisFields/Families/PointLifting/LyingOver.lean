import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.Integrality
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly
variable [ArtinGalois.Fam.CanP]
variable {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦)

theorem lift_pt (fi : FIn) (i : 𝓦.I) {k₀ k : 𝓦.Kf} (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (Q : Ideal (hW.𝓕 i k).TT)
    (x₀ : (hW.𝓕 i k₀).TT →+* DworkFamily.St.Ql B.p) (hQ : Q.comap (eT hW i hk) ≤ RingHom.ker x₀) :
    ∃ x : (hW.𝓕 i k).TT →+* DworkFamily.St.Ql B.p, Q ≤ RingHom.ker x ∧ x.comp (eT hW i hk) = x₀ := by
  let ι := Ideal.quotientMap Q (eT hW i hk) le_rfl
  let f : (hW.𝓕 i k₀).TT ⧸ Q.comap (eT hW i hk) →+* DworkFamily.St.Ql B.p := Ideal.Quotient.lift _ x₀ (fun a ha => hQ ha)
  obtain ⟨y, hy⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_lift ι Ideal.quotientMap_injective
    ((eT_integral hW fi i hk).quotient) f
  refine ⟨y.comp (Ideal.Quotient.mk Q), fun a ha => ?_, RingHom.ext fun a => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · have := RingHom.congr_fun hy (Ideal.Quotient.mk _ a)
    simp only [ι, f, RingHom.comp_apply, Ideal.quotientMap_mk] at this
    exact this

end ArtinGaloisProofs.AnchorLifting

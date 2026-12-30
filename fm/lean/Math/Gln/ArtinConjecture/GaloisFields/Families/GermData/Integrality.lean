import Gln.ArtinConjecture.GaloisFields.Families.GermData.IntegralPowerSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GermIntegrality
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.JG

theorem intg (U : At) (V : GermData U) : ArtinGalois.IntegralGermMap.IsIntegralGermMap U V := by
  have : PComplete U.B.p U.c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete ArtinGalois.Fam.coefficientRingProperties_holds U.c
  have : IsFiniteZpModule U.B.p (WeightGroup U.Gr.D) := ArtinGaloisProofs.f6_64.WeightGroup_isFiniteZpModule U.Gr.D
  obtain ⟨ρ, hρ⟩ := key U V
  obtain ⟨x, -, hgx⟩ := V.toGerm
  intro s
  refine ⟨ρ (push U.c.O (ContinuousMonoidHom.snd (WeightGroup U.Gr.D) (Dg U.Gr.D)) s), ?_⟩
  rw [← RingHom.comp_apply V.g, ArtinGaloisProofs.F9_germ.toGerm_sig hgx]
  show V.j (ArtinGaloisProofs.F9_germ.iwasawaToGerm U.Gr.D U.c (push U.c.O (ContinuousMonoidHom.snd (WeightGroup U.Gr.D) (Dg U.Gr.D)) s)) = _
  rw [← RingHom.comp_apply V.j, hρ]
  rfl

end ArtinGaloisProofs.GermIntegrality

theorem ArtinGalois.IntegralGermMap.germMapIntegral_holds : ArtinGalois.IntegralGermMap.GermMapIntegral := by
  unfold ArtinGalois.IntegralGermMap.GermMapIntegral
  exact ArtinGaloisProofs.GermIntegrality.intg

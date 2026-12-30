import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceHypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.ThetaPrimitive
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slices.BasicForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Statement
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.MeasureOfLayers
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.Sign
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.GaloisSystem
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.LagrangianBundles.TrueSliceHypotheses

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {M : Model G B}
  (s : M.Slices) (hF : Main.FamilyTheorems) (h2 : Main.PartB2 Δ) (𝔰 : Fam.Source M.setting.B)

theorem hyp : SliceTheory.Inst.Hyp (s.tidy hF).𝒯 (𝔰.values _) := ⟨𝔰.input.laws, (s.tidy hF).prim hF 𝔰.input, s.cut₀.mu, s.cut₀.laws, s.tidy_H hF⟩

variable (h : SliceTheory.Inst.Hyp s.𝒯 (𝔰.values _))
include hF h2 h

theorem ample : (SliceTheory.Meas.of s.𝒯 (𝔰.values _)).Ample :=
  (SliceTheory.Meas.of_laws h).ample (SliceTheory.Meas.of_sign _ h.laws) (SliceTheory.Meas.of_flips h) (s.isTrue hF 𝔰.input 𝔰.isStd (SliceTheory.Meas.of_laws h))

theorem pure : (SliceTheory.Meas.of s.𝒯 (𝔰.values _)).Pure ∧ LagrangianBundles.Pure s.𝒯 (𝔰.values _) := Purity₂.pure 𝔰 h (by apply ample <;> assumption)

end ArtinSoluble.L.LagrangianBundles.TrueSliceHypotheses

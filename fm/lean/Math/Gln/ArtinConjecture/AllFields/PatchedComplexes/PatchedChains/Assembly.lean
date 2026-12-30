import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.KatzExtension
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoints
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Join
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Assembly
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.AllTwists
namespace ArtinAllFields.CyclicPatchedModules.Patched.Imports
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O} (H : Pa.Imports) (tow : SphereSpectrum.HasTowers Pa)
  (tr : p ≠ 2 → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p], Tr.TraceCongruence p κ)
include H tow tr

theorem isReal : IsReal Pa Pa.toEnds.theory :=
  have P := Sd.partI H
  ⟨H, P.gives, P.theory, P.theory.partII (tow.congruence H P.gives P P.theory tr)⟩

theorem partIII : Pa.toEnds.theory.EisensteinDivisorTheorem :=
  have R := H.isReal tow tr
  Theory.partIII R.partI R.partII R.moves

theorem exists_isXi {F : Fld E} {S : F.Lev} (hF : F.F1) (hd : S.IsDeep) (hS : S.Large) {n : ℕ} {𝔰 : Ideal (S.𝔸 O (n + 1))} (s : S.IsSeedPt 𝔰) :
    ∃ θ : S.BoundedMeasures 𝔰, Pa.toEnds.theory.IsKatz θ ∧ ∀ T, S.DeepLE T → Pa.toEnds.theory.GeneratesXiIdeal θ T :=
  have R := H.isReal tow tr
  (Sd.exists_extends H hS s).imp fun _ h => ⟨h.1, fun _ => Theory.EisensteinDivisorTheorem.isXi (H.partIII tow tr) R.partI R.partII hF hd hS h.1 h.2⟩

end ArtinAllFields.CyclicPatchedModules.Patched.Imports

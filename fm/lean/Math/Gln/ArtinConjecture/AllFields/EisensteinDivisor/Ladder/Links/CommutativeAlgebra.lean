import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}
variable {𝔭 𝔭' : Ideal (Iwasawa O S.LevelClassGroup)}

theorem exists_least (h : IsLinkLocusPrime 𝔭) (hn : Normal (zp 𝔭)) : ∃ 𝔤, IsLinkLocusPrime 𝔤 ∧ S.IsLink (zp 𝔤) ∧
    (∀ g : S.LevelClassGroup, of ℤ_[p] g - 1 ∈ zp 𝔤 → IsOfFinOrder g) ∧ ∀ 𝔮 ≤ 𝔭, IsLinkLocusPrime 𝔮 → 𝔤 ≤ 𝔮 ∧ (𝔮.height ≤ 3 → 𝔮 = 𝔤) := ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness.least h hn

theorem connected {A} (hF : F.IsBase (n + 1) A) (hS : S.IsDeep) (h : IsLinkLocusPrime 𝔭) (h' : IsLinkLocusPrime 𝔭') (pl : IsPlain S (zp 𝔭')) :
    Relation.ReflTransGen (fun a c => Joined a c ∧ IsLinkLocusPrime c ∧ IsPlain S (zp c)) 𝔭 𝔭' := ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness.connected hF h h' pl

end ArtinAllFields.EisensteinLadder.LinkLocus

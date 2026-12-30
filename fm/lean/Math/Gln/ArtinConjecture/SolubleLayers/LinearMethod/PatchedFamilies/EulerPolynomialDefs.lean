import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.LocalComponents
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}
variable (G B v)

def HasAppr (χ : ArtinGalois.Fam.Arith G.D) (x : G.fam.TT →+* PadicAlgCl J.p) (π : ℕ → Z.Form) : Prop := ∃ Fs, G.fam.Appr χ x Fs ∧ ∀ᶠ n in NatHyperfilter, (π n).IsUnitaryFormOf (Fs n)

abbrev IsHida : Prop := G.D.LiesAbovePlaceSet₂ G.D.P (pl G.D.K v)

structure IsEuler (k : ℕ) (P : G.fam.TT[X]) : Prop where
  zero : P.coeff 0 = 1
  lead : ∃ m : ℕ, P.leadingCoeff ∣ J.p ^ m
  val : ∀ χ x π, HasAppr G χ x π → (IsHida G v → ∀ᶠ n in NatHyperfilter, ¬ (π n).Unr v) → (∀ᶠ n in NatHyperfilter, ((π n).H B.ι v).natDegree ≤ P.natDegree) ∧
    ∀ i, Tendsto (fun n => ((π n).H B.ι v).coeff i * (J.p ^ k) ^ i) NatHyperfilter (𝓝 (x (P.coeff i) : ℂ_[J.p]))

end ArtinSoluble.L.PatchedFamilies

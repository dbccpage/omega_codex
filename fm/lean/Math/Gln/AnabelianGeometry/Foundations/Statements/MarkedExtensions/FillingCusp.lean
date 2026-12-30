import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.MarkedExtensions
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.LiftGroupProfinite
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.AbelianQuotient

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def AuxiliaryStatementSixteen : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)) (μ : HE.Cl K) (a' : Fin (n + 1) → Option (HE.Cl K)), 3 ≤ n → PtNorm a →
  μ ∉ FiniteMarkedPoints a → a' = (Fin.snoc a (some μ) : Fin (n + 1) → Option (HE.Cl K)) → ∃ (ι : MarkedLineTower l a →ₐ[RatFunc (HE.Cl K)] MarkedLineTower l a') (ρ : MarkedLineGaloisGroup l a' →* MarkedLineGaloisGroup l a), Continuous ρ ∧ Function.Surjective ρ ∧
    (∀ (σ : MarkedLineGaloisGroup l a') (y : MarkedLineTower l a), ι (ρ σ y) = σ (ι y)) ∧ ρ.ker = CuspSubgroupOff l a' (Set.range Fin.castSucc) ∧
    (Fxa a → ∀ (θ : RingAut (MarkedLineTower l a')) (g : HE.GK K), LiesOverConstantAutomorphism l a' θ g → ∀ y : MarkedLineTower l a, θ (ι y) ∈ ι.range) ∧
    ∀ P : TowerPlaceOfMarkedLine l a, ∃ P' : TowerPlaceOfMarkedLine l a', (∀ y : MarkedLineTower l a, y ∈ P.1 ↔ ι y ∈ P'.1) ∧ (twStab P').map ρ = twStab P
def HIs : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (X : MarkedExtension K n) (u : ValuationSubring (HE.Cl K)) (a : Fin n → Option (HE.Cl K)) (al : MarkedLineGaloisGroup l a ≃ₜ* X.π.ker), 3 ≤ n →
  Continuous X.π → IsLineModelWithGoodReduction l X u a al → ∃ Ψ : TowerAutPairGroup l a ≃ₜ* X.E, ∀ (θ : TowerAutPairGroup l a) (e : X.E),
    Ψ θ = e ↔ X.π e = θ.1.1 ∧ Rel X.π.ker l a θ.1.2 al e
def FillLastCuspReduction : Prop := TowerGroupProperties → AuxiliaryStatementSixteen
def HIsOf : Prop := TowerGroupProperties → HIs
def HTrOf2 : Prop := TowerGroupProperties → AuxiliaryStatementSixteen → HIs → HTu → HTr


end

end PuncturedLineSections
end G
end PadicSections

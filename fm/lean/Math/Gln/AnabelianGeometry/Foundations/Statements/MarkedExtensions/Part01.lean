import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.FillingCusp
import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.LowDegreeCoordinates

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def HFw : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] (n m Q : ℕ) (X : MarkedExtension K n) (X' : MarkedExtension K m) (σ : Fin m → Fin n) (i₀ : Fin n) (q : X.E →* X'.E)
    (s : HE.GK K →* X'.E), Function.Injective σ → i₀ ∉ Set.range σ → GenusZeroNumberField.Keeps X.π X.c → Fil X X' σ i₀ q s → ∀ (C : MultiplicityOne₂.Cv l) (lab : Fin n → HPlace C.k C.L)
    (al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* X.π.ker) (ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)) (e : X.E),
  MultiplicityOne₂.FrobeniusMarkingWitness X.π X.c C (Set.range lab) lab Q al ph e → twHypS (Set.range (lab ∘ σ)) →
  ∃ (ι : twT C.k C.L C.A l (Set.range (lab ∘ σ)) →ₐ[C.L] twT C.k C.L C.A l (Set.range lab)) (al' : towerGaloisGroup₂ C.k C.L C.A l (Set.range (lab ∘ σ)) ≃ₜ* X'.π.ker)
    (ph' : twT C.k C.L C.A l (Set.range (lab ∘ σ)) ≃+* twT C.k C.L C.A l (Set.range (lab ∘ σ))) (W : towerPlace C.k C.L C.A l (Set.range (lab ∘ σ))) (W₁ : towerPlace C.k C.L C.A l (Set.range lab)),
    MultiplicityOne₂.FrobeniusMarkingWitness X'.π X'.c C (Set.range (lab ∘ σ)) (lab ∘ σ) Q al' ph' (s (X.π e)) ∧ CurveTraceFormula.lies W (lab i₀) ∧ CurveTraceFormula.keeps ph' 1 W ∧
    (∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph' (algebraMap _ _ a) = algebraMap _ _ b) ∧
    (∀ (τ : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab)) (τ' : towerGaloisGroup₂ C.k C.L C.A l (Set.range (lab ∘ σ))), (∀ y, ι (τ' y) = τ (ι y)) ↔ (al' τ' : X'.E) = q (al τ : X.E)) ∧
    (∀ y, y ∈ W.1 ↔ ι y ∈ W₁.1) ∧ (twStab W₁).map al.toMulEquiv.toMonoidHom = GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i₀
def MarkedExtensionThirdReduction : Prop := HGn → HFw → HFl
def MarkedExtensionFourthReduction : Prop := TowerGroupProperties → HIs → HFw → MarkedExtensionOfInnerFormTower
def MarkedExtensionOfDegreeTwoCoordinates : Prop := AuxiliaryStatementFifteen → HGn → HFw → MarkedExtensionOfTowerIso


end

end PuncturedLineSections
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.GroupStatements

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField

namespace MultiplicityOne₂
open B FrattiniFrame

def DenseWitnessesKeepCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → Function.Surjective π → ∀ (c : Fin n → π.ker) (I : Type) (C : I → Cv l),
    Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e} → GenusZeroNumberField.Keeps π c

def LevelOfKeptCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n m : ℕ), 1 ≤ m → ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → Function.Surjective π → ∀ (c : Fin n → π.ker) (I : Type) (C : I → Cv l), GenusZeroNumberField.Keeps π c →
    Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e} →
  ∀ (Qm : Type) [Group Qm] (nu : π.ker →* Qm), frattiniSeries₂ π.ker l m ≤ nu.ker →
  ∀ G₀ : Subgroup G, IsOpen (G₀ : Set G) → (∀ g ∈ G₀, ActsInnerModFrattini l m π g) →
  ∃ (V : FramedCuspidalLevel C n Qm G₀) (b : π.ker ≃ₜ* V.π.ker), (∀ x, V.nu (b x) = nu x) ∧
    ∀ i S lab Q al ph e, FrobeniusMarkingWitness π c (C i) S lab Q al ph e → ∀ h : π e ∈ G₀,
      ∃ e₀, V.π e₀ = ⟨π e, h⟩ ∧ FrobeniusMarkingWitness V.π V.c (C i) S lab Q (al.trans b) ph e₀

end MultiplicityOne₂

open MultiplicityOne₂

def LevelOfDenseWitnesses : Prop := MultiplicityOne₂.DenseWitnessesKeepCusps → MultiplicityOne₂.LevelOfKeptCusps → AuxiliaryStatementNineteen

def DescentOfTowers : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite → ∀ (o o' : MarkedFamilyMember F)
    (Th : LimIso F U (fun _ => o) (fun _ => o')) (th : F.L o.i ≃+* F.L o'.i) (ψ : F.A o.i ≃+* F.A o'.i),
    (∀ f, ψ (algebraMap _ _ f) = algebraMap _ _ (th f)) →
    (∀ a, ∃ y : Th.D.As, Th.D.J y = mk U (fun _ => a) ∧ Th.D'.J (Th.th y) = mk U fun _ => ψ a) →
    ∃ (T : twT F.k (F.L o.i) (F.A o.i) F.l (Set.range (F.S o.i)) ≃+* twT F.k (F.L o'.i) (F.A o'.i) F.l (Set.range (F.S o'.i)))
      (si : F.k ≃+* F.k), (∀ y, T (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧
      (∀ c, th (algebraMap _ _ c) = algebraMap _ _ (si c)) ∧ (∀ i x, th x ∈ (F.S o'.i i).1 ↔ x ∈ (F.S o.i i).1) ∧
      ∃ q : F.Q, ∀ σ σ', (∀ y, σ' (T y) = T (σ y)) → F.nu o'.i σ' = q * F.nu o.i σ * q⁻¹

def FrameSeparationOfDescent : Prop := GeneralFamilyTypeFiniteness.AuxiliaryStatementSeventeen → TowerMapDescent → DescentOfConstants → DescentOfDiagonal → DescentOfClosures → ∀ n, 1 ≤ n → FrameSeparationAt n

def DescentOfDiagonalOfParts : Prop := FiniteFunctionPairs → DescentOfConstants → DescentOfDiagonal

def ConclusionAtOfRigidity : Prop := FrattiniRigidity → ∀ n, 1 ≤ n → ConclusionAt₂ n

end G
end PadicSections

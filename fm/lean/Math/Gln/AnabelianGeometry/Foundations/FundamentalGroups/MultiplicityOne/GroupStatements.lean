import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def DeepMatchedSubgroups : Prop :=
  ∀ (l : ℕ) (G E E' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
    (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' →
    (∀ m, IsOpen (frattiniSeries₂ π.ker l m : Set π.ker) → ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ g, g ∈ H ↔ ActsInnerModFrattini l m π g) ∧
    ∀ ga : π.ker ≃ₜ* π'.ker, (∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∀ g, g ∈ H ↔ MatchesOuterAction π π' ga g) ∧
      ((⨅ m, frattiniSeries₂ π'.ker l m) = ⊥ → ∀ e : E, (∀ m, 3 ≤ m → ∃ e', π' e' = π e ∧ ∀ x : π.ker,
        (ga (MulAut.conjNormal e x))⁻¹ * MulAut.conjNormal e' (ga x) ∈ frattiniSeries₂ π'.ker l m) → MatchesOuterAction π π' ga (π e))

def AuxiliaryStatementNineteen : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n m : ℕ), 1 ≤ m → ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G), Continuous π → Function.Surjective π → ∀ (c : Fin n → π.ker) (I : Type) (C : I → Cv l),
    Dense {g | ∃ i S lab Q al ph e, π e = g ∧ FrobeniusMarkingWitness π c (C i) S lab Q al ph e} →
  ∀ (Qm : Type) [Group Qm] (nu : π.ker →* Qm), frattiniSeries₂ π.ker l m ≤ nu.ker →
  ∀ G₀ : Subgroup G, IsOpen (G₀ : Set G) → (∀ g ∈ G₀, ActsInnerModFrattini l m π g) →
  ∃ (V : FramedCuspidalLevel C n Qm G₀) (b : π.ker ≃ₜ* V.π.ker), (∀ x, V.nu (b x) = nu x) ∧
    ∀ i S lab Q al ph e, FrobeniusMarkingWitness π c (C i) S lab Q al ph e → ∀ h : π e ∈ G₀,
      ∃ e₀, V.π e₀ = ⟨π e, h⟩ ∧ FrobeniusMarkingWitness V.π V.c (C i) S lab Q (al.trans b) ph e₀

def MultiplicityOneGroupProperty : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (V V' : FramedCuspidalLevel C n Qm G) (H H' : Subgroup G) (U : Set G), IsOpen U → (∃ g ∈ U, g ∈ H ⊓ H') →
    U ⊆ closure {g | ∃ i S lab Q al al' ph e e', V.π e = g ∧ V'.π e' = g ∧ FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e ∧
      FrobeniusMarkingWitness V'.π V'.c (C i) S lab Q al' ph e' ∧ ∀ σ, V'.nu (al' σ) = V.nu (al σ)} →
    ∀ g ∈ H ⊓ H', Sim V V' H H' g g

def LiesOverAutomorphismsKeepingLabels {l n : ℕ} (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L)
    (Th : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) : Prop :=
  ∃ (th : C.L ≃+* C.L) (si : C.k ≃+* C.k), (∀ y, Th (algebraMap _ _ y) = algebraMap _ _ (th y)) ∧
    (∀ c, th (algebraMap _ _ c) = algebraMap _ _ (si c)) ∧ ∀ i x, th x ∈ (lab i).1 ↔ x ∈ (lab i).1

def SeparationProperty₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (G E E' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E']
    (π : E →* G) (π' : E' →* G), Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (I : Type) (C : I → Cv l) (g : I → G) (be : I → π.ker ≃ₜ* π'.ker),
    DenseRange g → (∀ u, PreservesCuspGroups π π' c c' (be u) ∧ MatchesOuterAction π π' (be u) (g u) ∧
      ∃ S lab Q al ph e, π e = g u ∧ FrobeniusMarkingWitness π c (C u) S lab Q al ph e) → ∀ ga : π.ker ≃ₜ* π'.ker,
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∃ U : Set G, IsOpen U ∧ (∃ h ∈ U, h ∈ H) ∧
      U ⊆ closure (g '' {u | ∀ x, (ga x)⁻¹ * be u x ∈ frattiniSeries₂ π'.ker l m})) →
  ∀ u S lab Q al ph e, π e = g u → FrobeniusMarkingWitness π c (C u) S lab Q al ph e →
    ∃ Th, LiesOverAutomorphismsKeepingLabels (C u) S lab Th ∧ ∃ q : π.ker, ∀ σ σ', twIsConj Th σ σ' →
      (ga (q * al σ * q⁻¹))⁻¹ * be u (al σ') ∈ frattiniSeries₂ π'.ker l m

def ExteriorPowerEigenvalues : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (n : ℕ), 1 ≤ n → ∀ (C : Cv l) S (lab : Fin n → HPlace C.k C.L), Set.range lab = S → twHypS S →
  ∀ Q ph, twFrob (l := l) (A := C.A) (S := S) Q ph → (∀ i, CurveTraceFormula.phFix ph (lab i)) → ∀ Th, LiesOverAutomorphismsKeepingLabels C S lab Th →
    (Rig C lab ∨ ∃ δ, ∀ σ σ', twIsConj ph σ σ' → (δ * σ * δ⁻¹)⁻¹ * σ' ∈ frattiniSeries₂ _ l 3) →
    ∃ δ : towerGaloisGroup₂ C.k C.L C.A l S, ∀ x, Th (ph (Th.symm x)) = δ (ph x)
end MultiplicityOne₂
open MultiplicityOne₂

def ConclusionOfRigidity : Prop := FrattiniRigidity → ExteriorPowerEigenvalues

end G
end PadicSections

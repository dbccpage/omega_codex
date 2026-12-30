import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B

structure Cv (l : ℕ) where
  k : Type
  L : Type
  A : Type
  [fk : Field k] [fL : Field L] [fA : Field A] [akL : Algebra k L] [aLA : Algebra L A]
  hyp : IsAlgClosed k ∧ (ringChar k).Prime ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ (l : k) ≠ 0 ∧ IsFunField k L ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A
attribute [instance] Cv.fk Cv.fL Cv.fA Cv.akL Cv.aLA

variable {l n : ℕ} {G E E' : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def FrobeniusMarkingWitness (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (al : towerGaloisGroup₂ C.k C.L C.A l S ≃ₜ* π.ker) (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (e : E) : Prop :=
  Function.Injective lab ∧ Set.range lab = S ∧ twHypS S ∧ twFrob Q ph ∧ (∀ i, CurveTraceFormula.phFix ph (lab i)) ∧
  (∀ i, ∃ W : towerPlace C.k C.L C.A l S, CurveTraceFormula.lies W (lab i) ∧ ∃ f : π.ker,
    (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure π.ker c i) ∧
  ∀ σ σ', twIsConj ph σ σ' → ((al σ' : π.ker) : E) = e * (al σ : E) * e⁻¹

def PreservesCuspGroups (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker) (be : π.ker ≃ₜ* π'.ker) : Prop :=
  ∀ i, ∃ f : π'.ker, (GenusZeroNumberField.KernelMarkedClosure π.ker c i).map be.toMulEquiv.toMonoidHom = MulAut.conj f • GenusZeroNumberField.KernelMarkedClosure π'.ker c' i

def MatchesOuterAction (π : E →* G) (π' : E' →* G) (be : π.ker ≃ₜ* π'.ker) (g : G) : Prop :=
  ∀ e, π e = g → ∃ e', π' e' = g ∧ Nf0SL2.IntertwinesConjugation₂ π π' be e e'

def ActsInnerModFrattini (l m : ℕ) (π : E →* G) (g : G) : Prop :=
  ∃ e, π e = g ∧ ∀ x : π.ker, x⁻¹ * MulAut.conjNormal e x ∈ FrattiniFrame.frattiniSeries₂ π.ker l m

def Rig (C : Cv l) (lab : Fin n → HPlace C.k C.L) : Prop :=
  ∀ a : C.L ≃ₐ[C.k] C.L, (∀ i x, a x ∈ (lab i).1 ↔ x ∈ (lab i).1) → a = 1

end MultiplicityOne₂
open MultiplicityOne₂

def MultiplicityOneOuterAction : Prop :=
  ∀ (l n : ℕ), l.Prime → 1 ≤ n → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (π : E →* G) (π' : E' →* G),
    Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (U : Set G), Dense {h | ∃ g ∈ U, ∃ j : ℕ, 1 ≤ j ∧ h = g ^ j} →
    (∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e) ∧ ∃ be, PreservesCuspGroups π π' c c' be ∧ MatchesOuterAction π π' be g) →
  ∃ ga : π.ker ≃ₜ* π'.ker, PreservesCuspGroups π π' c c' ga ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π' ga g) ∧
    ∀ g ∈ U, (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
      π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ Rig C lab) → MatchesOuterAction π π' ga g

def MultiplicityOneNumberField : Prop :=
  ∀ (l n : ℕ), l.Prime → 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] (π : E →* HE.GK K) (π' : E' →* HE.GK K),
    Continuous π → Function.Surjective π → Continuous π' → Function.Surjective π' →
  ∀ (c : Fin n → π.ker) (c' : Fin n → π'.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
    HR.InertiaInnerOutside π' S₀ → ∀ rg : Prop, (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → (GenusZeroNumberField.nrm u).Prime →
      ∃ g, HE.FrobAt g u ∧ (∃ (C : Cv l) (S : Set (B.HPlace C.k C.L)) (lab : Fin n → B.HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _)
        (e : E), π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ (rg → Rig C lab)) ∧ ∃ be, PreservesCuspGroups π π' c c' be ∧ MatchesOuterAction π π' be g) →
  ∃ ga : π.ker ≃ₜ* π'.ker, PreservesCuspGroups π π' c c' ga ∧ (∀ g, ActsInnerModFrattini l 3 π g → MatchesOuterAction π π' ga g) ∧
    (rg → ∃ Ps : E ≃ₜ* E', (∀ e, π' (Ps e) = π e) ∧ ∀ x : π.ker, (Ps x : E') = ga x)

end G
end PadicSections

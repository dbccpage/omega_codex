import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionSystems.DivisorSystems
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.IsotypicClasses

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def OmB_TNew {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F)
    (T : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q]) : Prop :=
  ∀ m : ℕ, ∃ a : Fin D.C.l → ℤ,
    (∀ j : ZMod D.C.l, ‖D.C.io (∑ i, (a i : D.C.E) * D.C.ζl ^ ((i : ℕ) * j.val)) -
        (if j ∈ D.C.ResidueIndexSet then 1 else 0)‖ ≤ ‖(D.q : ℂ_[D.q])‖ ^ m) ∧
    ∀ k j, ∃ c : ℤ_[D.q], (∑ i, (a i : ℤ_[D.q]) • T ^ (i : ℕ) - 1) k j = (D.q : ℤ_[D.q]) ^ m * c

def ReducedTorsionBasisWithMatrix : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∃ (yb : Fin D.C.h → ℕ → HDiv D.kq D.C.Fb) (T : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q]),
      IsCompatibleTorsionSystem (q := D.q) yb ∧ ReducedSystemsIndependent (q := D.q) yb ∧ ReducedSystemsStable (q := D.q) D.σq yb ∧
      DeckMovesTorsionSystems D.σq yb T ∧ OmB_TNew D T

def ClassesInIsotypicPart : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∀ (B : FormsClassesData D.C.io D.C.G D.C.h) (Dv : Fin D.C.h → ℕ → HDiv D.C.E D.C.FZ)
      (T : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q]),
      IsCompatibleTorsionSystem (q := D.q) Dv → DeckMovesTorsionSystems D.C.ta Dv T → OmB_TNew D T →
      ClassesLieInEigenpart D ({ B with tl := TorsionSystemLevelDivisor Dv } : FormsClassesData D.C.io D.C.G D.C.h)

theorem existsTorsionClassesInEigenpart_of_stages (h1 : ReducedTorsionBasisWithMatrix) (h2 : TorsionSystemLift) (h3 : LiftsReductionsIndependent) (h4 : LiftedClassesEquivariant)
    (h5 : TorsionSystemsGiveClasses) (h6 : DeckMovesClassesOfSystems) (h7 : ClassReductionOfSystems) (h8 : ClassesInIsotypicPart) :
    ExistsTorsionClassesInEigenpart := by
  intro K F _ _ _ _ D hD B
  obtain ⟨yb, T, hb, hi, hs, hT, hN⟩ := h1 K F D hD
  obtain ⟨hR, Dv, hDv, hTa, hr⟩ := h2 K F D hD yb T hb hT
  refine ⟨TorsionSystemLevelDivisor Dv, h5 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h B Dv hDv,
    h7 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h B Dv hDv (h3 K F D hD hR yb Dv hDv hi hr),
    h8 K F D hD B Dv T hDv hTa hN,
    ⟨T, h6 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h Dv D.C.ta T
      hD.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hDv hTa⟩,
    fun γ hγ => h4 K F D hD hR yb Dv B hb hs hDv hr γ hγ⟩

end K
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionSystems.Classes
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HolomorphicForms.Statement

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def ReducedSystemsIndependent {q : ℕ} {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] {h : ℕ}
    (yb : Fin h → ℕ → HDiv k Fb) : Prop :=
  ∀ (m : ℕ) (n : Fin h → ℤ), ∑ j, n j • yb j m ∈ Prin k Fb → ∀ j, ((q : ℤ) ^ m) ∣ n j

def ReducedSystemsStable {q : ℕ} [Fact q.Prime] {k Fb : Type} [Field k] [Field Fb] [Algebra k Fb] {h : ℕ}
    (sq : ConstantPreservingAut₃ k Fb) (yb : Fin h → ℕ → HDiv k Fb) : Prop :=
  ∀ β : ConstantPreservingAut₃ k Fb, (∀ x : Fb, β.σ (sq.σ x) = sq.σ (β.σ x)) →
    ∃ A : Matrix (Fin h) (Fin h) ℤ_[q], IsUnit A ∧ DeckMovesTorsionSystems β yb A

def ReducedTorsionSystemBasis : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∃ yb : Fin D.C.h → ℕ → HDiv D.kq D.C.Fb,
      IsCompatibleTorsionSystem (q := D.q) yb ∧ ReducedSystemsIndependent (q := D.q) yb ∧ ReducedSystemsStable (q := D.q) D.σq yb

def TorsionSystemLift : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∀ (yb : Fin D.C.h → ℕ → HDiv D.kq D.C.Fb) (T : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q]),
      IsCompatibleTorsionSystem (q := D.q) yb → DeckMovesTorsionSystems D.σq yb T →
      ∃ (hR : D.C.G.DegreeOnePlaceReductionUnique) (Dv : Fin D.C.h → ℕ → HDiv D.C.E D.C.FZ),
        IsCompatibleTorsionSystem (q := D.q) Dv ∧ DeckMovesTorsionSystems D.C.ta Dv T ∧
        ∀ j m, D.C.G.redDiv2 hR (Dv j m) - yb j m ∈ Prin D.kq D.C.Fb

def LiftsReductionsIndependent : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∀ (hR : D.C.G.DegreeOnePlaceReductionUnique) (yb : Fin D.C.h → ℕ → HDiv D.kq D.C.Fb)
      (Dv : Fin D.C.h → ℕ → HDiv D.C.E D.C.FZ),
      IsCompatibleTorsionSystem (q := D.q) Dv → ReducedSystemsIndependent (q := D.q) yb →
      (∀ j m, D.C.G.redDiv2 hR (Dv j m) - yb j m ∈ Prin D.kq D.C.Fb) → HasIndependentReductions D.C.G Dv

def LiftedClassesEquivariant : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D →
    ∀ (hR : D.C.G.DegreeOnePlaceReductionUnique) (yb : Fin D.C.h → ℕ → HDiv D.kq D.C.Fb)
      (Dv : Fin D.C.h → ℕ → HDiv D.C.E D.C.FZ) (B : FormsClassesData D.C.io D.C.G D.C.h),
      IsCompatibleTorsionSystem (q := D.q) yb → ReducedSystemsStable (q := D.q) D.σq yb → IsCompatibleTorsionSystem (q := D.q) Dv →
      (∀ j m, D.C.G.redDiv2 hR (Dv j m) - yb j m ∈ Prin D.kq D.C.Fb) →
      ∀ γ : D.C.Γ, D.C.IsIsom γ → ∃ A : Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q], IsUnit A ∧
        ActsOnClassesModPrincipalReduction ({ B with tl := TorsionSystemLevelDivisor Dv } : FormsClassesData D.C.io D.C.G D.C.h) (D.C.act γ) A

theorem existsCompatibleTorsionClasses_of_stages (h1 : ReducedTorsionSystemBasis) (h2 : TorsionSystemLift) (h3 : LiftsReductionsIndependent) (h4 : LiftedClassesEquivariant)
    (h5 : TorsionSystemsGiveClasses) (h6 : DeckMovesClassesOfSystems) (h7 : ClassReductionOfSystems) : ExistsCompatibleTorsionClasses := by
  intro K F _ _ _ _ D hD B
  obtain ⟨yb, hb, hi, hs⟩ := h1 K F D hD
  obtain ⟨T, -, hT⟩ := hs D.σq (fun _ => rfl)
  obtain ⟨hR, Dv, hDv, hTa, hr⟩ := h2 K F D hD yb T hb hT
  refine ⟨TorsionSystemLevelDivisor Dv, h5 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h B Dv hDv,
    h7 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h B Dv hDv (h3 K F D hD hR yb Dv hDv hi hr),
    ⟨T, h6 D.q D.C.E D.C.io D.C.FZ D.C.Fb D.C.G D.C.h Dv D.C.ta T
      hD.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hDv hTa⟩,
    fun γ hγ => h4 K F D hD hR yb Dv B hb hs hDv hr γ hγ⟩

end K
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

universe u

namespace PadicSections
namespace K

open B V

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def RDimCut_Good (G : GoodRed E O F Fb) {ι : Type} (b : ι → F) : Prop :=
  (∀ i, b i ∈ G.A) ∧ LinearIndependent (IsLocalRing.ResidueField O) (fun i => G.red (b i))

def RDimCut_Upper (G : GoodRed E O F Fb) : Prop :=
  ∀ L : Submodule E F, FiniteDimensional E L →
    FiniteDimensional (IsLocalRing.ResidueField O) (ReductionSpan G L) ∧
    Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L) ≤ Module.finrank E L

def RDimCut_Lower (G : GoodRed E O F Fb) : Prop :=
  ∀ (ι : Type) (b : ι → F), RDimCut_Good G b → ∀ L : Submodule E F,
    L ≤ Submodule.span E (Set.range b) → FiniteDimensional E L →
    Module.finrank E L ≤ Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L)

def RDimCut_Family (G : GoodRed E O F Fb) : Prop :=
  G.NoDefect → ∃ (ι : Type) (b : ι → F), RDimCut_Good G b ∧ ∀ L : Submodule E F,
    FiniteDimensional E L → ∃ g : F, g ≠ 0 ∧ ∀ f ∈ L, g * f ∈ Submodule.span E (Set.range b)

def RDimCut_Scale (G : GoodRed E O F Fb) : Prop :=
  ∀ g : F, g ≠ 0 → ∀ L : Submodule E F, FiniteDimensional E L →
    Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G (L.map (LinearMap.mulLeft E g))) =
      Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L)

theorem RDimCut_main (G : GoodRed E O F Fb) (hU : RDimCut_Upper G) (hL : RDimCut_Lower G)
    (hF : RDimCut_Family G) (hS : RDimCut_Scale G) (hN : G.NoDefect) (L : Submodule E F)
    (hfd : FiniteDimensional E L) :
    Module.finrank (IsLocalRing.ResidueField O) (ReductionSpan G L) = Module.finrank E L := by
  obtain ⟨ι, b, hb, hden⟩ := hF hN
  obtain ⟨g, hg0, hg⟩ := hden L hfd
  have hinj : Function.Injective (LinearMap.mulLeft E g) := by
    intro x y hxy
    simpa [LinearMap.mulLeft_apply, hg0] using hxy
  have hle : L.map (LinearMap.mulLeft E g) ≤ Submodule.span E (Set.range b) := by
    rintro _ ⟨f, hf, rfl⟩
    exact hg f hf
  have hfd' : FiniteDimensional E (L.map (LinearMap.mulLeft E g)) := inferInstance
  have hrk : Module.finrank E (L.map (LinearMap.mulLeft E g)) = Module.finrank E L :=
    (Submodule.equivMapOfInjective _ hinj L).finrank_eq.symm
  refine le_antisymm (hU L hfd).2 ?_
  have h1 := hL ι b hb _ hle hfd'
  rw [hS g hg0 L hfd, hrk] at h1
  exact h1

end K
end PadicSections

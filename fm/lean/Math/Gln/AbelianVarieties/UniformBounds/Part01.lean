import Gln.AbelianVarieties.UniformBounds.RelativeStatements
import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective Matrix
open AbelianUniformBounds (pw IsScaleUpToGenus Core)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def CX0 : Prop := ∀ g M R n, U.IsAdmissibleLevel₃ g M → IsScaleUpToGenus g R → M ≤ R → ∀ x ∈ siegel g, DegLe ⊥ M n x →
  ∃ N ≤ pw 30 R n, Den (mt x : Set (Mat g ℚ)) N
def CXF : Prop := ∀ g M R D d K, U.IsAdmissibleLevel₃ g M → IsScaleUpToGenus g R → M ≤ R → IsFiniteOverPurelyTranscendental D K → ∀ x ∈ siegel g, DegLe K.toSubfield M d x →
  ∃ N ≤ pw 30 R (D * d), Den (mt x : Set (Mat g ℚ)) N
def BDG : Prop := ∀ g h M d (K : Subfield ℂ), ∀ τ ∈ siegel g, ∀ s ∈ siegel h, DegLe K M d τ → DegLe K M d s →
  blk τ s ∈ siegel (g + h) ∧ DegLe K M (d * d) (blk τ s)
def CPX : Prop := ∀ g h R N, IsScaleUpToGenus (g + h) R → ∀ τ ∈ siegel g, ∀ s ∈ siegel h, Den (mt (blk τ s) : Set (Mat (g + h) ℚ)) N →
  ∃ (γ : Sp g) (γ' : Sp h), Reduced (1 / SiegelZilberPink.N.red (g + h)) (act γ.1 τ) ∧ Reduced (1 / SiegelZilberPink.N.red (g + h)) (act γ'.1 s) ∧
    Core (blk (act γ.1 τ) (act γ'.1 s)) (pw 13 R N)
def SMP : Prop := ∀ g h X Y, ∀ τ ∈ siegel g, ∀ s ∈ siegel h, Core (blk τ s) X → X ≤ Y → ∃ 𝔥 : Pair g h,
  IsLeast {𝔥 | IsLie 𝔥 ∧ τ ∈ fibre 𝔥 s} 𝔥 ∧ 𝔥 ≤ Submodule.span ℚ {A | A ∈ 𝔥 ∧ ∃ Z Z',
    A = (toQ Z, toQ Z') ∧ (∀ i j, (Z i j).natAbs ≤ Y) ∧ ∀ i j, (Z' i j).natAbs ≤ Y}
def ISF : Prop := ∀ g R X n (τ s : Pt g), IsScaleUpToGenus (g + g) R → Reduced (1 / SiegelZilberPink.N.red (g + g)) τ → Reduced (1 / SiegelZilberPink.N.red (g + g)) s →
  Core (blk τ s) X → Isog n s τ → Isog (pw 30 R X) s τ
def ISG : Prop := ∀ g n (γ γ' : Sp g), ∀ τ ∈ siegel g, ∀ s ∈ siegel g, Isog n (act γ'.1 s) (act γ.1 τ) ↔ Isog n s τ
def UniformBoundsDef1 : Prop := ∀ g M, 0 < M → lev g ∣ M → ∃ R, IsScaleUpToGenus g R ∧ M ≤ R ∧ ∀ D d, 0 < D → 0 < d → pw 32 R (D * (d * d)) ≤ size M (D * d)

end AndrePinkZannierTheory

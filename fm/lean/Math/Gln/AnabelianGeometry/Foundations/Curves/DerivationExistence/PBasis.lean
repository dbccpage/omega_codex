import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.NonPowerElement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PBasisUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.SeparatingElement

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace PthPowerSubfieldRank

open PthPowerSubfieldDegree AdjoinOverPthPowers SeparatingElementExists₂

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p]

theorem rank (hF : B.IsFunField Ω F) :
    FiniteDimensional (E F p) F ∧ Module.finrank (E F p) F = p := by
  obtain ⟨x, hx⟩ := exists_sep hF
  have htop := adjoin_x_top (Ω := Ω) (p := p) x
  have hxE : x ∉ E F p := by
    intro hxe
    obtain ⟨y, hy⟩ := not_top (p := p) hF
    apply hy
    have hb : IntermediateField.adjoin (E F p) {x} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨x, hxe⟩, rfl⟩)
    have hy' : y ∈ (⊤ : IntermediateField (E F p) F) := trivial
    rw [← htop, hb, IntermediateField.mem_bot] at hy'
    obtain ⟨e, rfl⟩ := hy'
    exact e.2
  have hfd : FiniteDimensional (E F p) (IntermediateField.adjoin (E F p) {x}) :=
    IntermediateField.adjoin.finiteDimensional (integral x)
  have hfin := finrank_adjoin hxE
  rw [htop] at hfd hfin
  refine ⟨Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv, ?_⟩
  rw [← IntermediateField.finrank_top']
  exact hfin

end PthPowerSubfieldRank

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem pBasisOfNotPthPower_holds : PBasisOfNotPthPower := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM τ hτ f
  haveI := UniformizerNotPthPower.charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hU.2.2.1
  obtain ⟨h1, h2⟩ := PthPowerSubfieldRank.rank (Ω := Ω) (F := C.F) (p := p) hM.1
  haveI := h1
  exact PBasisUniqueness.pb h2 hτ f

end PadicSections.G

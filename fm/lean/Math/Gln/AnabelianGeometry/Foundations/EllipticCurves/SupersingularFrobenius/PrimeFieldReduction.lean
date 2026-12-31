import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem exists_isSupersingularParameter (l : ℕ) (hl : l.Prime)
    (h : ∀ (κ₀ : Type) [Field κ₀] [IsAlgClosed κ₀], CharP κ₀ l → PadicSections.V.IsAlgebraicOverFiniteField κ₀ → ∃ (a : κ₀) (ε : ℤˣ), IsSupersingularParameter l ε a)
    (κ : Type) [Field κ] [IsAlgClosed κ] (hc : CharP κ l) : ∃ (a : κ) (ε : ℤˣ), IsSupersingularParameter l ε a := by
  haveI : Fact l.Prime := ⟨hl⟩
  letI : Algebra (ZMod l) κ := ZMod.algebra κ l
  set κ₀ := algebraicClosure (ZMod l) κ
  haveI : IsAlgClosed κ₀ := IsAlgClosure.isAlgClosed (ZMod l)
  have hc₀ : CharP κ₀ l := charP_of_injective_algebraMap (algebraMap (ZMod l) κ₀).injective l
  have hF : PadicSections.V.IsAlgebraicOverFiniteField κ₀ := by
    intro x
    have hx : IsAlgebraic (ZMod l) x := by
      rw [IntermediateField.isAlgebraic_iff]
      exact (mem_algebraicClosure_iff).1 x.2
    exact isIntegral_trans (R := ℤ) (A := ZMod l) x hx.isIntegral
  obtain ⟨a₀, ε, hS⟩ := h κ₀ hc₀ hF
  refine ⟨(a₀ : κ), ε, ?_, ?_, ?_⟩
  · obtain ⟨h2, h0, h1⟩ := hS.1
    have hinj := (algebraMap κ₀ κ).injective
    refine ⟨fun e => h2 (hinj (by rw [map_ofNat, map_zero]; exact e)), fun e => h0 (hinj (by simpa using e)),
      fun e => h1 (hinj (by simpa using e))⟩
  · have := congrArg (fun z : κ₀ => (z : κ)) hS.2.1
    simpa using this
  · intro L _ _ P x y hP
    letI : Algebra κ₀ L := ((algebraMap κ L).comp (algebraMap κ₀ κ)).toAlgebra
    exact hS.2.2 L P x y hP

end PadicSections.G.LocalCurveModels

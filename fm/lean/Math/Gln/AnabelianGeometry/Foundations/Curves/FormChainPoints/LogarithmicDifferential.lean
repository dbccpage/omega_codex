import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRational
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.TwistedDerivativeBound
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Defs
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SeventhCondition

noncomputable section

open Classical

namespace PadicSections.G.LogarithmicDifferential

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_dlog_sub_regular_of_p_division (hDS : LinearDescentOfScalar) (hPv : PlaceDivisorSecondStatement) (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E₁ : IntermediateField K Ω) (X Y' : C.Dv)
    (hX : X ∈ RationallySpannedDivisors C E₁) (hX0 : X ∈ B.DegreeZeroDivisors Ω C.F) (ga : C.F) (hga : ga ≠ 0)
    (hdiv : B.IsDivOf Ω C.F ga (p • Y' - X)) : ∃ w₀ ∈ C.FunctionSubfieldOver E₁, Δ.dl ga - w₀ ∈ Δ.FormsWithBoundedPoles 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hde := hDe2 p K k Ω hp hU C hC Δ
  obtain ⟨G₀, hG₀, hG₀pt, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E₁
  have hinf : C.pnt C.inf ∈ G₀ := hG₀pt _ (pointOver_mono hPv p K k Ω hp hU C hC bot_le C.inf
    hC.2.2.2.2.2.2.2.1)
  have hnInf : ∀ n : ℤ, C.nInf n ∈ G₀ := fun n => by
    simpa [Cv.nInf, Cv.pnt] using G₀.zsmul_mem hinf n
  have hXG : X ∈ G₀ := (hG₀ X).2 hX
  have hK₀ : Δ.K₀ ∈ G₀ := (hG₀ _).2 (hde.2.2.2 E₁).1
  set M : ℤ := 2 * (C.g : ℤ) with hM
  set D₁ : C.Dv := C.nInf (p * M) + X with hD₁
  have hD₁G : D₁ ∈ G₀ := G₀.add_mem (hnInf _) hXG
  have hovr : ∀ D ∈ G₀, C.IsSpannedOverSubfield E₁ (B.LSp D) := by
    intro D hD
    have := (hG₀ D).1 hD 0
    simpa [Cv.nInf] using this
  have hdeg : 2 * (C.g : ℤ) ≤ D₁.deg := by
    have h1 : D₁.deg = (C.nInf (p * M)).deg + X.deg := (B.degHom Ω C.F).map_add _ _
    have h2 : X.deg = 0 := hX0
    rw [h1, h2, add_zero, deg_multiple_infinity C hC.1, hM]
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hg : (0 : ℤ) ≤ C.g := by positivity
    nlinarith
  obtain ⟨n, s, hs, hb⟩ := exists_basePointFree_family_over C hC E₁ D₁ (hovr D₁ hD₁G) hdeg
  have hU' : C.IsSpannedOverSubfield E₁ (B.LSp (D₁ + Δ.K₀)) := hovr _ (G₀.add_mem hD₁G hK₀)
  have hu : ∀ ν, Δ.dr (s ν) - Δ.dl ga * s ν ∈ B.LSp (D₁ + Δ.K₀) := fun ν =>
    BasePointFreeDivisor.umem laurentExpansion_Cf_holds hDe2 p K k Ω hp hU C hC Δ M X Y' ga hga hdiv (s ν) (hs ν).2
  obtain ⟨ν₀, hν₀⟩ := hb C.inf
  have hs0 : s ν₀ ≠ 0 := by rintro h0; rw [h0] at hν₀; exact hν₀ (zero_mem _)
  obtain ⟨v, hv, hvU⟩ := hDS p K k Ω hp hU C hC E₁ (B.LSp (D₁ + Δ.K₀)) n (fun ν => Δ.dr (s ν)) s ν₀
    (Δ.dl ga) hU' (fun ν => (hde.2.2.2 E₁).2 _ (hs ν).1) (fun ν => (hs ν).1) hs0 hu
  refine ⟨v, hv, ?_⟩
  have hx : Δ.dl ga - v ∈ B.LSp Δ.K₀ := by
    refine BasePointFreeDivisor.mem_riemannRochSpace_of_base_point_free C hC.1 Δ.K₀ D₁ s (fun ν => (hs ν).2) hb _ fun ν => ?_
    have e : (Δ.dl ga - v) * s ν = (Δ.dr (s ν) - v * s ν) - (Δ.dr (s ν) - Δ.dl ga * s ν) := by
      ring
    rw [e]
    exact Submodule.sub_mem _ (hvU ν) (hu ν)
  simpa [CoordinateDerivation₂.FormsWithBoundedPoles] using hx

end PadicSections.G.LogarithmicDifferential

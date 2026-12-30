import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.ConstructionWithPairing

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

def UnitConditionVectorExists : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B →
    ∃ e1 : Fin D.C.h → ℤ_[D.q], FormNonvanishingAtReducedPoint D.C B.et B.Pe e1

def UnitConditionDiscsExist : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h), ChartHypothesesNewForms D B →
    ∀ e1 : Fin D.C.h → ℤ_[D.q], FormNonvanishingAtReducedPoint D.C B.et B.Pe e1 →
  ∃ (d : ℕ) (e0 : Fin D.C.h → ℤ_[D.q]) (ρ : ℝ) (chartPlaces₂ : Fin d → HPlace D.C.E D.C.FZ)
    (tpar : Fin d → D.C.FZ) (cexp : Fin d → Fin D.C.h → ℕ → D.C.E)
    (bred : Fin d → HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb)
    (S : Finset D.C.E),
    (∀ j, ∃ y : ℤ_[D.q], e0 j - e1 j = (D.q : ℤ_[D.q]) * y) ∧
    (d : ℤ) = 2 * D.C.G.genus - 2 ∧ 0 < ρ ∧ ρ ≤ ‖(D.q : ℂ_[D.q])‖ ∧
    (∀ i i', i ≠ i' → bred i = bred i' →
      ∃ c' : D.C.E, tpar i' = tpar i - algebraMap D.C.E D.C.FZ c' ∧ ρ < ‖D.C.io c'‖) ∧
    (∀ i, (chartPlaces₂ i).deg = 1 ∧ D.C.G.RedAt (chartPlaces₂ i) (bred i) ∧ tpar i ∈ D.C.G.discRing2 (bred i) ∧
      IsUnif (bred i) (D.C.G.red (tpar i)) ∧ IsUnif (chartPlaces₂ i) (tpar i) ∧
      ∀ j, IsFormSer (chartPlaces₂ i) (tpar i) (B.et j) (cexp i j)) ∧
    (∀ i j n, ‖D.C.io (cexp i j n)‖ ≤ 1) ∧
    (∀ i, ∃ t0 : ℂ_[D.q], ‖t0‖ ≤ ρ ∧
      (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n)) t0 = 0 ∧
      (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ
        L6_ev (VectorSeriesDerivative (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n))) t0 ≠ 0 ∧
      ∀ t : ℂ_[D.q], ‖t‖ ≤ ρ →
        (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n)) t = 0 →
        t = t0) ∧
    ∀ γ : D.C.Γ, D.C.IsIsom γ → (∀ c ∈ S, D.C.sE γ c = c) →
      ∀ i, HPlace.push (D.C.act γ) (chartPlaces₂ i) = chartPlaces₂ i ∧ (D.C.act γ).σ (tpar i) = tpar i

theorem formNonvanishingAtReducedPoint_of_modEq {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) (et : Fin C.h → KaehlerDifferential C.E C.FZ)
    (Pe : Matrix (Fin C.h) (Fin C.h) ℂ_[q]) (e0 e1 : Fin C.h → ℤ_[q])
    (h01 : ∀ j, ∃ y : ℤ_[q], e0 j - e1 j = (q : ℤ_[q]) * y)
    (h1 : FormNonvanishingAtReducedPoint C et Pe e1) : FormNonvanishingAtReducedPoint C et Pe e0 := by
  obtain ⟨⟨j, hj⟩, W, s, cz, hW, hs, hsW, hsz, hcz, hu⟩ := h1
  refine ⟨⟨j, fun y hy => ?_⟩, W, s, cz, hW, hs, hsW, hsz, hcz, fun e he => hu e fun k => ?_⟩
  · obtain ⟨y', hy'⟩ := h01 j
    exact hj (y - y') (by rw [mul_sub, ← hy, ← hy']; ring)
  · obtain ⟨y, hy⟩ := he k
    obtain ⟨y', hy'⟩ := h01 k
    exact ⟨y + y', by rw [mul_add, ← hy, ← hy']; ring⟩

theorem centreAndDiscChartsExist_of_unitCondition (hSt : UnitConditionVectorExists) (hDi : UnitConditionDiscsExist) :
    CentreAndDiscChartsExist := by
  intro K F _ _ _ _ D B hH
  obtain ⟨e1, h1⟩ := hSt K F D B hH
  obtain ⟨d, e0, ρ, chartPlaces₂, tpar, cexp, bred, S, h01, hd, hρ, hρq, hsep, hi, hint, hz, hfix⟩ :=
    hDi K F D B hH e1 h1
  exact ⟨d, e0, ρ, chartPlaces₂, tpar, cexp, bred, S, hd, hρ, hρq, hsep, hi, hint, hz,
    formNonvanishingAtReducedPoint_of_modEq D.C B.et B.Pe e0 e1 h01 h1, hfix⟩

end Y
end PadicSections

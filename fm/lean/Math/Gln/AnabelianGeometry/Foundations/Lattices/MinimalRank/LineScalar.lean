import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.Statement
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.UnitBallNorms
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases

noncomputable section

namespace PadicSections
namespace G
namespace LineScalar

open TruncatedWittModel KummerReductionSourceData WordOperatorStatements

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

section sc

variable (Mv : Model W0 (p : W0) (SiV X)) (ev0 : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ)
  (bv : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (ev0 κ)))

def sc (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (κ : ℕ) : PowerQuotientRing W0 (p : W0) κ :=
  (bv κ).repr ⟨ev0 κ (h κ (bv κ 0)), LinearMap.mem_range_self _ _⟩ 0

theorem line_eq (κ : ℕ) (y : LinearMap.range (ev0 κ)) : y = (bv κ).repr y 0 • bv κ 0 := by
  conv_lhs => rw [← (bv κ).sum_repr y]
  simp

theorem ev_h_b (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (κ : ℕ) :
    ev0 κ (h κ (bv κ 0)) = sc Mv ev0 bv h κ • (bv κ 0 : Mv.L κ) := by
  have := congrArg Subtype.val
    (line_eq Mv ev0 bv κ ⟨ev0 κ (h κ (bv κ 0)), LinearMap.mem_range_self _ _⟩)
  simpa [sc] using this

theorem idem_b (hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ) (κ : ℕ) (y : LinearMap.range (ev0 κ)) :
    ev0 κ (y : Mv.L κ) = y := by
  obtain ⟨z, hz⟩ := y.2
  rw [← hz, ← Module.End.mul_apply, hid κ]

theorem sc_spec (_hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ)
    (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (κ : ℕ) (x : Mv.L κ) :
    ev0 κ (h κ (ev0 κ x)) = sc Mv ev0 bv h κ • ev0 κ x := by
  have hy := congrArg Subtype.val (line_eq Mv ev0 bv κ ⟨ev0 κ x, LinearMap.mem_range_self _ _⟩)
  simp only [Submodule.coe_smul] at hy
  rw [hy, map_smul, map_smul, ev_h_b, smul_comm]

theorem smul_b_inj (κ : ℕ) (a c : PowerQuotientRing W0 (p : W0) κ)
    (h : a • ((bv κ 0 : Mv.L κ) : Mv.A κ) = c • ((bv κ 0 : Mv.L κ) : Mv.A κ)) : a = c := by
  have h2 : a • bv κ 0 = c • bv κ 0 := by
    apply Subtype.ext; apply Subtype.ext; simpa using h
  have := congrArg (fun y => (bv κ).repr y 0) h2
  simpa using this

theorem sc_red (hA : Mv.IsNonemptyWordModel) (hid : ∀ κ, ev0 κ * ev0 κ = ev0 κ)
    (hb : ∀ κ i, Mv.ps κ ((bv (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((bv κ i : Mv.L κ) : Mv.A κ))
    (he : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ ev0)
    (h : ∀ κ, Mv.L κ →ₗ[PowerQuotientRing W0 (p : W0) κ] Mv.L κ) (hh : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ h) (κ : ℕ) :
    red W0 (p : W0) κ (sc Mv ev0 bv h (κ + 1)) = sc Mv ev0 bv h κ := by
  obtain ⟨we, -, -, hwe⟩ := he (κ + 1)
  obtain ⟨wh, -, -, hwh⟩ := hh (κ + 1)
  have e1 : ((ev0 (κ + 1) (h (κ + 1) (bv (κ + 1) 0)) : Mv.L (κ + 1)) : Mv.A (κ + 1)) =
      Mv.ModelWordOperator (κ + 1) we (Mv.ModelWordOperator (κ + 1) wh ((bv (κ + 1) 0 : Mv.L (κ + 1)) : Mv.A (κ + 1))) := by
    rw [hwe (κ + 1) le_rfl, hwh (κ + 1) le_rfl]
  have e0 : ((ev0 κ (h κ (bv κ 0)) : Mv.L κ) : Mv.A κ) =
      Mv.ModelWordOperator κ we (Mv.ModelWordOperator κ wh ((bv κ 0 : Mv.L κ) : Mv.A κ)) := by
    rw [hwe κ (by omega), hwh κ (by omega)]
  have e2 := congrArg (Mv.ps κ) e1
  rw [WordOperatorAppend.ps_tw Mv hA, WordOperatorAppend.ps_tw Mv hA, hb, ← e0, ev_h_b] at e2
  apply smul_b_inj Mv ev0 bv κ
  rw [← hb κ 0, ← hA.2.2.2.1]
  calc Mv.ps κ (sc Mv ev0 bv h (κ + 1) • ((bv (κ + 1) 0 : Mv.L (κ + 1)) : Mv.A (κ + 1)))
      = Mv.ps κ ((sc Mv ev0 bv h (κ + 1) • (bv (κ + 1) 0 : Mv.L (κ + 1)) : Mv.L (κ + 1)) : Mv.A (κ + 1)) := rfl
    _ = ((ev0 κ (h κ (bv κ 0)) : Mv.L κ) : Mv.A κ) := e2
    _ = _ := by rw [ev_h_b, hb]; rfl

end sc

end LineScalar
end G
end PadicSections

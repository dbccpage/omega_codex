import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RankOneCoefficient

noncomputable section

namespace PadicSections
namespace G
namespace RankOneBlock

open TruncatedWittModel WordOperatorAppend PsiRankOne

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem rank_one (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (ka : ℕ)
    (eF : ∀ κ, X.L κ →ₗ[PowerQuotientRing W p κ] X.L κ) (heF : ∀ κ, eF κ * eF κ = eF κ)
    (bF : ∀ κ, Module.Basis (Fin 1) (PowerQuotientRing W p κ) (LinearMap.range (eF κ))) (uF : List Sg)
    (hFw : ∀ κ ≤ ka, ∀ x : X.L κ, (eF κ x : X.A κ) = X.ModelWordOperator κ uF x) :
    ∀ κ, κ ≤ ka → ∃ v ∈ X.L κ, ∃ φ : X.A κ →ₗ[PowerQuotientRing W p κ] PowerQuotientRing W p κ,
      φ v = 1 ∧ ∀ x ∈ X.L κ, X.ModelWordOperator κ uF x = φ x • v := by
  intro κ hκ
  obtain ⟨-, -, C, hC⟩ := hA.1 κ
  refine ⟨((bF κ 0 : X.L κ) : X.A κ), (bF κ 0 : X.L κ).2,
    (psi (eF κ) (bF κ)).comp (Submodule.projectionOnto _ _ hC), ?_, ?_⟩
  · have hp0 : Submodule.projectionOnto _ _ hC ((bF κ 0 : X.L κ) : X.A κ) = (bF κ 0 : X.L κ) :=
      Submodule.projectionOnto_apply_left hC _
    rw [LinearMap.comp_apply, hp0]
    have hfix : (eF κ).rangeRestrict (bF κ 0 : X.L κ) = bF κ 0 := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (bF κ 0).2
      show eF κ (bF κ 0 : X.L κ) = _
      rw [← hy, ← Module.End.mul_apply, heF κ]
    simp [psi, hfix]
  · intro x hx
    have hp : Submodule.projectionOnto _ _ hC x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨x, hx⟩
    have h2 : ((psi (eF κ) (bF κ)).comp (Submodule.projectionOnto _ _ hC)) x =
        psi (eF κ) (bF κ) ⟨x, hx⟩ := by rw [LinearMap.comp_apply, hp]
    rw [h2, ← Submodule.coe_smul, ← rk1 (eF κ) (bF κ) ⟨x, hx⟩]
    exact (hFw κ hκ ⟨x, hx⟩).symm

theorem blk_eq (X : Model W p Sg) (hA : X.IsNonemptyWordModel) (n : ℕ)
    (eF eE gg : X.L (n + 1) →ₗ[PowerQuotientRing W p (n + 1)] X.L (n + 1))
    (bF : Module.Basis (Fin 1) (PowerQuotientRing W p (n + 1)) (LinearMap.range eF)) (uF uE ug midw : List Sg)
    (hFw : ∀ x : X.L (n + 1), (eF x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uF x)
    (hEw : ∀ x : X.L (n + 1), (eE x : X.A (n + 1)) = X.ModelWordOperator (n + 1) uE x)
    (hgw : ∀ x : X.L (n + 1), (gg x : X.A (n + 1)) = X.ModelWordOperator (n + 1) ug x)
    (heE : eE * eE = eE) (a : LinearMap.range eE →ₗ[PowerQuotientRing W p (n + 1)] LinearMap.range eE)
    (hgga : ∀ x : LinearMap.range eE, eE (gg (eE x)) = (a x : X.L (n + 1))) (z : PowerQuotientRing W p (n + 1))
    (ha : psi eF bF ((a ⟨eE ⟨X.ModelWordOperator (n + 1) midw ((bF 0 : X.L (n + 1)) : X.A (n + 1)),
        tw_mem X hA _ midw _ (bF 0 : X.L (n + 1)).2⟩, LinearMap.mem_range_self _ _⟩ :
          LinearMap.range eE) : X.L (n + 1)) = z) :
    ∀ x ∈ X.L (n + 1), X.ModelWordOperator (n + 1) (uF ++ midw ++ ((uE ++ ug ++ uE) ++ uF)) x =
      z • X.ModelWordOperator (n + 1) uF x := by
  intro x hx
  set b0 : X.L (n + 1) := ((bF 0 : LinearMap.range eF) : X.L (n + 1)) with hb0
  set w1 : X.L (n + 1) := ⟨X.ModelWordOperator (n + 1) midw (b0 : X.A (n + 1)), tw_mem X hA _ midw _ b0.2⟩ with hw1
  set v0 : LinearMap.range eE := ⟨eE w1, LinearMap.mem_range_self _ _⟩ with hv0
  have hx1 : X.ModelWordOperator (n + 1) uF x = psi eF bF ⟨x, hx⟩ • (b0 : X.A (n + 1)) := by
    rw [← Submodule.coe_smul, ← rk1]; exact (hFw ⟨x, hx⟩).symm
  have hid0 : eE (v0 : X.L (n + 1)) = v0 := by
    show eE (eE w1) = eE w1
    rw [← Module.End.mul_apply, heE]
  have hin : X.ModelWordOperator (n + 1) uF (X.ModelWordOperator (n + 1) uE (X.ModelWordOperator (n + 1) ug (X.ModelWordOperator (n + 1) uE
      (X.ModelWordOperator (n + 1) midw (b0 : X.A (n + 1)))))) = z • (b0 : X.A (n + 1)) := by
    have e1 : X.ModelWordOperator (n + 1) uE (X.ModelWordOperator (n + 1) midw (b0 : X.A (n + 1))) =
        ((v0 : X.L (n + 1)) : X.A (n + 1)) := (hEw w1).symm
    have e2 : X.ModelWordOperator (n + 1) ug ((v0 : X.L (n + 1)) : X.A (n + 1)) =
        ((gg (v0 : X.L (n + 1)) : X.L (n + 1)) : X.A (n + 1)) := (hgw _).symm
    have e3 : X.ModelWordOperator (n + 1) uE ((gg (v0 : X.L (n + 1)) : X.L (n + 1)) : X.A (n + 1)) =
        ((a v0 : X.L (n + 1)) : X.A (n + 1)) := by
      rw [← hEw, ← hgga v0, hid0]
    rw [e1, e2, e3, ← hFw, rk1 eF bF, Submodule.coe_smul]
    exact congrArg (· • (b0 : X.A (n + 1))) ha
  simp only [tw_append, Module.End.mul_apply]
  rw [hx1]
  simp only [map_smul]
  rw [hin, smul_comm]

end RankOneBlock
end G
end PadicSections

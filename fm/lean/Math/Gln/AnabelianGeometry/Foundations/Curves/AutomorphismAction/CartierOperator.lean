import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Residues

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

section Ca
variable (hDe2 : DerivationStatementTwo) (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
include hDe2 hp hU hC

theorem cartier_semilinear_unique (γ : C.F ≃ₐ[Ω] C.F) (T S : C.F → C.F)
    (hTa : ∀ x y, T (x + y) = T x + T y) (hSa : ∀ x y, S (x + y) = S x + S y)
    (hTp : ∀ f x, T (f ^ p * x) = γ f * T x) (hSp : ∀ f x, S (f ^ p * x) = γ f * S x)
    (hTd : ∀ f, T (Δ.dr f) = 0) (hSd : ∀ f, S (Δ.dr f) = 0)
    (hl : T (Δ.dl Δ.t₀) = S (Δ.dl Δ.t₀)) (h : C.F) : T h = S h := by
  haveI := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨a, ha, -⟩ := (hDe2 p K k Ω hp hU C hC Δ).2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) h
  let T' : C.F →+ C.F := AddMonoidHom.mk' T hTa
  let S' : C.F →+ C.F := AddMonoidHom.mk' S hSa
  change T' h = S' h
  rw [ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change T (a i ^ p * Δ.t₀ ^ (i : ℕ)) = S (a i ^ p * Δ.t₀ ^ (i : ℕ))
  rw [hTp, hSp]
  congr 1
  have ht0 : Δ.t₀ ≠ 0 := by
    intro h0; have := Δ.h₁; rw [h0, map_zero] at this; exact zero_ne_one this
  by_cases hi : (i : ℕ) + 1 < p
  · have hc : (((i : ℕ) + 1 : ℕ) : Ω) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff Ω p]
      intro hd
      exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (not_le.2 hi)
    have hd : Δ.dr (Δ.t₀ ^ ((i : ℕ) + 1)) =
        algebraMap Ω C.F ((((i : ℕ) + 1 : ℕ) : Ω)) * Δ.t₀ ^ (i : ℕ) := by
      rw [Derivation.leibniz_pow, Δ.h₁, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_one,
        map_natCast]
    have e : Δ.t₀ ^ (i : ℕ) =
        Δ.dr (algebraMap Ω C.F ((((i : ℕ) + 1 : ℕ) : Ω)⁻¹) * Δ.t₀ ^ ((i : ℕ) + 1)) := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, hd,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [e, hTd, hSd]
  · have hip : (i : ℕ) + 1 = p := le_antisymm (Nat.succ_le_of_lt i.2) (not_lt.1 hi)
    have hpw : Δ.t₀ ^ p = Δ.t₀ ^ (i : ℕ) * Δ.t₀ := by
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m := ⟨_, rfl⟩
      rw [hm] at hip ⊢; rw [← hip, pow_succ]
    have e : Δ.t₀ ^ (i : ℕ) = Δ.t₀ ^ p * Δ.dl Δ.t₀ := by
      rw [CoordinateDerivation₂.dl, Δ.h₁, hpw, mul_assoc, mul_one_div_cancel ht0, mul_one]
    rw [e, hTp, hSp, hl]

theorem cartier_sh_comm (hCa0 : CartierOperatorStatement) (γ : C.F ≃ₐ[Ω] C.F) (h : C.F) :
    Δ.CartierOperator p (Δ.sh γ h) = Δ.sh γ (Δ.CartierOperator p h) := by
  have hc := hCa0 p K k Ω hp hU C hC Δ
  have ht0 : Δ.t₀ ≠ 0 := by
    intro h0; have := Δ.h₁; rw [h0, map_zero] at this; exact zero_ne_one this
  have hs0 : Δ.sh γ 0 = 0 := by simp [CoordinateDerivation₂.sh]
  have hdl : ∀ f : C.F, f ≠ 0 → Δ.CartierOperator p (Δ.dl f) = Δ.dl f := fun f hf => (hc.2.2.2.1 _).2 ⟨f, hf, rfl⟩
  refine cartier_semilinear_unique hDe2 p k hp hU hC Δ γ (fun x => Δ.CartierOperator p (Δ.sh γ x))
    (fun x => Δ.sh γ (Δ.CartierOperator p x)) (fun x y => ?_) (fun x y => ?_) (fun f x => ?_) (fun f x => ?_)
    (fun f => ?_) (fun f => ?_) ?_ h
  · simp only [sh_map_add, hc.2.1.1]
  · simp only [sh_map_add, hc.2.1.1]
  · simp only [sh_pow_mul_eq, hc.2.1.2.1]
  · simp only [hc.2.1.2.1]
    have := sh_pow_mul_eq Δ γ 1 f (Δ.CartierOperator p x)
    simpa using this
  · show Δ.CartierOperator p (Δ.sh γ (Δ.dr f)) = 0
    rw [sh_dr_eq_dr_apply hDe2 p k hp hU hC Δ]
    exact (hc.2.2.1 _).2 ⟨_, rfl⟩
  · show Δ.sh γ (Δ.CartierOperator p (Δ.dr f)) = 0
    rw [(hc.2.2.1 _).2 ⟨_, rfl⟩, hs0]
  · show Δ.CartierOperator p (Δ.sh γ (Δ.dl Δ.t₀)) = Δ.sh γ (Δ.CartierOperator p (Δ.dl Δ.t₀))
    rw [sh_dl_eq_dl_apply hDe2 p k hp hU hC Δ, hdl _ ht0, hdl _ ((map_ne_zero γ).2 ht0),
      sh_dl_eq_dl_apply hDe2 p k hp hU hC Δ]

end Ca

end PadicSections.G.Mv

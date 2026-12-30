import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.DecompositionLift
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.Wild
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLifting.PrimaryPart

open Nat

namespace PadicSections
namespace G

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

theorem exists_common_period_algAut (σ : Ω ≃ₐ[K] Ω) (x y : Ω) :
    ∃ N, 0 < N ∧ Function.IsPeriodicPt σ N x ∧ Function.IsPeriodicPt σ N y := by
  obtain ⟨hx, hx0⟩ := algEquiv_isPeriodicPt_minimalPeriod_and_pos σ x
  obtain ⟨hy, hy0⟩ := algEquiv_isPeriodicPt_minimalPeriod_and_pos σ y
  exact ⟨_, Nat.mul_pos hx0 hy0, hx.mul_const _, hy.const_mul _⟩

noncomputable def AlgAutPrimePartHom {p : ℕ} (hp : p.Prime) (σ : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω where
  toFun := AlgAutPrimePartFun p σ
  map_one' := by
    rw [algAutPrimePartFun_eq_pow_key hp σ one_pos (x := 1) (by simp [Function.IsPeriodicPt, Function.IsFixedPt]),
      map_one]
  map_mul' x y := by
    obtain ⟨N, hN, hx, hy⟩ := exists_common_period_algAut σ x y
    have hxy : Function.IsPeriodicPt σ N (x * y) := by
      show (⇑σ)^[N] (x * y) = x * y
      rw [← AlgEquiv.coe_pow, map_mul, algEquiv_pow_apply_eq_of_isPeriodicPt σ hx, algEquiv_pow_apply_eq_of_isPeriodicPt σ hy]
    rw [algAutPrimePartFun_eq_pow_key hp σ hN hxy, algAutPrimePartFun_eq_pow_key hp σ hN hx,
      algAutPrimePartFun_eq_pow_key hp σ hN hy, map_mul]
  map_zero' := by
    rw [algAutPrimePartFun_eq_pow_key hp σ one_pos (x := 0) (by simp [Function.IsPeriodicPt, Function.IsFixedPt]),
      map_zero]
  map_add' x y := by
    obtain ⟨N, hN, hx, hy⟩ := exists_common_period_algAut σ x y
    have hxy : Function.IsPeriodicPt σ N (x + y) := by
      show (⇑σ)^[N] (x + y) = x + y
      rw [← AlgEquiv.coe_pow, map_add, algEquiv_pow_apply_eq_of_isPeriodicPt σ hx, algEquiv_pow_apply_eq_of_isPeriodicPt σ hy]
    rw [algAutPrimePartFun_eq_pow_key hp σ hN hxy, algAutPrimePartFun_eq_pow_key hp σ hN hx,
      algAutPrimePartFun_eq_pow_key hp σ hN hy, map_add]
  commutes' c := by
    show AlgAutPrimePartFun p σ _ = _
    unfold AlgAutPrimePartFun
    exact AlgEquiv.commutes _ c

end

theorem pow_eq_pow_mod_of_pow_eq_one₂ {G : Type} [Monoid G] (t : G) (M a : ℕ) (h : t ^ M = 1) :
    t ^ a = t ^ (a % M) := by
  conv_lhs => rw [← Nat.mod_add_div a M, pow_add, pow_mul, h, one_pow, mul_one]

theorem wildInertiaLifting_holds : WildInertiaLifting := by
  intro p hp K Ω _ _ _ _ _ _ w hres L _ _ τ n0 hτn hτw
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ₁, hσw, hσL⟩ := exists_decomposition_lift K Ω w L τ hτw
  let ψ := AlgAutPrimePartHom hp σ₁
  have hψ : ∀ x, ψ x = AlgAutPrimePartFun p σ₁ x := fun x => rfl
  let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  have hσ : ∀ x, σ x = AlgAutPrimePartFun p σ₁ x := fun x => rfl
  have hσw' : ∀ a, σ a ∈ w ↔ a ∈ w := by
    intro a
    rw [hσ]
    exact pres_pow w σ₁ hσw _ a
  refine ⟨σ, hσw', valuation_apply_sub_lt_one_of_stabilizes₂ w σ hσw' hres, ?_, ?_⟩
  · intro a ha
    obtain ⟨hpa, hpa0⟩ := algEquiv_isPeriodicPt_minimalPeriod_and_pos σ₁ a
    set n := Function.minimalPeriod σ₁ a with hn
    have hn0 : n ≠ 0 := hpa0.ne'
    obtain ⟨u, hu⟩ := ordCompl_dvd_primePartExponent hp hn0
    set m := ordCompl[p] n with hm
    let g := σ₁ ^ m
    have hgw : ∀ b, g b ∈ w ↔ b ∈ w := pres_pow w σ₁ hσw m
    have hv : ∀ b, w.valuation (g b) = w.valuation b := by
      intro b
      refine valuation_apply_eq_of_stabilizes_of_periodic w g hgw b ?_
      obtain ⟨hpb, hpb0⟩ := algEquiv_isPeriodicPt_minimalPeriod_and_pos σ₁ b
      refine ⟨Function.minimalPeriod σ₁ b, hpb0, ?_⟩
      rw [← pow_mul, mul_comm]
      exact algEquiv_pow_apply_eq_of_isPeriodicPt σ₁ (hpb.mul_const m)
    have hA : (g ^ (p ^ (n.factorization p))) a = a := by
      show ((σ₁ ^ m) ^ (p ^ (n.factorization p))) a = a
      rw [← pow_mul, hm, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact algEquiv_pow_apply_eq_of_isPeriodicPt σ₁ hpa
    have hw := valuation_pow_apply_mul_inv_sub_one_lt_one w p g hgw hv hres ha (n.factorization p) hA u
    rw [hσ]
    unfold AlgAutPrimePartFun
    rw [← hn, hu, pow_mul]
    exact hw
  · intro x
    have hpow : ∀ (k : ℕ) (y : L), (σ₁ ^ k) (y : Ω) = (((τ ^ k) y : L) : Ω) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih => intro y; rw [_root_.pow_succ', AlgEquiv.mul_apply, ih, hσL, _root_.pow_succ', AlgEquiv.mul_apply]
    obtain ⟨hpx, hpx0⟩ := algEquiv_isPeriodicPt_minimalPeriod_and_pos σ₁ (x : Ω)
    have hN := hpx.mul_const (p ^ n0)
    have hN0 : 0 < Function.minimalPeriod σ₁ (x : Ω) * p ^ n0 := Nat.mul_pos hpx0 (pow_pos hp.pos _)
    have hmod : PrimePartExponent p (Function.minimalPeriod σ₁ (x : Ω) * p ^ n0) % p ^ n0 = 1 % p ^ n0 :=
      primePartExponent_modEq_one₂ hp hN0.ne' (dvd_mul_left _ _)
    have hτe : τ ^ PrimePartExponent p (Function.minimalPeriod σ₁ (x : Ω) * p ^ n0) = τ := by
      rw [pow_eq_pow_mod_of_pow_eq_one₂ τ (p ^ n0) _ hτn, hmod, ← pow_eq_pow_mod_of_pow_eq_one₂ τ (p ^ n0) 1 hτn,
        pow_one]
    rw [hσ, algAutPrimePartFun_eq_pow_key hp σ₁ hN0 hN, hpow, hτe]

end G
end PadicSections

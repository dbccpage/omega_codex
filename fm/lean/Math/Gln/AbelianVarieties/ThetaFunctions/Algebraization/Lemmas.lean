import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.GaloisEigenspaces
import Gln.AbelianVarieties.ThetaFunctions.Galois.CoefficientLift
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaAlgebraization.AlgebraizationLemmas

open Complex ComplexConjugate NumberField Five ThetaGeometricPoints AnalyticThetaSeries AnalyticThetaSeries.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : Qb →+* ℂ}

open ThetaTorsionValues WGal Matrix in
theorem core {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : InSiegelHalfSpace₂ Ω) (h' : InSiegelHalfSpace₂ Ω') (hm : Even m) (hF : Hol Ω 1 F) (hF' : Hol Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F) (hl' : ∀ l, tr 1 ((m : ℝ) • lat l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (lat l) = lat (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (lat l) = (m : ℝ) • lat l' → ∃ l'', lat l = (m : ℝ) • lat l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, lat l ∈ Λ) (h₆ : ∀ b : ThetaIndex n m, pt b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (ThetaSeriesValue Ω a) = d * ThetaSeriesValue Ω' (T a) := by
  have k : (Fintype.card (ThetaIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_P (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := P_eq h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := smul_pt b
  have hu' : (m : ℝ) • T (pt b) = lat (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := Q_eq h' hm hF' hl' hu'
  choose r hr using fun c : ThetaIndex n m => red (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : ThetaIndex n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [lat_add, lat_smul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [lat_add, lat_smul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← lat_smul] at hl
    exact up_inj (l := l) (by rw [← lat_inj hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (ThetaSeriesValue Ω a) = c * c₁ * ThetaSeriesValue Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - pt b))
    have e' := congrFun hc' (T (a - pt b))
    rw [WGal.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (pt b)) (lat (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (WGal.per hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, tr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (ex_ne (sym (T (pt b)) (T (a - pt b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, sym_neg_left, sym_neg_left, sym_add_left, sym_add_left, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), ex_int, map_zpow₀, map_neg,
      map_one, ← ex_int, ex_congr (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ThetaAlgebraization.AlgebraizationLemmas

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.StabiliserCorrection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.KummerSubgroup

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

theorem congruentToConstant_unique₃_atEveryPrime {x : T.KK} {c d : Qb p} (hc : congruentToConstant O.1 x c) (hd : congruentToConstant O.1 x d) : c = d := by
  refine eq_of_congruentToConstant_algebraMap O.2.1 ?_
  unfold congruentToConstant at *
  have : algebraMap (Qb p) T.KK c - algebraMap (Qb p) T.KK d =
      (x - algebraMap (Qb p) T.KK d) - (x - algebraMap (Qb p) T.KK c) := by ring
  rw [this]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt hd hc)
variable {s : ℕ → T.KK} {t : T.M ⊤}

theorem exists_act_div_root_congruentToConstant_atEveryPrime (hs0 : s 0 = t) (hs : ∀ k, s k ≠ 0) (hsc : ∀ k, congruentToConstant O.1 (s (k + 1) ^ p / s k) (1 : Qb p))
    {e : T.E} (hK : spKAtEveryPrime T O e) (het : T.act e (t : T.KK) = t) (k : ℕ) :
    ∃ ζ : Qb p, ζ ≠ 0 ∧ congruentToConstant O.1 (T.act e (s k) / s k) ζ := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [hs0, het, div_self (hs0 ▸ hs 0)]; exact congruentToConstant_one
  | succ k ih =>
    obtain ⟨ζ, hζ0, hζ⟩ := ih
    set q := s (k + 1) ^ p / s k
    have hq0 : q ≠ 0 := div_ne_zero (pow_ne_zero _ (hs _)) (hs k)
    have h1 : congruentToConstant O.1 (T.act e q / q) (1 : Qb p) := by
      have := congruentToConstant_mul O.2.1 (congruentToConstant_act_one₂_atEveryPrime T O hK (hsc k)) (congruentToConstant_inv O.2.1 one_ne_zero (hsc k)).2
      rwa [inv_one, mul_one, ← div_eq_mul_inv] at this
    have h2 : (T.act e (s (k + 1)) / s (k + 1)) ^ p = (T.act e q / q) * (T.act e (s k) / s k) := by
      have e1 : s (k + 1) ^ p = q * s k := by rw [div_mul_cancel₀ _ (hs k)]
      rw [div_pow, ← map_pow, e1, map_mul]
      field_simp
    have h3 := congruentToConstant_mul O.2.1 h1 hζ
    rw [← h2, one_mul] at h3
    have h4 := congruentToConstant_valuation_eq_one O.2.1 hζ0 h3
    rw [map_pow] at h4
    exact exists_congruentToConstant_of_valuation_eq_one₂_atEveryPrime T O _ (valuation_eq_one_of_pow_eq_one₁₄_atEveryPrime T O hp.ne_zero h4)

end

end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection

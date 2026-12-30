import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct

noncomputable section

namespace PadicSections
namespace G

open B

theorem dvd_sum_sub_of_dvd_ne {X : Type} (G : X →₀ ℤ) (y : X) (n : ℤ) (h : ∀ Q, Q ≠ y → n ∣ G Q) :
    n ∣ G.sum (fun _ m => m) - G y := by
  classical
  have hG : G = (G - Finsupp.single y (G y)) + Finsupp.single y (G y) := by abel
  have hs : G.sum (fun _ m => m) = (G - Finsupp.single y (G y)).sum (fun _ m => m) + G y := by
    conv_lhs => rw [hG]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [hs, add_sub_cancel_right]
  unfold Finsupp.sum
  apply Finset.dvd_sum
  intro Q _
  by_cases hQ : Q = y
  · subst hQ; simp
  · simp only [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hQ), sub_zero]
    exact h Q hQ

theorem sum_domCongr_values {X Y : Type} (e : X ≃ Y) (G : X →₀ ℤ) :
    (Finsupp.domCongr e G).sum (fun _ m => m) = G.sum (fun _ m => m) := by
  classical
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem relation_zpow_of_mul_inv {F F' : Type} [Field F] [Field F'] (R : F → F' → Prop)
    (hne : ∀ f f', R f f' → f ≠ 0 ∧ f' ≠ 0)
    (hmul : ∀ f f' g g', R f f' → R g g' → R (f * g) (f' * g'))
    (hinv : ∀ f f', R f f' → R f⁻¹ f'⁻¹) (f : F) (f' : F') (h : R f f') :
    ∀ m : ℤ, R (f ^ m) (f' ^ m) := by
  have h1 : R 1 1 := by
    have := hmul _ _ _ _ h (hinv _ _ h)
    rwa [mul_inv_cancel₀ (hne _ _ h).1, mul_inv_cancel₀ (hne _ _ h).2] at this
  have hn : ∀ k : ℕ, R (f ^ k) (f' ^ k) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ _ ih h
  intro m
  cases m with
  | ofNat k => simpa using hn k
  | negSucc k => rw [zpow_negSucc, zpow_negSucc]; exact hinv _ _ (hn (k + 1))

theorem isDivOf_zpow₂ {K F : Type} [Field K] [Field F] [Algebra K F] {f : F} {D : HDiv K F}
    (hf : IsDivOf K F f D) (m : ℤ) : IsDivOf K F (f ^ m) (m • D) := by
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]
    exact CutNOPushA_pow hf k
  | negSucc k =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact CutNOPushA_inv (CutNOPushA_pow hf (k + 1))

end G
end PadicSections

end

import Mathlib

namespace PadicSections
namespace G

theorem cartierIndex_bound_of_regular {n p s R j e a b d X : ℤ} (hn : 0 < n) (hps : p * s = n * R + j)
    (hj0 : 0 < j) (hjn : j < n) (he1 : n * e ≤ p * (n - s)) (he2 : p * (n - s) < n * e + n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : 0 ≤ n * X + j * (a - b + n * d) + n - 1) :
    p * (n - s) * d + e * a - (e + 1) * b ≤ (p - R) * (a - b + n * d) + X := by
  have ht : e = p - R - 1 := by
    have h1 : n * (e - p + R) < 0 := by nlinarith
    have h2 : 0 < n * (e - p + R + 2) := by nlinarith
    have h3 : e - p + R < 0 := by
      by_contra hc; push Not at hc; nlinarith
    have h4 : 0 < e - p + R + 2 := by
      by_contra hc; push Not at hc; nlinarith
    omega
  subst ht
  have hY : 0 < n * (X + j * d + a + 1) := by
    rcases (show (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  have hY' : 0 < X + j * d + a + 1 := by
    by_contra hc; push Not at hc; nlinarith
  have hd : p * (n - s) * d = p * n * d - (n * R + j) * d := by rw [← hps]; ring
  nlinarith

theorem component_regular_of_goodTriple_bound {n p s R j e a b d X : ℤ} (hn : 0 < n) (hps : p * s = n * R + j)
    (hj0 : 0 < j) (hjn : j < n) (he1 : n * e ≤ p * (n - s)) (he2 : p * (n - s) < n * e + n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : p * (n - s) * d + e * a - (e + 1) * b ≤ (p - R) * (a - b + n * d) + X) :
    0 ≤ n * X + j * (a - b + n * d) + n - 1 := by
  have ht : e = p - R - 1 := by
    have h1 : n * (e - p + R) < 0 := by nlinarith
    have h2 : 0 < n * (e - p + R + 2) := by nlinarith
    have h3 : e - p + R < 0 := by
      by_contra hc; push Not at hc; nlinarith
    have h4 : 0 < e - p + R + 2 := by
      by_contra hc; push Not at hc; nlinarith
    omega
  subst ht
  have hd : p * (n - s) * d = p * n * d - (n * R + j) * d := by rw [← hps]; ring
  have hYa : 0 ≤ X + j * d + a := by nlinarith
  have hm := mul_nonneg hn.le hYa
  rcases (show (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith

end G
end PadicSections

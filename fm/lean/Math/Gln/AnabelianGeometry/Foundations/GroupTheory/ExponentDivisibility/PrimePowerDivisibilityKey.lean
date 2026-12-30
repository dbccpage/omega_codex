import Mathlib

namespace PadicSections.G

theorem freeT5Key_dvd (r e k : ℕ) [Fact r.Prime] (a w Y : ℤ) (hw : (r:ℤ)^k ∣ w)
    (hq : ¬ (r:ℤ)^e ∣ a*Y) (hd : (r:ℤ)^e ∣ (a - w)*Y) : (r:ℤ)^k ∣ a := by
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact hq (by simp)
  have hY0 : Y ≠ 0 := by rintro rfl; exact hq (by simp)
  have hm : padicValInt r a < k := by
    by_contra h; push Not at h; exact ha ((padicValInt_dvd_iff k a).2 (Or.inr h))
  have hv : padicValInt r (a*Y) = padicValInt r a + padicValInt r Y := padicValInt.mul ha0 hY0
  have he : padicValInt r (a*Y) < e := by
    by_contra h; push Not at h; exact hq ((padicValInt_dvd_iff e _).2 (Or.inr h))
  have h1 : (r:ℤ)^(padicValInt r a + padicValInt r Y + 1) ∣ w*Y := by
    have h' : (r:ℤ)^(padicValInt r a + 1) ∣ w := (pow_dvd_pow (r:ℤ) (show padicValInt r a + 1 ≤ k by omega)).trans hw
    have hYd : (r:ℤ)^(padicValInt r Y) ∣ Y := (padicValInt_dvd_iff _ _).2 (Or.inr le_rfl)
    have h'' := mul_dvd_mul h' hYd
    rw [← pow_add] at h''
    rwa [show padicValInt r a + 1 + padicValInt r Y = padicValInt r a + padicValInt r Y + 1 by omega] at h''
  have h2 : (r:ℤ)^(padicValInt r a + padicValInt r Y + 1) ∣ (a-w)*Y :=
    (pow_dvd_pow (r:ℤ) (show padicValInt r a + padicValInt r Y + 1 ≤ e by omega)).trans hd
  have h3 : (r:ℤ)^(padicValInt r a + padicValInt r Y + 1) ∣ a*Y := by
    have h4 := dvd_add h2 h1; rwa [sub_mul, sub_add_cancel] at h4
  rcases (padicValInt_dvd_iff _ (a*Y)).1 h3 with h | h
  · exact hq (by rw [h]; exact dvd_zero _)
  · omega

end PadicSections.G

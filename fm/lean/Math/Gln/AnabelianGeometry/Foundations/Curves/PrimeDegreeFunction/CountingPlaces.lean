import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors

namespace PadicSections
namespace G

open B

theorem degreeOnePlaces_count {k E : Type} [Field k] [Field E] [Algebra k E]
    (hdeg : ∀ W : HPlace k E, W.deg = 1) (T : HDiv k E) (S : Finset (HPlace k E))
    (hT0 : ∀ W, 0 ≤ T W) (hTd : T.deg ≤ S.card) (hS : ∀ W ∈ S, 1 ≤ T W) :
    (∀ W ∈ S, T W = 1) ∧ ∀ W ∉ S, T W = 0 := by
  classical
  have hdegT : T.deg = ∑ W ∈ T.support, T W := by
    unfold HDiv.deg Finsupp.sum; simp [hdeg]
  have hsub : S ⊆ T.support := fun W hW => by
    rw [Finsupp.mem_support_iff]; have := hS W hW; omega
  have hsplit := Finset.sum_sdiff hsub (f := fun W => T W)
  have hSsum : (S.card : ℤ) ≤ ∑ W ∈ S, T W := by
    have := Finset.card_nsmul_le_sum S (fun W => T W) 1 hS
    simpa using this
  have hrest : 0 ≤ ∑ W ∈ T.support \ S, T W := Finset.sum_nonneg (fun W _ => hT0 W)
  have hall : ∑ W ∈ S, T W = S.card := by linarith
  have hrest0 : ∑ W ∈ T.support \ S, T W = 0 := by linarith
  constructor
  · intro W hW
    have h1 : ∑ V ∈ S, (T V - 1) = 0 := by rw [Finset.sum_sub_distrib]; simp [hall]
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun V hV => by have := hS V hV; omega)).1 h1 W hW
    omega
  · intro W hW
    by_contra hne
    have hmem : W ∈ T.support \ S := Finset.mem_sdiff.2 ⟨Finsupp.mem_support_iff.2 hne, hW⟩
    exact hne ((Finset.sum_eq_zero_iff_of_nonneg (fun V _ => hT0 V)).1 hrest0 W hmem)

theorem sign_eq_of_dvd_sub {n : ℤ} (hn : 3 ≤ n) (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hd : n ∣ a - b) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · norm_num at hd; have := Int.le_of_dvd (by norm_num) hd; omega
  · norm_num at hd; have := Int.le_of_dvd (by norm_num) hd; omega
  · rfl

theorem sub_mem_principal_of_coeff_pm_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hdiv : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D)
    {n : ℕ} (hn : 3 ≤ n) {A B N : HDiv k F} (hA : ∀ V, A V = 0 ∨ A V = 1)
    (hB : ∀ V, B V = 0 ∨ B V = 1) (hAB : ∀ V, A V = 0 ∨ B V = 0) {V0 : HPlace k F}
    (hV0 : A V0 = 1) {f g0 x0 : F} (hf : IsDivOf k F f (A - B + (n : ℤ) • N)) (hg0 : g0 ≠ 0)
    (i : ℕ) (hx0 : x0 = g0 ^ n * f ^ i) (hx0ne : x0 ≠ 0) {X0 : HDiv k F}
    (hX0 : IsDivOf k F x0 X0) (hon : ∀ V, (A V = 1 ∨ B V = 1) → X0 V = 1 ∨ X0 V = -1)
    (hoff : ∀ V, A V = 0 → B V = 0 → X0 V = 0) : A - B ∈ Prin k F := by
  obtain ⟨Dg, hDg⟩ := hdiv g0 hg0
  have hX : X0 = (n : ℤ) • Dg + (i : ℤ) • (A - B + (n : ℤ) • N) := by
    apply isDivOf_unique₉ hU hX0
    rw [hx0]; exact isDivOf_mul₁₂ (isDivOf_pow_zsmul hDg n) (isDivOf_pow_zsmul hf i)
  have hcong : ∀ V, (n : ℤ) ∣ X0 V - i * (A V - B V) := by
    intro V
    rw [hX]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    exact ⟨Dg V + i * N V, by ring⟩
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have he : X0 V0 = 1 ∨ X0 V0 = -1 := hon V0 (Or.inl hV0)
  have hB0 : B V0 = 0 := by rcases hAB V0 with h | h <;> omega
  have hXe : X0 = X0 V0 • (A - B) := by
    ext V
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    have h0 := hcong V0
    rw [hV0, hB0] at h0
    rcases hA V with hAV | hAV <;> rcases hB V with hBV | hBV
    · rw [hoff V hAV hBV, hAV, hBV]; ring
    · have h1 := hcong V
      rw [hAV, hBV] at h1
      have : X0 V = -X0 V0 := sign_eq_of_dvd_sub hn' _ _ (hon V (Or.inr hBV))
        (by rcases he with h | h <;> simp [h]) (by
          have h2 := dvd_add h1 h0
          rwa [show X0 V - (i : ℤ) * (0 - 1) + (X0 V0 - (i : ℤ) * (1 - 0)) = X0 V - -X0 V0 by ring] at h2)
      rw [this, hAV, hBV]; ring
    · have h1 := hcong V
      rw [hAV, hBV] at h1
      have : X0 V = X0 V0 := sign_eq_of_dvd_sub hn' _ _ (hon V (Or.inl hAV)) he (by
          have h2 := dvd_sub h1 h0
          rwa [show X0 V - (i : ℤ) * (1 - 0) - (X0 V0 - (i : ℤ) * (1 - 0)) = X0 V - X0 V0 by ring] at h2)
      rw [this, hAV, hBV]; ring
    · exfalso; rcases hAB V with h | h <;> omega
  rcases he with he1 | he1
  · have : A - B = X0 := by rw [hXe, he1, one_smul]
    rw [this]; exact ⟨x0, hx0ne, hX0⟩
  · have : A - B = -X0 := by rw [hXe, he1, neg_smul, one_smul, neg_neg]
    rw [this]; exact (Prin k F).neg_mem ⟨x0, hx0ne, hX0⟩

end G
end PadicSections

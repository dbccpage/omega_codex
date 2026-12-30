import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_pow_mul_unif_pow_ne (p : ℕ) [hp : Fact p.Prime] {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ)
    (hdisc : ∀ f : C.F, f ≠ 0 → ∃ m : ℤ, V.1.valuation f = V.1.valuation τ ^ m) (b : Fin p → C.F) :
    ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)), i ≠ j →
      b i ^ p * τ ^ (i : ℕ) ≠ 0 → b j ^ p * τ ^ (j : ℕ) ≠ 0 →
      V.1.valuation (b i ^ p * τ ^ (i : ℕ)) ≠ V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := by
  have g0 := valuation_unif_pos hτ
  have hinj := (zpow_right_strictAnti₀ g0 hτ.1).injective
  intro i _ j _ hij hi hj
  have hbi : b i ≠ 0 := fun h => hi (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
  have hbj : b j ≠ 0 := fun h => hj (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
  obtain ⟨mi, hmi⟩ := hdisc _ hbi
  obtain ⟨mj, hmj⟩ := hdisc _ hbj
  rw [valuation_pow_mul_unif_pow p hτ _ mi hmi, valuation_pow_mul_unif_pow p hτ _ mj hmj]
  intro heq
  have h2 := hinj heq
  have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
  have hj' : ((j : ℕ) : ℤ) < p := by exact_mod_cast j.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  rcases lt_trichotomy mi mj with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_right (show mi + 1 ≤ mj by omega) hp0]
  · subst h
    exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ))))
  · nlinarith [mul_le_mul_of_nonneg_right (show mj + 1 ≤ mi by omega) hp0]

theorem valuation_dr_le_of_pole_order_le (Δ : CoordinateDerivation₂ C) (p : ℕ) [hp : Fact p.Prime] [CharP C.F p] [IsAlgClosed Ω]
    (hF : B.IsFunField Ω C.F) (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
    (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))
    {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (m : ℤ) (g : C.F)
    (hg : V.1.valuation g ≤ V.1.valuation t ^ (-((p : ℤ) * m))) :
    V.1.valuation (Δ.dr g) ≤ V.1.valuation t ^ (-(Δ.K₀ V + (p : ℤ) * m)) := by
  have hdr := derivation_uniformizer_ne_zero Δ p hF hA ht
  have hdisc := exists_valuation_eq_unif_zpow₂ hF ht
  have g0 := valuation_unif_pos ht
  have g1 := ht.1
  obtain ⟨c, hc, -⟩ := hB t hdr g
  have hterm := (valuation_sum_eq_max_of_distinct V (fun i => c i ^ p * t ^ (i : ℕ)) Finset.univ
    (valuation_pow_mul_unif_pow_ne p ht hdisc c)).1
  rw [hc, map_sum]
  refine Valuation.map_sum_le _ (fun i _ => ?_)
  have hti := (hterm i (Finset.mem_univ _)).trans (hc ▸ hg)
  rw [dr_pow_char_mul, Derivation.leibniz_pow, map_mul, map_pow]
  by_cases hci : c i = 0
  · rw [hci, map_zero, zero_pow hp.out.ne_zero, zero_mul]; exact zero_le
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0, zero_smul, map_zero, mul_zero]; exact zero_le
  obtain ⟨mi, hmi⟩ := hdisc _ hci
  rw [valuation_pow_mul_unif_pow p ht _ mi hmi, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1] at hti
  have hv1 : V.1.valuation ((i : ℕ) • t ^ ((i : ℕ) - 1) • Δ.dr t) ≤
      V.1.valuation t ^ (((i : ℕ) : ℤ) - 1) * V.1.valuation t ^ (-Δ.K₀ V) := by
    rw [smul_eq_mul, nsmul_eq_mul, map_mul, map_mul, map_pow, Δ.hK V t ht]
    have hn : V.1.valuation ((i : ℕ) : C.F) ≤ 1 :=
      (V.1.valuation_le_one_iff _).2 (natCast_mem V.1 (i : ℕ))
    have e : V.1.valuation t ^ ((i : ℕ) - 1) = V.1.valuation t ^ (((i : ℕ) : ℤ) - 1) := by
      rw [← zpow_natCast]; congr 1; omega
    rw [e]
    calc V.1.valuation ((i : ℕ) : C.F) * (V.1.valuation t ^ (((i : ℕ) : ℤ) - 1) *
          V.1.valuation t ^ (-Δ.K₀ V))
        ≤ 1 * (V.1.valuation t ^ (((i : ℕ) : ℤ) - 1) * V.1.valuation t ^ (-Δ.K₀ V)) :=
          mul_le_mul_left hn _
      _ = _ := one_mul _
  have hγ : V.1.valuation t ≠ 0 := g0.ne'
  calc V.1.valuation (c i) ^ p * V.1.valuation ((i : ℕ) • t ^ ((i : ℕ) - 1) • Δ.dr t)
      ≤ V.1.valuation (c i) ^ p * (V.1.valuation t ^ (((i : ℕ) : ℤ) - 1) *
          V.1.valuation t ^ (-Δ.K₀ V)) := mul_le_mul_right hv1 _
    _ = V.1.valuation t ^ (mi * p + (((i : ℕ) : ℤ) - 1) + -Δ.K₀ V) := by
        rw [hmi, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hγ, ← zpow_add₀ hγ]; ring_nf
    _ ≤ V.1.valuation t ^ (-(Δ.K₀ V + (p : ℤ) * m)) := by
        rw [zpow_le_zpow_iff_right_of_lt_one₀ g0 g1]
        have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
        have hi1 : (1 : ℤ) ≤ ((i : ℕ) : ℤ) := by exact_mod_cast hpos
        have hp0 : (0 : ℤ) ≤ p := by positivity
        by_contra hcon
        push Not at hcon
        have : mi + 1 ≤ -m := by
          by_contra h2; push Not at h2
          nlinarith [mul_le_mul_of_nonneg_right (show -m ≤ mi by omega) hp0]
        nlinarith [mul_le_mul_of_nonneg_right this hp0]

end PadicSections.G.Mv

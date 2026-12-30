import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Reexpansion

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem valuation_frobeniusCoeff_lt_one {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (σ : C.F) (hσ : B.IsUnif V σ) (c : Ω) (hc : c ≠ 0) (h : C.F)
    (G : Fin p → C.F)
    (hG : (algebraMap Ω C.F c + σ) ^ p * h = ∑ j : Fin p, G j ^ p * (algebraMap Ω C.F c + σ) ^ (j : ℕ))
    (hdh : V.1.valuation (Δ.dr h) ≤ V.1.valuation σ ^ (-(Δ.K₀ V) + p)) :
    ∀ j : Fin p, (j : ℕ) ≠ 0 → V.1.valuation (G j) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hσ0 : V.1.valuation σ ≠ 0 := B.Voc_unif_ne_zero V hσ
  have hσpos : 0 < V.1.valuation σ := zero_lt_iff.2 hσ0
  have hc1 : V.1.valuation (algebraMap Ω C.F c) = 1 := valuation_const_eq_one₄ V c hc
  set t := algebraMap Ω C.F c + σ with ht
  have hvt : V.1.valuation t = 1 := by
    rw [ht, Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact hσ.1), hc1]
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at hvt; exact zero_ne_one hvt
  choose r hr using fun (j l : Fin p) =>
    IsAlgClosed.exists_pow_nat_eq (((j : ℕ).choose (l : ℕ) : Ω) * c ^ ((j : ℕ) - (l : ℕ))) hp.pos
  set H : Fin p → C.F := fun l => ∑ j : Fin p, algebraMap Ω C.F (r j l) * G j with hH
  have hsum : ∑ l : Fin p, H l ^ p * σ ^ (l : ℕ) = t ^ p * h := by
    rw [hG]; exact frobeniusCoeff_reexpand_shift c σ G r hr
  have hdap : ∀ x : C.F, Δ.dr (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow]; simp [CharP.cast_eq_zero]
  have hdσv : V.1.valuation (Δ.dr σ) = V.1.valuation σ ^ (-(Δ.K₀ V)) := Δ.hK V σ hσ
  set b : Fin p → C.F := fun l => H l ^ p * (((l : ℕ) : C.F) * σ ^ ((l : ℕ) - 1) * Δ.dr σ) with hb
  have hdsum : ∑ l, b l = t ^ p * Δ.dr h := by
    have := congrArg Δ.dr hsum
    rw [Derivation.leibniz, hdap, smul_zero, add_zero, smul_eq_mul, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, hdap, smul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul]
    simp only [b, nsmul_eq_mul, smul_eq_mul]
    ring
  have hcast : ∀ l : Fin p, ((l : ℕ) : C.F) = algebraMap Ω C.F ((l : ℕ) : Ω) := fun l => by simp
  have hlΩ : ∀ l : Fin p, (l : ℕ) ≠ 0 → ((l : ℕ) : Ω) ≠ 0 := by
    intro l hl
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hl) h) (by have := l.2; omega)
  have hbord2 : ∀ l, b l ≠ 0 → ∃ n : ℤ, V.1.valuation (H l) = V.1.valuation σ ^ n ∧
      V.1.valuation (b l) = V.1.valuation σ ^ ((p : ℤ) * n + (l : ℕ) + (-1 - Δ.K₀ V)) := by
    intro l hl
    have hHl : H l ≠ 0 := fun h0 => hl (by simp [b, h0, zero_pow hp.ne_zero])
    have hl0 : ((l : ℕ) : C.F) ≠ 0 := fun h0 => hl (by simp [b, h0])
    have hl1 : 1 ≤ (l : ℕ) := by
      rcases Nat.eq_zero_or_pos (l : ℕ) with h | h
      · exact absurd (by rw [h, Nat.cast_zero]) hl0
      · exact h
    obtain ⟨D, hD⟩ := CapCntZ.div_exists hC.1 hHl
    refine ⟨D V, hD V σ hσ, ?_⟩
    have hv1 := valuation_const_eq_one₄ V _ (hlΩ l (by omega))
    rw [← hcast] at hv1
    simp only [b, map_mul, map_pow, hD V σ hσ, hv1, hdσv, one_mul]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hσ0, ← zpow_add₀ hσ0]
    congr 1
    push_cast [hl1]
    ring
  have hbord : ∀ l, b l ≠ 0 → ∃ n : ℤ, V.1.valuation (b l) = V.1.valuation σ ^ ((p : ℤ) * n + (l : ℕ) + (-1 - Δ.K₀ V)) :=
    fun l hl => let ⟨n, _, h2⟩ := hbord2 l hl; ⟨n, h2⟩
  have hkey := key_valuation_term_le_valuation_sum hσ b _ hbord
  have hvsum : V.1.valuation (∑ l, b l) = V.1.valuation (Δ.dr h) := by
    rw [hdsum, map_mul, map_pow, hvt, one_pow, one_mul]
  have hHj : ∀ j : Fin p, (j : ℕ) ≠ 0 → V.1.valuation (H j) < 1 := by
    intro j hj
    by_cases hH0 : H j = 0
    · rw [hH0, map_zero]; exact zero_lt_one
    have hbj : b j ≠ 0 := by
      simp only [b]
      refine mul_ne_zero (pow_ne_zero _ hH0) (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (fun h0 => hσ0 (by rw [h0, map_zero])))) ?_)
      · rw [hcast]; exact fun h0 => hlΩ j hj ((map_eq_zero _).mp h0)
      · intro h0; rw [h0, map_zero] at hdσv; exact zpow_ne_zero _ hσ0 hdσv.symm
    obtain ⟨n, hn1, hn2⟩ := hbord2 j hbj
    have hle := (hkey j).trans (hvsum ▸ hdh)
    rw [hn2, valuation_unif_zpow_le_iff₄ hσ] at hle
    have hj1 := j.2
    have hn : 1 ≤ n := by
      by_contra hcon
      push Not at hcon
      have : (p : ℤ) * n ≤ 0 := by nlinarith
      omega
    rw [hn1]
    calc V.1.valuation σ ^ n ≤ V.1.valuation σ ^ (1 : ℤ) := (valuation_unif_zpow_le_iff₄ hσ _ _).2 hn
      _ < 1 := by rw [zpow_one]; exact hσ.1
  have hr0 : ∀ j l : Fin p, (j : ℕ) < l → r j l = 0 := by
    intro j l hjl
    have := hr j l
    rw [Nat.choose_eq_zero_of_lt hjl, Nat.cast_zero, zero_mul] at this
    exact pow_eq_zero_iff hp.ne_zero |>.mp this
  have hr1 : ∀ j : Fin p, r j j = 1 := by
    intro j
    have h1 := hr j j
    rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at h1
    have h2 : (r j j - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hp.ne_zero |>.mp h2)
  have hvr : ∀ j l : Fin p, V.1.valuation (algebraMap Ω C.F (r j l)) ≤ 1 :=
    fun j l => (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have main : ∀ d : ℕ, ∀ j : Fin p, (j : ℕ) ≠ 0 → p - 1 - (j : ℕ) = d → V.1.valuation (G j) < 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj hd
      have hsplit := Finset.add_sum_erase Finset.univ (fun j' => algebraMap Ω C.F (r j' j) * G j')
        (Finset.mem_univ j)
      rw [hr1, map_one, one_mul] at hsplit
      have hGj : G j = H j - ∑ j' ∈ Finset.univ.erase j, algebraMap Ω C.F (r j' j) * G j' := by
        rw [hH]; simp only; rw [← hsplit]; ring
      have hS : V.1.valuation (∑ j' ∈ Finset.univ.erase j, algebraMap Ω C.F (r j' j) * G j') < 1 := by
        refine Valuation.map_sum_lt _ one_ne_zero fun j' hj' => ?_
        have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [hr0 j' j hlt, map_zero, zero_mul, map_zero]; exact zero_lt_one
        · rw [map_mul]
          have hj'0 : (j' : ℕ) ≠ 0 := by omega
          have hlt' : p - 1 - (j' : ℕ) < d := by have := j'.2; omega
          exact (mul_le_of_le_one_left' (hvr j' j)).trans_lt (ih _ hlt' j' hj'0 rfl)
      rw [hGj]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hHj j hj) hS)
  exact fun j hj => main _ j hj rfl

end PadicSections.G

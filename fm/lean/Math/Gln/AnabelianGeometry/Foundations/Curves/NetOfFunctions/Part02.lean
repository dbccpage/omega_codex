import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.DerivationOfPowers

namespace PadicSections
namespace G
open PadicSections.B PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem secondDerivNeZero_holds (p : ℕ) : SecondDerivNeZero k F p := by
  intro y g Z B0 W δ H hG hδ hdd
  obtain ⟨hFF, hk, hch, hp, hp2, -⟩ := H
  obtain ⟨hWr, hWne, -, -, ⟨Zg, hgd, -, hZgW⟩, hun, -⟩ := hG
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.1 hWne
  have hw' : W w ≠ 0 := by simpa using hw
  have hZw : Zg w = 0 := (hZgW w).resolve_right hw'
  have hW1 : W w = 1 := by have := hWr.1 w; have := hWr.2 w; simp at *; omega
  obtain ⟨c, E, hE, hEw⟩ := hun w hw'
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : ExpChar F p := ExpChar.prime hp
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hFF).2.1 w
  set s := y - algebraMap k F c with hsdef
  have hvs : w.1.valuation s = w.1.valuation t := by rw [hE w t ht, hEw, zpow_one]
  have hs : IsUnif w s := ⟨hvs ▸ ht.1, fun a ha => hvs ▸ ht.2 a ha⟩
  have hδs : δ s = 1 := by rw [hsdef, map_sub, hδ, Derivation.map_algebraMap, sub_zero]
  have hvg : w.1.valuation g = w.1.valuation s ^ (-1 : ℤ) := by
    rw [hgd w s hs, Finsupp.sub_apply, hZw, hW1]; rfl
  obtain ⟨a, ha⟩ := PadicSections.K.frobenius_uniformizerPowersSpan_holds p k F hp hFF w s hs g
  have hfn : ∀ n : ℕ, ((n : F)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hfn1 : ∀ n : ℕ, ((n : F) - 1) ^ p = (n : F) - 1 := fun n => by
    rw [← frobenius_def, map_sub, map_natCast, map_one]
  have hsum : s ^ 2 * δ (δ g) =
      ∑ j : Fin p, ((j : F) * ((j : F) - 1) * a j) ^ p * s ^ (j : ℕ) := by
    rw [ha, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivation_pow_char_mul δ p, derivation_pow_char_mul δ p, mul_left_comm, sq_mul_derivation_derivation_pow δ s hδs, mul_pow, mul_pow,
      hfn, hfn1]
    ring
  have hzero : ∑ j : Fin p, ((j : F) * ((j : F) - 1) * a j) ^ p * s ^ (j : ℕ) =
      ∑ j : Fin p, (0 : Fin p → F) j ^ p * s ^ (j : ℕ) := by
    rw [← hsum, hdd, mul_zero]
    simp [zero_pow hp.ne_zero]
  have hb := frobeniusCoeffUniqueImplication_holds p (PadicSections.K.frobeniusTermOrderGe_holds p) (PadicSections.K.infiniteOrderEqZero_holds p) k F hp hFF w s hs
    _ _ hzero
  have haj : ∀ j : Fin p, 2 ≤ (j : ℕ) → a j = 0 := by
    intro j hj
    have h1 := congrFun hb j
    simp only [Pi.zero_apply, mul_eq_zero] at h1
    have hjp := j.2
    rcases h1 with (h | h) | h
    · exfalso
      rw [CharP.cast_eq_zero_iff F p] at h
      exact absurd (Nat.eq_zero_of_dvd_of_lt h hjp) (by omega)
    · exfalso
      have : ((((j : ℕ) - 1 : ℕ)) : F) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
      rw [CharP.cast_eq_zero_iff F p] at this
      exact absurd (Nat.eq_zero_of_dvd_of_lt this (by omega)) (by omega)
    · exact h
  set i0 : Fin p := ⟨0, hp.pos⟩
  set i1 : Fin p := ⟨1, hp.one_lt⟩
  have hg2 : g = a i0 ^ p * s ^ (0 : ℕ) + a i1 ^ p * s ^ (1 : ℕ) := by
    rw [ha]
    refine Fintype.sum_eq_add i0 i1 (by simp [i0, i1, Fin.ext_iff]) fun x hx => ?_
    have h2 : 2 ≤ (x : ℕ) := by
      have h0 : (x : ℕ) ≠ 0 := fun h => hx.1 (Fin.ext h)
      have h1 : (x : ℕ) ≠ 1 := fun h => hx.2 (Fin.ext h)
      omega
    rw [haj x h2, zero_pow hp.ne_zero, zero_mul]
  have hvs0 : 0 < w.1.valuation s := zero_lt_iff.2 (Voc_unif_ne_zero w hs)
  have hinj := (zpow_right_strictAnti₀ hvs0 hs.1).injective
  have hexp : ∀ (b : F) (e : ℕ), b ≠ 0 →
      ∃ n : ℤ, w.1.valuation (b ^ p * s ^ e) = w.1.valuation s ^ (n * p + e) := by
    intro b e hb0
    obtain ⟨n, hn⟩ := PadicSections.K.valueZPowUniformizer_holds p k F hp hFF w s hs b hb0
    refine ⟨n, ?_⟩
    rw [map_mul, map_pow, map_pow, hn, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (Voc_unif_ne_zero w hs)]
  have hvg0 : w.1.valuation g ≠ 0 := by
    rw [hvg]; exact zpow_ne_zero _ (Voc_unif_ne_zero w hs)
  have hterm : ∀ (b : F) (e : ℕ), w.1.valuation g = w.1.valuation (b ^ p * s ^ e) →
      ∃ n : ℤ, (-1 : ℤ) = n * p + e := by
    intro b e he
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero, zero_mul, map_zero] at he
      exact hvg0 he
    obtain ⟨n, hn⟩ := hexp b e hb0
    exact ⟨n, hinj (show w.1.valuation s ^ (-1 : ℤ) = w.1.valuation s ^ (n * p + e) from by
      rw [← hvg, he, hn])⟩
  have hp2' : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have no1 : ∀ n : ℤ, (-1 : ℤ) ≠ n * p + (1 : ℕ) := by
    intro n hn
    have hd : (p : ℤ) ∣ 2 := ⟨-n, by push_cast at hn; linarith⟩
    have : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have no0 : ∀ n : ℤ, (-1 : ℤ) ≠ n * p + (0 : ℕ) := by
    intro n hn
    have hd : (p : ℤ) ∣ 1 := ⟨-n, by push_cast at hn; linarith⟩
    have : p ∣ 1 := by exact_mod_cast hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  set X := a i0 ^ p * s ^ (0 : ℕ)
  set Y := a i1 ^ p * s ^ (1 : ℕ)
  rcases lt_trichotomy (w.1.valuation X) (w.1.valuation Y) with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := hterm (a i1) 1 (by rw [hg2, add_comm, Valuation.map_add_eq_of_lt_left _ hlt])
    exact no1 n hn
  · by_cases hX : a i0 = 0
    · have hgY : g = Y := by rw [hg2]; simp [X, hX, zero_pow hp.ne_zero]
      obtain ⟨n, hn⟩ := hterm (a i1) 1 (by rw [hgY])
      exact no1 n hn
    · have hY : a i1 ≠ 0 := by
        rintro h0
        have : w.1.valuation X = 0 := by
          rw [heq]; simp [Y, h0, zero_pow hp.ne_zero]
        rw [map_eq_zero] at this
        simp [X] at this
        exact hX this.1
      obtain ⟨n0, hn0⟩ := hexp (a i0) 0 hX
      obtain ⟨n1, hn1⟩ := hexp (a i1) 1 hY
      have he : n0 * p + ((0 : ℕ) : ℤ) = n1 * p + ((1 : ℕ) : ℤ) := hinj (show w.1.valuation s ^ (n0 * p + ((0 : ℕ) : ℤ)) =
        w.1.valuation s ^ (n1 * p + ((1 : ℕ) : ℤ)) from by rw [← hn0, ← hn1]; exact heq)
      have hd : (p : ℤ) ∣ 1 := ⟨n0 - n1, by push_cast at he; linarith⟩
      have : p ∣ 1 := by exact_mod_cast hd
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · obtain ⟨n, hn⟩ := hterm (a i0) 0 (by rw [hg2, Valuation.map_add_eq_of_lt_left _ hgt])
    exact no0 n hn

end G
end PadicSections

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.ZeroCount

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial Classical

theorem card_torsion_zeros_mul_prime_pow_le (p : ℕ) [hpF : Fact p.Prime] (d : ℕ) (f : (Fin d →₀ ℕ) → ℂ_[p]) (m0 : Fin d →₀ ℕ)
    (hf0 : f m0 ≠ 0) (hfle : ∀ m : Fin d →₀ ℕ, ‖f m‖ ≤ ‖f m0‖) :
    ∃ N : ℕ, ∀ k : ℕ, Set.ncard {ζ : Fin d → ℂ_[p] | (∀ i : Fin d, ζ i ^ p ^ k = 1) ∧
      HasSum (fun m : Fin d →₀ ℕ => f m * ∏ i : Fin d, (ζ i - 1) ^ m i) 0} * p ^ k ≤ N * p ^ (k * d) := by
  have hp := hpF.out
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, fun k => ?_⟩
    have h : {ζ : Fin 0 → ℂ_[p] | (∀ i : Fin 0, ζ i ^ p ^ k = 1) ∧
        HasSum (fun m : Fin 0 →₀ ℕ => f m * ∏ i : Fin 0, (ζ i - 1) ^ m i) 0} = ∅ := by
      ext ζ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hs => not_hasSum_zero_of_no_variables p f m0 hf0 ζ hs
    rw [h, Set.ncard_empty]; simp
  set S : Set (Fin d → ℕ) := {m | ‖f (Finsupp.equivFunOnFinite.symm m)‖ = ‖f m0‖} with hS
  have hSne : S.Nonempty := ⟨⇑m0, by simp [S]⟩
  obtain ⟨msf, hmsS, e, hWf, hi0⟩ := exists_prime_pow_weights_unique_min p hp.one_lt d S hSne
  obtain ⟨i0, he0⟩ := hi0 (by omega)
  set ms : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm msf with hmsdef
  have hmsv : ∀ i : Fin d, ms i = msf i := fun i => by simp [ms]
  have hms : ‖f ms‖ = ‖f m0‖ := hmsS
  have hf0' : f ms ≠ 0 := by
    intro h; rw [h, norm_zero] at hms; exact hf0 (norm_eq_zero.mp hms.symm)
  have hfle' : ∀ m : Fin d →₀ ℕ, ‖f m‖ ≤ ‖f ms‖ := fun m => hms ▸ hfle m
  have hW : ∀ m : Fin d →₀ ℕ, ‖f m‖ = ‖f ms‖ → m ≠ ms →
      ∑ i : Fin d, p ^ e i * ms i < ∑ i : Fin d, p ^ e i * m i := by
    intro m hm hne
    have h1 : (⇑m : Fin d → ℕ) ∈ S := by simp [S, hm, hms]
    have h2 : (⇑m : Fin d → ℕ) ≠ msf := by
      intro h; apply hne; rw [hmsdef, ← h]; simp
    have := hWf (⇑m) h1 h2
    simp only [hmsv]; exact this
  refine ⟨∑ i : Fin d, p ^ e i * ms i, fun k => ?_⟩
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  set R := nthRootsFinset (p ^ k) (1 : ℂ_[p]) with hR
  have memR : ∀ x : ℂ_[p], x ∈ R ↔ x ^ p ^ k = 1 := fun x => mem_nthRootsFinset hpk 1
  obtain ⟨r, hr, hpr, hRr⟩ := fin_max R (fun x : ℂ_[p] => ‖x - 1‖) ‖(p : ℂ_[p])‖ (norm_prime_complexPadic_lt_one p)
    (fun x hx => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₉ p hp (norm_prime_complexPadic_lt_one p) k x ((memR x).mp hx))
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hpr
  set N := ∑ i : Fin d, p ^ e i * ms i with hN
  set Z := {ζ : Fin d → ℂ_[p] | (∀ i : Fin d, ζ i ^ p ^ k = 1) ∧
      HasSum (fun m : Fin d →₀ ℕ => f m * ∏ i : Fin d, (ζ i - 1) ^ m i) 0} with hZ
  set Zf := (Fintype.piFinset fun _ : Fin d => R).filter (fun ζ : Fin d → ℂ_[p] => ζ ∈ Z) with hZf
  have hZe : Z = ↑Zf := by
    ext ζ
    constructor
    · intro h
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => (memR _).mpr (h.1 i), h⟩)
    · intro h; exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  rw [hZe, Set.ncard_coe_finset]
  have hZmem : ∀ ζ ∈ Zf, ζ ∈ Z := fun ζ h => (Finset.mem_filter.mp h).2
  have hne0 : ∀ ζ ∈ Zf, ∀ i : Fin d, ζ i ≠ 0 := by
    intro ζ h i h0
    have := (hZmem ζ h).1 i
    rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero)] at this
    exact zero_ne_one this
  set Tg := Fintype.piFinset fun i : Fin d => if i = i0 then ({1} : Finset ℂ_[p]) else R with hTg
  have hmaps : ∀ ζ ∈ Zf, (fun i : Fin d => ζ i * (ζ i0 ^ p ^ e i)⁻¹) ∈ Tg := by
    intro ζ hζ
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i = i0
    · rw [hi, if_pos rfl, Finset.mem_singleton, he0, pow_zero, pow_one, mul_inv_cancel₀ (hne0 ζ hζ _)]
    · rw [if_neg hi, memR, mul_pow, inv_pow, ← pow_mul, mul_comm (p ^ e i), pow_mul, (hZmem ζ hζ).1 i,
        (hZmem ζ hζ).1 i0, one_pow, inv_one, mul_one]
  have exists_place_above₆ : ∀ b ∈ Tg,
      (Zf.filter fun ζ : Fin d → ℂ_[p] => (fun i : Fin d => ζ i * (ζ i0 ^ p ^ e i)⁻¹) = b).card ≤ N := by
    intro b hb
    refine card_torsion_zeros_fibre_le p hp hr hr0 hpr f ms hf0' hfle' e hW i0 Zf
      (fun ζ hζ i => hRr _ ((memR _).mpr ((hZmem ζ hζ).1 i))) hne0 (fun ζ hζ => (hZmem ζ hζ).2) b ?_
    intro i
    have := Fintype.mem_piFinset.mp hb i
    by_cases hi : i = i0
    · rw [if_pos hi, Finset.mem_singleton] at this; rw [this, sub_self, norm_zero]; exact hr0
    · rw [if_neg hi] at this; exact hRr _ this
  have h1 := Finset.card_le_mul_card_image_of_maps_to hmaps N exists_place_above₆
  have h2 : Tg.card ≤ (p ^ k) ^ (d - 1) := card_piFinset_nthRoots_le_pow_pred p k d i0
  calc Zf.card * p ^ k ≤ (N * Tg.card) * p ^ k := Nat.mul_le_mul_right _ h1
    _ ≤ (N * (p ^ k) ^ (d - 1)) * p ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = N * p ^ (k * d) := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, ← pow_mul]

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros

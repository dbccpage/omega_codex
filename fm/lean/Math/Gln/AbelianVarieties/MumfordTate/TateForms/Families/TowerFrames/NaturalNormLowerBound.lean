import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.Defs

noncomputable section
namespace MumfordTateTateForms.LG

open Polynomial

theorem natCast_ne_zero_of_natLow {F : Type} [NormedField F] (hF : NatLow F) {m : ℕ} (hm : m ≠ 0) : (m : F) ≠ 0 := by
  intro h
  have h1 := hF m hm
  rw [h, norm_zero] at h1
  have : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hm)
  linarith

theorem natCast_injective_of_natLow {F : Type} [NormedField F] (hF : NatLow F) {a b : ℕ} (hab : (a : F) = (b : F)) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := natCast_ne_zero_of_natLow hF (m := b - a) (by omega)
    rw [Nat.cast_sub h.le, hab, sub_self] at this
    exact this rfl
  · have := natCast_ne_zero_of_natLow hF (m := a - b) (by omega)
    rw [Nat.cast_sub h.le, hab, sub_self] at this
    exact this rfl

theorem norm_inv_natCast_sub_le_of_natLow {F : Type} [NormedField F] (hF : NatLow F) {j k T : ℕ} (hj : j < T) (hk : k < T)
    (hjk : j ≠ k) : ‖((k : F) - (j : F))⁻¹‖ ≤ T := by
  have key : ∀ a b : ℕ, a < b → b < T → ((T : ℝ))⁻¹ ≤ ‖(b : F) - (a : F)‖ := by
    intro a b hab hb
    have h1 := hF (b - a) (by omega)
    rw [Nat.cast_sub (R := F) hab.le, Nat.cast_sub (R := ℝ) hab.le] at h1
    refine le_trans ?_ h1
    have h2 : (a : ℝ) < b := by exact_mod_cast hab
    have h3 : (b : ℝ) < T := by exact_mod_cast hb
    have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    exact inv_anti₀ (by linarith) (by linarith)
  have hT : (0 : ℝ) < T := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj)
  rw [norm_inv]
  apply inv_le_of_inv_le₀ hT
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · exact key j k h hk
  · rw [← norm_neg, neg_sub]
    exact key k j h hj

theorem norm_coeff_mul_C_mul_X_sub_C_le {F : Type} [NormedField F] (q : F[X]) (B a b : ℝ) (hq : ∀ n, ‖q.coeff n‖ ≤ B)
    (a' b' : F) (ha : ‖a'‖ ≤ a) (hb : ‖b'‖ ≤ b) :
    ∀ n, ‖(q * (C a' * (X - C b'))).coeff n‖ ≤ B * (a * (1 + b)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hq 0)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have key : q * (C a' * (X - C b')) = C a' * (q * X) - C (a' * b') * q := by
    rw [C_mul]; ring
  intro n
  rw [key, coeff_sub, coeff_C_mul, coeff_C_mul]
  have h1 : ‖(q * X).coeff n‖ ≤ B := by
    cases n with
    | zero => rw [coeff_mul_X_zero, norm_zero]; exact hB
    | succ m => rw [coeff_mul_X]; exact hq m
  have e1 : ‖a'‖ * ‖(q * X).coeff n‖ ≤ a * B := mul_le_mul ha h1 (norm_nonneg _) ha0
  have e2 : ‖a'‖ * ‖b'‖ * ‖q.coeff n‖ ≤ a * b * B :=
    mul_le_mul (mul_le_mul ha hb (norm_nonneg _) ha0) (hq n) (norm_nonneg _) (mul_nonneg ha0 hb0)
  have e3 : ‖a' * (q * X).coeff n - a' * b' * q.coeff n‖ ≤
      ‖a'‖ * ‖(q * X).coeff n‖ + ‖a'‖ * ‖b'‖ * ‖q.coeff n‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul]
  have e4 : a * B + a * b * B = B * (a * (1 + b)) := by ring
  linarith

theorem norm_coeff_prod_C_mul_X_sub_C_le {F : Type} [NormedField F] (a b : ℕ → F) (A Bd : ℝ) (s : Finset ℕ) :
    (∀ j ∈ s, ‖a j‖ ≤ A) → (∀ j ∈ s, ‖b j‖ ≤ Bd) →
      ∀ n, ‖(∏ j ∈ s, C (a j) * (X - C (b j))).coeff n‖ ≤ (A * (1 + Bd)) ^ s.card := by
  refine Finset.induction_on s ?_ ?_
  · intro _ _ n
    rw [Finset.prod_empty, coeff_one, Finset.card_empty, pow_zero]
    split_ifs <;> simp
  · intro j s hj ih ha hb n
    rw [Finset.prod_insert hj, mul_comm, Finset.card_insert_of_notMem hj, pow_succ]
    exact norm_coeff_mul_C_mul_X_sub_C_le _ _ _ _
      (ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) (fun k hk => hb k (Finset.mem_insert_of_mem hk)))
      _ _ (ha j (Finset.mem_insert_self _ _)) (hb j (Finset.mem_insert_self _ _)) n

theorem ncard_small_polynomial_values_lt {F : Type} [NormedField F] (hF : NatLow F) (d T : ℕ) (w : Fin d → F) (c : ℝ) (hw : ∃ i, c ≤ ‖w i‖) :
    Set.ncard {t : ℕ | t < T ∧ ‖∑ i : Fin d, (t : F) ^ (i : ℕ) * w i‖ < c / (d * (T + 1) ^ (2 * d))} < d := by
  classical
  obtain ⟨i₀, hi₀⟩ := hw
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  by_contra hcon
  push_neg at hcon
  obtain ⟨u, hu, hucard⟩ := Set.exists_subset_card_eq hcon
  have hfin : u.Finite := (Set.finite_lt_nat T).subset (fun t ht => (hu ht).1)
  have hs : hfin.toFinset.card = d := by rw [← Set.ncard_eq_toFinset_card u hfin]; exact hucard
  have hbad : ∀ k ∈ hfin.toFinset, k < T ∧
      ‖∑ i : Fin d, (k : F) ^ (i : ℕ) * w i‖ < c / (d * (T + 1) ^ (2 * d)) :=
    fun k hk => hu (hfin.mem_toFinset.1 hk)
  have hne : hfin.toFinset.Nonempty := Finset.card_pos.1 (by rw [hs]; exact hd)
  obtain ⟨k₀, hk₀⟩ := hne
  have hε : 0 < c / (d * (T + 1) ^ (2 * d)) := lt_of_le_of_lt (norm_nonneg _) (hbad k₀ hk₀).2
  have hD : (0 : ℝ) < d * (T + 1) ^ (2 * d) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  let f : F[X] := ∑ i : Fin d, C (w i) * X ^ (i : ℕ)
  have hdeg : f.degree < (hfin.toFinset.card : WithBot ℕ) := by rw [hs]; exact degree_sum_fin_lt w
  have hinj : Set.InjOn (fun t : ℕ => (t : F)) (hfin.toFinset : Set ℕ) :=
    fun a _ b _ hab => natCast_injective_of_natLow hF hab
  have hf := Lagrange.eq_interpolate hinj hdeg
  have heval : ∀ x : F, f.eval x = ∑ i : Fin d, x ^ (i : ℕ) * w i := by
    intro x
    simp only [f, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcoef : f.coeff (i₀ : ℕ) = w i₀ := by
    simp only [f, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw0 : w i₀ = ∑ k ∈ hfin.toFinset,
      f.eval (k : F) * (Lagrange.basis hfin.toFinset (fun t : ℕ => (t : F)) k).coeff (i₀ : ℕ) := by
    have := congrArg (fun p : F[X] => p.coeff (i₀ : ℕ)) hf
    simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul] at this
    rw [← hcoef]
    exact this
  set M : ℝ := ((T : ℝ) + 1) ^ (2 * (d - 1)) with hMdef
  have hMpos : 0 < M := by positivity
  have hbasis : ∀ k ∈ hfin.toFinset, ∀ n,
      ‖(Lagrange.basis hfin.toFinset (fun t : ℕ => (t : F)) k).coeff n‖ ≤ M := by
    intro k hk n
    have h1 := norm_coeff_prod_C_mul_X_sub_C_le (fun j => ((k : F) - j)⁻¹) (fun j => (j : F)) T T (hfin.toFinset.erase k)
      (fun j hj => norm_inv_natCast_sub_le_of_natLow hF (hbad j (Finset.mem_of_mem_erase hj)).1 (hbad k hk).1
        (Finset.ne_of_mem_erase hj))
      (fun j hj => by
        have := Nat.norm_cast_le (α := F) j
        rw [norm_one, mul_one] at this
        exact this.trans (by exact_mod_cast (hbad j (Finset.mem_of_mem_erase hj)).1.le)) n
    refine le_trans h1 ?_
    rw [Finset.card_erase_of_mem hk, hs, hMdef, pow_mul]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hlt : ‖w i₀‖ < c := by
    rw [hw0]
    calc ‖∑ k ∈ hfin.toFinset, f.eval (k : F) *
          (Lagrange.basis hfin.toFinset (fun t : ℕ => (t : F)) k).coeff (i₀ : ℕ)‖
        ≤ ∑ k ∈ hfin.toFinset, ‖f.eval (k : F) *
          (Lagrange.basis hfin.toFinset (fun t : ℕ => (t : F)) k).coeff (i₀ : ℕ)‖ := norm_sum_le _ _
      _ < ∑ k ∈ hfin.toFinset, c / (d * (T + 1) ^ (2 * d)) * M := by
          apply Finset.sum_lt_sum_of_nonempty ⟨k₀, hk₀⟩
          intro k hk
          rw [norm_mul]
          calc ‖f.eval (k : F)‖ * ‖(Lagrange.basis hfin.toFinset (fun t : ℕ => (t : F)) k).coeff (i₀ : ℕ)‖
              ≤ ‖f.eval (k : F)‖ * M := mul_le_mul_of_nonneg_left (hbasis k hk _) (norm_nonneg _)
            _ < c / (d * (T + 1) ^ (2 * d)) * M :=
                mul_lt_mul_of_pos_right (by rw [heval]; exact (hbad k hk).2) hMpos
      _ = d * (c / (d * (T + 1) ^ (2 * d))) * M := by
          rw [Finset.sum_const, hs, nsmul_eq_mul]; ring
      _ ≤ d * (c / (d * (T + 1) ^ (2 * d))) * ((T : ℝ) + 1) ^ (2 * d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hMdef]
          exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]) (by omega)
      _ = c := by
          have : (d * (T + 1) ^ (2 * d) : ℝ) ≠ 0 := hD.ne'
          field_simp
  linarith

theorem rootLow {R F : Type} [CommRing R] [NormedField F] (φ : R →+* F) (P : Polynomial R) (hP : P.Monic) :
    ∃ c > (0 : ℝ), ∀ x, P.eval₂ φ x = 0 → x ≠ 0 → c ≤ ‖x‖ := by
  classical
  have hne : P.map φ ≠ 0 := (hP.map φ).ne_zero
  let S : Finset ℝ := insert 1 (((P.map φ).roots.toFinset.filter (· ≠ 0)).image (‖·‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ y ∈ S, 0 < y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]; exact one_pos
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact norm_pos_iff.2 (Finset.mem_filter.1 hx).2
  refine ⟨S.min' hSne, hpos _ (Finset.min'_mem _ _), ?_⟩
  intro x hx hx0
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.2
  refine ⟨x, Finset.mem_filter.2 ⟨?_, hx0⟩, rfl⟩
  rw [Multiset.mem_toFinset, mem_roots hne]
  show (P.map φ).eval x = 0
  rw [eval_map]
  exact hx

theorem unitLow {F : Type} [NormedField F] (hF : NatLow F) {N : ℕ} (hN : N ≠ 0) {η : F} (h : η ^ N = 1) (h1 : η ≠ 1) :
    ‖η‖ = 1 ∧ ((N : ℝ) ^ 3)⁻¹ ≤ ‖1 - η‖ := by
  have hn : ‖η‖ = 1 := by
    have : ‖η‖ ^ N = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have hgeom : ∑ j ∈ Finset.range N, η ^ j = 0 := by
    rw [geom_sum_eq h1, h, sub_self, zero_div]
  have hNsum : (N : F) = ∑ j ∈ Finset.range N, (1 - η ^ j) := by
    rw [Finset.sum_sub_distrib, hgeom, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hj : ∀ j : ℕ, ‖1 - η ^ j‖ ≤ j * ‖1 - η‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : 1 - η ^ (j + 1) = (1 - η ^ j) + η ^ j * (1 - η) := by ring
      rw [e]
      have e2 : ‖η ^ j * (1 - η)‖ = ‖1 - η‖ := by rw [norm_mul, norm_pow, hn, one_pow, one_mul]
      have e3 := norm_add_le (1 - η ^ j) (η ^ j * (1 - η))
      push_cast
      linarith
  have hx0 := norm_nonneg (1 - η)
  have hbound : ‖(N : F)‖ ≤ (N : ℝ) * ((N : ℝ) * ‖1 - η‖) := by
    rw [hNsum]
    calc ‖∑ j ∈ Finset.range N, (1 - η ^ j)‖ ≤ ∑ j ∈ Finset.range N, ‖1 - η ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (N : ℝ) * ‖1 - η‖ := by
          apply Finset.sum_le_sum
          intro j hjN
          have : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hjN).le
          exact (hj j).trans (mul_le_mul_of_nonneg_right this hx0)
      _ = (N : ℝ) * ((N : ℝ) * ‖1 - η‖) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlow := hF N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine ⟨hn, ?_⟩
  have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 * ‖1 - η‖ := by
    have := mul_le_mul_of_nonneg_left (hlow.trans hbound) hNpos.le
    rw [mul_inv_cancel₀ hNpos.ne'] at this
    have e : (N : ℝ) * ((N : ℝ) * ((N : ℝ) * ‖1 - η‖)) = (N : ℝ) ^ 3 * ‖1 - η‖ := by ring
    linarith
  have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  calc ((N : ℝ) ^ 3)⁻¹ = ((N : ℝ) ^ 3)⁻¹ * 1 := (mul_one _).symm
    _ ≤ ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * ‖1 - η‖) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN3.le)
    _ = ‖1 - η‖ := inv_mul_cancel_left₀ hN3.ne' _

theorem natLow_complex : NatLow ℂ := by
  intro m hm
  rw [Complex.norm_natCast]
  have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  exact (inv_le_one_of_one_le₀ this).trans this

theorem natLow_padic (p : ℕ) [Fact p.Prime] : NatLow ℂ_[p] := by
  intro m hm
  have e := PadicComplex.norm_extends' (p := p) (m : ℚ_[p])
  have e' : ‖(m : ℂ_[p])‖ = ‖(m : ℚ_[p])‖ := by
    rw [← e]; congr 1; simp
  rw [e', Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hm), Padic.valuation_natCast, zpow_neg,
    zpow_natCast]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply inv_anti₀ (pow_pos hp _)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pow_padicValNat_dvd

end MumfordTateTateForms.LG

import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.JacobianAndShift

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
variable {A κ v : Type} [CommRing A] [Fintype κ] {n g : ℕ} {X : Dat A n g κ} {γ : v → A} {O : Set A}
variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ} {π : A →+* Y.A}

theorem norm_coeff_le_of_approx_mem_chartRing (h : Y.Ok) (m : ℕ) : ∀ (a : Fin g → Y.A) (e : Y.A), (∀ k, a k ∈ Y.X.L) → ‖e‖ ≤ 1 →
    (∀ i, ∃ b ∈ Y.X.B {i}, ‖e + ∑ k, a k * Y.X.ph i k - b‖ ≤ qi q ^ m) → (∀ k, ‖a k‖ ≤ qi q ^ m) ∧ ∃ c ∈ Y.X.L, ‖e - c‖ ≤ qi q ^ m := by
  induction m with
  | zero => exact fun a e ha he _ => ⟨fun k => ynL h (ha k), 0, zero_mem _, by simpa⟩
  | succ m ih =>
    intro a e ha he hb
    obtain ⟨h1, c, h2, h3⟩ := h.tf (fun k => ⟨a k, ha k⟩) e he fun i => (hb i).imp fun b x =>
      ⟨x.1, x.2.trans_lt (pow_lt_one₀ qi0.le qi1 m.succ_ne_zero)⟩
    replace h1 : ∀ k, ‖a k‖ ≤ qi q ^ 1 := fun k => (norm_le_inv_prime_of_lt_one h (h1 k)).trans_eq (pow_one _).symm
    replace h3 := (norm_le_inv_prime_of_lt_one h h3).trans_eq (pow_one _).symm
    choose a' a1 a2 using fun k => exists_eq_prime_pow_mul_of_norm_le₃ 1 (h1 k)
    obtain ⟨e', e1, e2⟩ := exists_eq_prime_pow_mul_of_norm_le₃ 1 h3
    have hq : ∀ x : Y.A, ‖(q : Y.A) ^ 1 * x‖ ≤ qi q ^ (m + 1) ↔ ‖x‖ ≤ qi q ^ m := fun x => by
      rw [norm_prime_pow_mul₃, pow_one, pow_succ', mul_le_mul_iff_right₀ qi0]
    obtain ⟨h4, c', h5, h6⟩ := ih a' e' (fun k => mem_of_prime_pow_mul_mem_of_saturated h h.sat.1 1 (a1 k) (a2 k ▸ ha k)) e1 fun i => by
      obtain ⟨b, b1, b2⟩ := hb i
      obtain ⟨b', b3, b4⟩ := exists_eq_prime_pow_mul_of_norm_le₃ 1 (x := b - c) (by
        convert ultrametric_norm_sub_le₁₀ (ultrametric_norm_add_le₁₁ h3 (ultrametric_norm_sum_le₉ Finset.univ _ (qp0 1) fun k _ => norm_mul_le_of_right_le_one (h1 k) (norm_phi_le_one h i k))) (b2.trans (inv_prime_pow_antitone (by omega))) using 2
        ring)
      refine ⟨b', mem_of_prime_pow_mul_mem_of_saturated h (saturated_chartRing_singleton h i) 1 b3 (b4 ▸ sub_mem b1 (baseRing_le_chartRing₂ h _ h2)), (hq _).1 ?_⟩
      convert b2 using 2
      simp only [mul_sub, mul_add, Finset.mul_sum, ← mul_assoc, ← a2, ← e2, ← b4]
      ring
    refine ⟨fun k => a2 k ▸ (hq _).2 (h4 k), c + q ^ 1 * c', add_mem h2 (mul_mem (pow_mem (natCast_mem _ _) _) h5), ?_⟩
    rw [← sub_sub, e2, ← mul_sub]
    exact (hq _).2 h6

theorem degm (h : CompletionMapConditions X γ O Y π) {m c C D : ℕ} {b} (K : StructureDegreeBounds X γ O m c b) {F : κ → Amb.Hm Y Y} {T f} (hN : Amb.Nor F T f)
    (h1 : ∀ D x, (∀ i, x ∈ (h.lv m {i}).S D) → x ∈ (h.lv m ∅).S (D + C))
    (h3 : ∀ x : κ → Y.A, (∀ i j, x i - x j ∈ (h.lv m {i, j}).S D) → ∃ (a : Fin g → Y.A) (e : Y.A), (∀ k, a k ∈ (h.lv m ∅).S (D + C)) ∧
      ∀ i, x i - e - ∑ k, a k * Y.X.ph i k ∈ (h.lv m {i}).S (D + C))
    (hU : ∀ i, (∀ M, Amb.Jac (F i) M → ∀ s t, M s t ∈ (h.lv m {i}).S D) ∧ ∀ j t, Amb.Sh (F i) (F j) t → ∀ s, t s ∈ (h.lv m {i, j}).S D)
    (s t) : T s t ∈ (h.lv m ∅).S (D + C + c + C) := by
  obtain ⟨a, e, a1, a2⟩ := h3 (fun i => f i s) fun i j => by
    simpa using neg_mem ((hU i).2 j _ ((hN.1.2 i).2.2 j) s)
  choose a' a3 a4 using fun k => CompletionMapConditions.exists_approx_mem_baseRing (a1 k)
  have a5 : ∀ i, ‖∑ k, a k * Y.X.ph i k - ∑ k, a' k * Y.X.ph i k‖ ≤ qi q ^ m := fun i => by
    rw [← Finset.sum_sub_distrib]
    exact ultrametric_norm_sum_le₉ _ _ (qp0 m) fun k _ => by rw [← sub_mul]; exact norm_mul_le_of_right_le_one (a4 k) (norm_phi_le_one h.ok i k)
  have a6 : ∀ k, a' k ∈ (h.lv m ∅).S (D + C) := fun k => Lev.near (a1 k) (by rw [norm_sub_rev]; exact a4 k)
  replace a2 : ∀ i, f i s - e - ∑ k, a' k * Y.X.ph i k ∈ (h.lv m {i}).S (D + C) := fun i =>
    Lev.near (a2 i) (by rw [sub_sub_sub_cancel_left]; exact a5 i)
  obtain ⟨o⟩ := h.fx.rules.coc.1
  obtain ⟨b1, c0, b2, b3⟩ := norm_coeff_le_of_approx_mem_chartRing h.ok m (fun k => a' k - T s (wi k)) e (fun k => sub_mem (a3 k) (hN.1.1 _ _)) (by
    convert ultrametric_norm_sub_le₁₀ (ultrametric_norm_sub_le₁₀ ((norm_le_pi_norm _ s).trans (hN.2.2 o).1.1) (Lev.nrm (a2 o)))
      (ultrametric_norm_sum_le₉ Finset.univ _ zero_le_one fun k _ => nml (Lev.nrm (a6 k)) (norm_phi_le_one h.ok o k)) using 2
    ring) fun i => by
    obtain ⟨p, p1, p2⟩ := CompletionMapConditions.exists_approx_mem_chartRing (a2 i)
    refine ⟨_, sub_mem ((hN.2.2 i).2 s) p1, ?_⟩
    rw [← norm_neg]
    convert p2 using 2
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  refine fcases (fun t => T s t ∈ _) (fun l => h1 _ _ fun i => ?_)
    (fun l => Lev.near (Lev.up (a6 l) (by omega)) (by rw [norm_sub_rev]; exact b1 l)) t
  have d0 := h.ok.rules.1.base.1 (zi l)
  have d1 : Y.X.d (zi l) e ∈ (h.lv m {i}).S (D + C + c) := Lev.small (by
    rw [← sub_zero (Y.X.d _ e), ← d0 c0 b2, ← map_sub]; exact ((h.ok.bd _).1 _).trans b3)
  have d2 : Y.X.d (zi l) (∑ k, a' k * Y.X.ph i k) ∈ (h.lv m {i}).S (D + C + c) := by
    rw [map_sum]
    refine sum_mem fun k _ => ?_
    rw [Derivation.leibniz, d0 _ (a3 k), smul_zero, add_zero, ← h.ph, ← h.d]
    exact Lev.mul (CompletionMapConditions.sub (a6 k) (by simp) le_rfl) (CompletionMapConditions.mapπ (K.dp i _ k))
  have d3 := sub_mem (Lev.up ((hU i).1 _ (hN.1.2 i).2.1 s (zi l)) (by omega)) (add_mem (add_mem (CompletionMapConditions.der (K.du i) (zi l) (a2 i)) d2) d1)
  simpa [Amb.dM] using d3

end MumfordTateTateForms.LG.LevelRing.T

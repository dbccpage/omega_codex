import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.WideningPowers
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.WidthIndependence

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

namespace Theory
variable {I : Index} {X : Primes} (T : Theory I X) {D : Div I X} {Q R m w u₀ G : I.K}

theorem gap_le_of_kills {s : PrimeSet I} {δ b t ε ε' e e' : I.K} {A K₀ : T.gen.Noise (int I)} {K : I.N → T.gen.Noise (int I)} {k : I.N}
    (hK : Internal K) (sub : ∀ i, K i ≤ T.gen.β w) (le : A ≤ T.gen.β w) (hb : b ≤ t) (sA : T.Stable A w t ε') (sK : ∀ i < k, T.Stable (K i) w t ε)
    (tA : T.Ht (δ + s.logCard) A 0) (t₀ : T.Ht (δ + s.logCard) K₀ 0) (tK : ∀ i < k, T.Ht (δ + s.logCard) (K i) 0)
    (kill : ∀ᶠ p in s.family.ae, ∃ N : I.Z, N.size ≤ b ∧ (T.marking₂ p none δ).gap (N • T.loc.β (w - b)) (T.hat K₀) ≤ e ∧
      (k.sum fun i => (T.marking₂ p none δ).gap (T.loc.β w) (N • T.loc.β (w - b) ⊔ T.hat (K i)) + ε) ≤ e') :
    T.rk.gap A (A ⊓ (T.gen.β w).iInf k K ⊔ K₀) ≤
      T.rk.gap (T.gen.β w) (T.gen.β (w - b) ⊔ A ⊓ (T.gen.β w).iInf k K) + e' + ε' + e := by
  have tB := (Pretheory.Typical.β (s := s) (δ := δ) w).iInf tK
  set B := (T.gen.β w).iInf k K
  set A' := T.gen.β (w - b) ⊓ A
  have tA' : T.Ht (δ + s.logCard) A' 0 := by simpa using (T.ht_β _ (w - b)).inf tA
  obtain ⟨p, ⟨N, hN, zero, unit⟩, s₁, s₂⟩ :=
    (kill.and ((s.family.ae_iff.2 (tA'.typical.sup tB).same).and <| (s.family.ae_iff.2 tB.same).and
      (s.family.ae_iff.2 (tA.typical.inf t₀.typical).same))).exists
  replace s₁ := s₁ none δ le_rfl
  have s₃ := s₂.2 none δ le_rfl
  replace s₂ := s₂.1 none δ le_rfl
  set r := T.marking₂ p none δ
  set B' := (T.loc.β w).iInf k fun j => T.hat (K j)
  have narrow : T.hat A' ≤ T.loc.β (w - b) := T.hat_le_β inf_le_left
  have bw : w - b ≤ w := by linarith [N.size_nonneg]
  have act {Y ε} (h : T.Stable Y w t ε) : r.gap (N • T.hat (T.gen.β (w - b) ⊓ Y)) (T.hat Y) ≤ ε :=
    T.hat_smul _ N ▸ (T.gap_hat_le ..).trans (h N b hN hb)
  have ker (i) (hi : i < k) : r.gap ((T.loc.β (w - b)).pull (N • .id _) (T.hat (K i))) (T.hat (K i)) ≤
      r.gap (T.loc.β w) (N • T.loc.β (w - b) ⊔ T.hat (K i)) + ε := by
    set Y := T.gen.β (w - b) ⊓ K i
    have a := act (sK i hi)
    rw [Noise.smul_def, r.gap_map_eq, T.dim_hat] at a
    have c := r.gap_sup (T.loc.β w) (N • T.loc.β (w - b)) (T.hat (K i))
    rw [sup_eq_left.2 (smul_β_le (by linarith))] at c
    have d := r.gap_map_eq (T.loc.β (w - b)) (T.hat (K i)) (N • .id _)
    have f : T.rk.gap (T.gen.β (w - b)) (K i) ≤ r.gap (T.loc.β w) (T.hat (K i)) :=
      (T.rk.gap_mono (β_mono bw) le_rfl).trans (T.gap_β_hat _ _ _ (sub i)).ge
    have g : (T.hat Y).pull (N • .id _) (T.hat (K i)) ≤ (T.loc.β (w - b)).pull (N • .id _) (T.hat (K i)) ⊓ T.hat (K i) :=
      le_inf (Noise.pull_mono (T.hat_le_β inf_le_left) le_rfl) (Noise.pull_le.trans (T.hat_mono inf_le_right))
    rw [T.rk.gap_eq, T.rk.dim_β_eq_max] at f
    rw [r.dim_β_eq_max, ← Noise.smul_def] at d
    rw [r.gap_eq (Noise.pull ..)]
    linarith [r.mono g]
  have h₁ : T.rk.gap A' B = r.gap (T.hat A') B' := by rw [Rank.gap, Rank.gap, ← s₁.dim_eq, ← s₂.dim_eq, T.dim_hat, T.dim_hat]
  have h₂ : r.gap (T.hat A') B' ≤ r.gap (N • T.hat A') B' + e' := by
    refine (r.gap_triangle _ ((T.hat A').pull (N • .id _) B') _).trans (add_le_add ?_ ((r.gap_iInf_le k _ _ _).trans ?_))
    · rw [Noise.smul_def, r.gap_map_eq, r.gap_of_ge Noise.pull_le]
    · rw [r.gap_of_le (Noise.pull_le.trans (narrow.trans (β_mono bw))), zero_add]
      exact (k.sum_mono fun i hi => (r.gap_mono (Noise.pull_mono narrow (Noise.iInf_le (fun j => T.hat (K j)) hi)) le_rfl).trans
        (ker i hi)).trans unit
  have h₃ : r.gap (N • T.hat A') B' ≤ ε' + e + T.rk.gap (A ⊓ K₀) B :=
    (r.gap_triangle _ (T.hat A ⊓ T.hat K₀) _).trans <| add_le_add
      ((r.gap_inf_le ..).trans (add_le_add (act sA) ((r.gap_mono (Noise.smul_mono narrow) le_rfl).trans zero)))
      ((s₃.gap_eq s₂).ge.trans (T.gap_hat_le ..))
  have split {Y} (h : Y ≤ A) : T.rk.gap A (A ⊓ B) = T.rk.gap A (Y ⊔ A ⊓ B) + T.rk.gap Y B := by
    have := T.rk.gap_sup A Y (A ⊓ B)
    rwa [sup_eq_left.2 h, T.rk.gap_inf Y, T.rk.gap_of_le h, inf_eq_left.2 h, zero_add] at this
  have h₄ : T.rk.gap A (A' ⊔ A ⊓ B) ≤ T.rk.gap (T.gen.β w) (T.gen.β (w - b) ⊔ A ⊓ B) := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ inf_le_left, inf_comm, T.rk.gap_inf, Rank.gap_self, zero_add, sup_comm]
    exact T.rk.gap_mono (inf_le_left.trans le) le_rfl
  have h₅ : T.rk.gap A (A ⊓ B ⊔ K₀) ≤ T.rk.gap A (A ⊓ K₀ ⊔ A ⊓ B) :=
    T.rk.gap_mono le_rfl (sup_le (inf_le_right.trans le_sup_right) le_sup_left)
  linarith [split (Y := A') inf_le_right, split (Y := A ⊓ K₀) inf_le_left]

theorem independent (h : D.Within Q) (few : D.s.IsSparsePrimeSet) (hU : I.logU ≤ Q) (hR : R.Large) (hRQ : R ≤ Q) (hw : Q ^ 100 ≤ w)
    (many : w.log ≤ 4 * D.s.logCard) (hu : u₀ ∈ Set.Icc R⁻¹ 1) (hμ : ∀ ξ, T.corank D.B (w / 2) ξ u₀ ≤ R) (hm : D.Below m) :
    ∃ u ∈ Set.Icc u₀ (u₀ + 2 * R⁻¹), ∀ (G η : I.K) (k j : I.N) (a : I.N → I.K), 0 ≤ G → 0 < η → k ≤ j → j.val ≤ Q → Internal a →
      (∀ i < k, 0 < a i ∧ i.val * G + m.log + D.s.logCard - w.log ≤ j.val * G + (a i).log) →
      ∀ Z ≤ T.gen.β w, (∀ i < j, k ≤ i → Z ≤ T.piece D.B w (i.val * G) u) →
        T.rk.gap Z (((T.gen.β w).iInf j fun i => T.piece D.B w (i.val * G) u) ⊔ T.piece D.B w (j.val * G) u) ≤
          1 / Q ^ 3 + η * R ^ 4 + 2 * R ^ 10 / η ^ 2 * k.sum a := by
  have hQ := hR.mono hRQ
  have := hQ.pos
  have := hR.pos
  have := hm.pos
  have w_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have inv : Q⁻¹ ≤ R⁻¹ := by gcongr
  have inv_pos : 0 < Q⁻¹ := by positivity
  have wide {n} (lt : n < 100) : Q ^ n ≤ w / 6 := by have := hQ.mul_pow_le 6 lt; push_cast at this; linarith
  have sixth : Q ≤ w / 6 := by simpa using wide (n := 1) (by norm_num)
  obtain ⟨u, ⟨lo, hi⟩, st⟩ := T.exists_stable (u₀ := u₀ + R⁻¹) hQ h.below hw many (by linarith [hu.1])
  refine ⟨u, ⟨by linarith, by linarith⟩, fun G η k j a hG hη hk hj ha far Z hZ near => ?_⟩
  have hu' : Q⁻¹ ≤ u := by linarith [hu.1]
  have u_pos := inv_pos.trans_le hu'
  let K (i : I.N) := T.piece D.B w (i.val * G) u
  have hK : Internal K := by unfold K; fun_prop
  obtain ⟨n, hn⟩ := exists_add_of_le hk
  let A := (T.gen.β w).iInf n fun i => K (k + i)
  have hull : A ⊓ (T.gen.β w).iInf k K = (T.gen.β w).iInf j K := by
    ext x
    rw [Noise.mem_inf, Noise.mem_iInf, Noise.mem_iInf, Noise.mem_iInf, hn]
    refine ⟨fun h => ⟨h.1.1, fun i hi => ?_⟩, fun h => ⟨⟨h.1, fun i hi => h.2 _ (by simpa)⟩, h.1, fun i hi => h.2 _ (hi.trans_le le_self_add)⟩⟩
    obtain lt | le := lt_or_ge i k
    · exact h.2.2 i lt
    · obtain ⟨i, rfl⟩ := exists_add_of_le le
      exact h.1.2 i (by simpa using hi)
  have hb : R ^ 4 * Q ≤ Q ^ 5 := by rw [pow_succ Q]; gcongr
  have b₀ : 0 ≤ R ^ 4 * Q := by positivity
  have b₁ := hb.trans (wide (by norm_num))
  let δ := j.val * G + (η ^ 2 * Q / (R ^ 5 * m)).log - D.s.logCard
  have ht {i} (le : i ≤ j) : T.Ht (δ + (PrimeSet.window Q).logCard) (K i) 0 := (T.ht_piece D.B w _ u).vanish' fun c _ => by
    have a := c.mul_log_le_logU 6
    have b := (η ^ 2 * Q / (R ^ 5 * m)).mul_log_le_logU 6
    have d := D.s.few_iff_mul_logCard_le.1 few 6
    push_cast at a b d
    linarith [PrimeSet.half_le_logCard hQ, le_abs_self c.log, neg_abs_le (η ^ 2 * Q / (R ^ 5 * m)).log,
      mul_le_mul_of_nonneg_right (N.val_mono le) hG, (rfl : δ = _ - _)]
  have small {i} (le : i ≤ j) : i.val * (1 / Q ^ 10) ≤ 1 / Q ^ 5 :=
    (mul_le_mul_of_nonneg_right ((N.val_mono le).trans hj) (by positivity)).trans <|
      le_trans (le_of_eq (by push_cast; ring)) (hQ.div_pow_le 1 (by norm_num : 1 + 5 < 10))
  have main := T.gap_le_of_kills (s := .window Q) (δ := δ) (b := R ^ 4 * Q) (e := η * R ^ 3 * R) (A := A) (K₀ := K j) (k := k)
    (e' := k.sum fun i => 2 * R ^ 10 / η ^ 2 * a i + 2 * (1 / Q ^ 10)) hK (fun _ => T.piece_le_β ..) Noise.iInf_le_left
    (hb.trans (pow_le_pow_right₀ hQ.one_le (by norm_num))) (.iInf n (fun _ => st _) (by fun_prop)) (fun _ _ => st _)
    (by simpa using (T.ht_β _ w).iInf (n := n) (Y := fun i => K (k + i)) (H := fun _ => 0) fun i hi => ht (by simpa [hn] using hi.le))
    (ht le_rfl) (fun i hi => ht (hi.le.trans hk)) ?kill
  case kill =>
    have one : 1 ≤ m := let ⟨p, hp⟩ := D.s.exists_mem; (h.large p hp).one_le.trans (hm p hp)
    filter_upwards [(PrimeSet.window Q).ae_notMem (PrimeSet.not_isSparsePrimeSet_window hU) few, T.ae_kills (b := R ^ 4 * Q) (w := w) hR h.large few hm hU
      (le_add_of_nonneg_of_le (Index.K.log_nonneg one) (hQ.log_le_quarter hw many (by positivity) (by linarith))) hR.pos
      ⟨by linarith [hu.1], hu.2⟩ hμ (le_of_eq (by ring)) (by linarith) (by linarith) lo hη (j.val * G)] with p hp ⟨N, hN, zero⟩
    refine ⟨N, hN.size_le, zero δ le_rfl, k.sum_mono fun i hi => ?_⟩
    obtain ⟨pos, far⟩ := far i hi
    have Z := T.h1_sub_le_half (w := w) (u := u) (h.below.mono (by linarith)) b₀ (by linarith)
      (((T.h1_anti D.B _ (by linarith)).trans (T.h1_le_corank D _ 0 (by linarith [hu.1]))).trans (hμ 0))
    have c := (T.bezout_at (w := w - R ^ 4 * Q) (w' := w) (ξ := i.val * G) (δ := δ) (Δ := η ^ 2 * Q / (R ^ 5 * m) * m / w / a i)
      (h.below.mono (by linarith)) hN.ne_zero (by linarith [hN.size_le]) u_pos
      (hQ.log_le_quarter hw many (by positivity) ((div_le_div_of_nonneg_left (by norm_num) inv_pos hu').trans
        (by rw [div_inv_eq_mul]; linarith))) hp (by positivity)
      (by rw [Index.K.log_div _ pos, Index.K.log_div _ w_pos, Index.K.log_mul _ hm.pos] <;> first | positivity | linarith [(rfl : δ = _ - _)])).trans
      (mul_le_mul_of_nonneg_right Z (by positivity))
    have d : 2 * (R ^ 4 * Q) * R / w * (2 / u) ≤ 1 / Q ^ 10 := calc
      _ ≤ 2 * Q ^ 5 * Q / Q ^ 100 * (2 / Q⁻¹) := by gcongr 2 * ?_ * ?_ / ?_ * (2 / ?_)
      _ ≤ _ := le_trans (le_of_eq (by rw [div_inv_eq_mul]; push_cast; ring)) (hQ.div_pow_le 4 (by norm_num : 7 + 10 < 100))
    have e : 2 * (R ^ 4 * Q) * R / w * (η ^ 2 * Q / (R ^ 5 * m) * m / w / a i)⁻¹ = 2 * R ^ 10 / η ^ 2 * a i := by field_simp
    linear_combination c + d + e
  rw [hull, k.sum_add, k.sum_const, k.sum_const_mul _] at main
  have top := (Pretheory.Stable.iInf j (fun _ => st _) hK).gap_top (q := Q ^ 8) (by linarith [wide (n := 20) (by norm_num)]) b₀ (by positivity)
    (calc _ ≤ (Q ^ 8 + Q ^ 8) * Q ^ 5 := by gcongr; exact one_le_pow₀ hQ.one_le
      _ ≤ _ := le_trans (le_of_eq (by push_cast; ring)) (hQ.mul_pow_le 2 (by norm_num : 13 < 20)))
  have rank : T.rk.gap (T.gen.β w) ((T.gen.β w).iInf j K) / Q ^ 8 ≤ 1 / Q ^ 5 := calc
    _ ≤ Q * Q ^ 2 / Q ^ 8 := by
      gcongr
      refine (T.rk.gap_iInf_le j K _ _).trans ?_
      rw [Rank.gap_self, zero_add]
      exact (j.sum_le fun i _ => (T.gap_piece ..).trans_le (T.corank_le_sq h.below (by linarith) hu' _)).trans (by gcongr)
    _ = _ := by field_simp
  refine (T.rk.gap_mono (Y' := A) (Noise.le_iInf hZ fun i hi => near _ (by simpa [hn]) le_self_add) le_rfl).trans (main.trans ?_)
  have last := hQ.div_pow_le 5 (by norm_num : 0 + 3 < 5)
  push_cast at last
  linear_combination top + rank + small le_rfl + 2 * small hk + small (i := n) (hn ▸ le_add_self) + last

theorem separated {n : I.N} (h : D.Within Q) (few : D.s.IsSparsePrimeSet) (hU : I.logU ≤ Q)
    (hn : n.val ≤ Q) (hw : Q ^ 1000 ≤ w) (many : w.log ≤ 2 * D.s.logCard) (hu : u₀ ∈ Set.Icc Q⁻¹ 1) (pos : 0 ≤ G)
    (hG : D.s.logCard - w.log + 1000 * Q.log ≤ G) : ∃ u ∈ Set.Icc u₀ (u₀ + Q⁻¹),
    (n.sum fun j => T.corank D.B w (j.val * G) u) ≤
      T.rk.gap (T.gen.β w) ((T.gen.β w).iInf n fun j => T.piece D.B w (j.val * G) u) + Q⁻¹ := by
  have hQ := I.large_logU.mono hU
  have := hQ.pos
  have sq : Q ≤ Q ^ 2 := le_self_pow₀ hQ.one_le two_ne_zero
  replace hw := (pow_le_pow_right₀ hQ.one_le (by norm_num : 200 ≤ 1000)).trans hw
  obtain ⟨u, mem, ind⟩ := T.independent (w := w) ⟨h.large, h.below.mono sq⟩ few (hU.trans sq) (hQ.mono sq) le_rfl (by rwa [← pow_mul])
    (by linarith [D.s.logCard_nonneg])
    ⟨le_trans (by gcongr) hu.1, hu.2⟩
    (T.corank_le_sq h.below (by have := hQ.mul_pow_le 2 (by norm_num : 1 < 200); push_cast at this; linarith) hu.1) h.below
  have two := hQ.div_pow_le 2 (by norm_num : 0 + 1 < 2)
  refine ⟨u, ⟨mem.1, by push_cast at two; linear_combination mem.2 + two⟩, ?_⟩
  let K (i : I.N) := T.piece D.B w (i.val * G) u
  have hK : Internal K := by unfold K; fun_prop
  have step (j) (hj : j < n) : T.corank D.B w (j.val * G) u ≤ T.rk.gap ((T.gen.β w).iInf j K) (K j) + 1 / Q ^ 2 := by
    have hj := (N.val_mono hj.le).trans hn
    have e := T.rk.gap_sup (T.gen.β w) ((T.gen.β w).iInf j K) (K j)
    rw [sup_eq_left.2 Noise.iInf_le_left, T.gap_piece] at e
    have := ind G (Q ^ 20)⁻¹ j j (fun _ => (Q ^ 99)⁻¹) pos (by positivity) le_rfl (hj.trans sq) (by fun_prop)
      (fun i hi => ⟨by positivity, by
        rw [Index.K.log_inv, Index.K.log_pow hQ.pos]
        push_cast
        linarith [mul_le_mul_of_nonneg_right (N.val_add_one_le hi) pos, Index.K.log_nonneg hQ.one_le]⟩)
      _ le_rfl fun i a b => absurd a b.not_gt
    rw [j.sum_const, inv_pow, div_inv_eq_mul] at this
    have a := hQ.div_pow_le 3 (by norm_num : 0 + 2 < 6)
    have b := hQ.div_pow_le 3 (by norm_num : 8 + 2 < 20)
    have c := hQ.div_pow_le 6 (by norm_num : 61 + 2 < 99)
    push_cast at a b c
    linear_combination e + this + (a + b + c) / 3 + 2 * Q ^ 60 / Q ^ 99 * hj
  have sum := n.sum_mono step
  rw [n.sum_add, n.sum_const] at sum
  have : n.val * (1 / Q ^ 2) ≤ Q⁻¹ := (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by field_simp)
  rw [T.rk.gap_of_ge Noise.iInf_le_left]
  linarith [T.rk.dim_iInf n K (T.gen.β w)]

end Theory
end FiniteCoverTheory.DivisibilityMarkings

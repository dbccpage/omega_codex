import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.IndependentScales
import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Statement

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

theorem Index.N.exists_weights (j : I.N) {η : I.K} (pos : 0 < η) (le : η ≤ 1) : ∃ k ≤ j, (∀ i ≥ k, j.val + 8 * η.log ≤ i.val) ∧
    ∃ a : I.N → I.K, Internal a ∧ k.sum a ≤ 16 * η ^ 3 ∧ ∀ i < k, 0 < a i ∧ i.val ≤ j.val + (a i).log := by
  have neg := K.log_nonpos pos le
  have hk : (j.val + 8 * η.log).ceil ≤ j := K.ceil_le_iff.2 (by linarith)
  let f (i : I.N) := 16 * η ^ 3 / (j.val - i.val + 1)
  have hf : Internal f := by unfold f; fun_prop
  refine ⟨_, hk, fun _ => K.ceil_le_iff.1, fun i => f (i + 1) - f i, by fun_prop, ?_, fun i hi => ?_⟩
  · rw [N.telescope _ f]
    exact (sub_le_self _ (div_nonneg (by positivity) (by simpa using add_nonneg j.val_nonneg zero_le_one))).trans
      (div_le_self (by positivity) (by linarith [N.val_mono hk]))
  · have far := not_le.1 (mt K.ceil_le_iff.2 hi.not_ge)
    have hd : 0 < j.val - i.val := by linarith
    have e : f (i + 1) - f i = η ^ 3 / ((j.val - i.val) / 4) / ((j.val - i.val + 1) / 4) := by
      simp only [f, N.val_add, N.val_one, ← sub_sub, sub_add_cancel]
      field_simp
      ring
    simp only [e]
    refine ⟨by positivity, ?_⟩
    rw [K.log_div (by positivity) (by positivity), K.log_div (by positivity) (by positivity), K.log_pow pos]
    push_cast
    linarith [K.log_le_sub_one (a := (j.val - i.val) / 4) (by positivity), K.log_le_sub_one (a := (j.val - i.val + 1) / 4) (by positivity)]

structure MarkedPrimeParameters.Bounds (L : MarkedPrimeParameters I X) (T : Theory I X) (R : I.K) : Prop where
  large : R.Large
  le : R ^ 100 ≤ L.ℓ
  few : L.primes.logCard ≤ (R * L.w / L.P).log
  many : L.w.log ≤ 2 * L.primes.logCard
  h1 : T.h1 L.B (L.w / 8) L.P⁻¹ ≤ R

namespace MarkedPrimeParameters.Bounds
variable (L : MarkedPrimeParameters I X) {T : Theory I X} {R w w' u η : I.K} {N : I.Z}

abbrev div : Div I X := ⟨L.primes, L.good⟩

theorem ℓ_le : L.ℓ ≤ L.P := by simpa using L.mild 1
theorem large_P : L.P.Large := K.Large.mono L.large (ℓ_le L)

theorem logU_le : 4 * I.logU ≤ L.P := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (large_P L).pos.le <|
  le_trans (le_of_eq (by push_cast; ring)) ((I.large_logU.mul_pow_le (4 ^ 10) (by norm_num : 10 < 11)).trans L.logU_le)

theorem wide (n) : 1000 * L.P ^ n ≤ L.w := by
  have hP := large_P L
  have := hP.pos
  have a := (le_self_pow₀ hP.one_le three_ne_zero).trans L.wide
  have b := ((hP.mono a).of_pow (K.log_nonneg L.one_le_w)).mono (b := L.w) (by linarith [K.log_le_sub_one (one_pos.trans_le L.one_le_w)])
  exact le_trans (by rw [pow_mul]; push_cast; gcongr) (b.mul_log_pow_le 1000 (4 * n))

theorem sizes : 0 < L.ℓ ∧ 1 ≤ L.P ∧ 0 < L.w ∧ 1000 * L.P ≤ L.w ∧ 1000 * (L.ℓ * L.P) ≤ L.w :=
  have := (large_P L).one_le
  have := ℓ_le L
  ⟨K.Large.pos L.large, ‹_›, one_pos.trans_le L.one_le_w, by simpa using wide L 1, le_trans (by rw [sq]; gcongr) (wide L 2)⟩

theorem inv_le (h : R.Large) : R⁻¹ ≤ 400⁻¹ := inv_anti₀ (by norm_num) (h.ofNat_le 400)

theorem within (le : 2 * L.P ≤ w) : (div L).Within w := ⟨fun p hp => (large_P L).mono (PrimeSet.le_log (large_P L) (L.subset p hp)),
  fun p hp => by linarith [PrimeSet.log_le (large_P L) (L.subset p hp), (large_P L).one_le]⟩

variable {L}

theorem below (le : L.w / 8 ≤ w) : (div L).Below w := (within L (by obtain ⟨_, _, _, _, _⟩ := sizes L; linarith)).below
theorem level_pos (hu : L.P⁻¹ ≤ u) : 0 < u := (inv_pos.2 (large_P L).pos).trans_le hu

variable (h : L.Bounds T R)
include h

theorem loss (n) (lt : n < 100 := by norm_num) : 1000 * R ^ n ≤ L.ℓ := le_trans (mod_cast h.large.mul_pow_le 1000 lt) h.le

theorem log_le {a : I.K} : 0 < a → a ≤ 8 * L.P → a.log ≤ L.primes.logCard :=
  (large_P L).log_le_quarter (w := L.w) (by linarith [wide L 100, L.one_le_w]) (by linarith [L.primes.logCard_nonneg, h.many])

theorem log_div_le (hu : L.P⁻¹ ≤ u) : (4 / u).log ≤ (div L).s.logCard := h.log_le (div_pos four_pos (level_pos hu))
  ((div_le_div_of_nonneg_left (by norm_num) (level_pos le_rfl) hu).trans (by rw [div_inv_eq_mul]; linarith [(large_P L).pos]))

theorem h1_le (hw : L.w / 8 ≤ w) (hu : L.P⁻¹ ≤ u) : T.h1 (div L).B w u ≤ R :=
  (T.h1_anti _ w hu).trans ((T.h1_anti_width (below le_rfl) hw (level_pos le_rfl).le).trans h.h1)

theorem corank_le (hw : L.w / 8 ≤ w) (hu : 200⁻¹ ≤ u) (ξ) : T.corank (div L).B w ξ u ≤ R ^ 2 := by
  linarith [T.h1_convex (div L).B w ξ u L.P⁻¹, T.h1_nonneg (div L).B w u, h.h1_le hw le_rfl,
    mul_le_mul_of_nonneg_right (h.large.ofNat_le 400) h.large.pos.le,
    mul_le_mul_of_nonneg_right (show 400⁻¹ ≤ u - L.P⁻¹ by linarith [inv_le (large_P L)]) (T.corank_nonneg (div L).B w ξ u)]

theorem h1_sub_le (hw : L.w / 4 ≤ w) (le : w ≤ w') (hu : L.P⁻¹ ≤ u) :
    T.h1 (div L).B w u - T.h1 (div L).B w' u ≤ L.ℓ * (w' - w) / L.w / 2 := by
  obtain ⟨_, _, _, _, _⟩ := sizes L
  have a := T.h1_sub_le (below (L := L) le_rfl) (by linarith) le u
  have b := sub_nonneg.2 (T.h1_anti_width (below (L := L) (by linarith)) le (level_pos hu).le)
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show L.w / 8 ≤ w' - L.w / 8 by linarith) b,
    mul_le_mul_of_nonneg_left ((h.h1_le le_rfl hu).trans (show R ≤ L.ℓ / 16 by linarith [h.loss 1])) (sub_nonneg.2 le)]

theorem bezout (ξ) (hN : N ≠ 0) (hw : L.w / 4 ≤ w) (le : w + N.size ≤ w') (hu : L.P⁻¹ ≤ u) :
    T.rk.gap (T.gen.β w') (N • T.gen.β w ⊔ T.piece L.B w' ξ u) ≤ L.ℓ * (w' - w) / L.w * u⁻¹ :=
  have pos := level_pos hu
  (T.bezout (below (L := L) (by linarith [L.one_le_w])) hN le pos (h.log_div_le hu) ξ).trans <|
    (mul_le_mul_of_nonneg_right (h.h1_sub_le hw (le_of_add_le_of_nonneg_left le N.size_nonneg) hu) (by positivity)).trans_eq (by ring)

theorem killer (hw : L.w / 2 ≤ w) (hη : 0 < η) : ∀ᶠ p in (PrimeSet.window L.P).family.ae, ∃ N : I.Z, N ≠ 0 ∧ N.size ≤ L.ℓ * L.P ∧
    (∀ ξ, (T.marking₂ p none (ξ - I.logU)).gap (N • T.loc.β (w - L.ℓ * L.P)) (T.hat (T.piece L.B w ξ 100⁻¹)) = 0) ∧
    (T.marking₂ p none (η ^ 2 * L.P / (L.ℓ * L.w)).log).gap (N • T.loc.β (w - L.ℓ * L.P)) (T.hat (T.piece L.B w 0 100⁻¹)) ≤ L.ℓ * η := by
  obtain ⟨_, _, _, _, _⟩ := sizes L
  have := h.large.pos
  have level : 200⁻¹ + R⁻¹ < 100⁻¹ := by linarith [inv_le h.large]
  filter_upwards [T.ae_kills (L := L.P) (b := L.ℓ * L.P) (w := w) (μ := R ^ 2) (w₀ := L.w / 8) (u₀ := 200⁻¹) h.large (within L le_rfl).large
    L.few (within L le_rfl).below (by linarith [logU_le L])
    (le_add_of_nonneg_of_le (K.log_nonneg (by linarith)) (h.log_le (by positivity) (by linarith))) (by positivity) (by norm_num)
    (h.corank_le le_rfl le_rfl) (mul_le_mul_of_nonneg_right (by linarith [h.loss 5]) (by linarith)) (by linarith) (by linarith) level hη 0]
    with p ⟨N, k, deep⟩
  refine ⟨N, k.ne_zero, k.size_le, fun ξ => k.vanish (by linarith) level.le ?_,
    (deep _ ?_).trans (by linear_combination η * h.loss 5 + 999 * η * (pow_pos this 5).le)⟩
  · have a := (L.P / (R ^ 5 * (2 * L.P))).mul_log_le_logU 4
    have b := L.primes.few_iff_mul_logCard_le.1 L.few 4
    push_cast at a b ⊢
    linarith [neg_abs_le (L.P / (R ^ 5 * (2 * L.P))).log]
  · rw [zero_add, le_sub_iff_add_le]
    refine (add_le_add le_rfl h.few).trans ?_
    rw [← K.log_mul (by positivity) (by positivity)]
    refine K.log_le_log (by positivity) ?_
    field_simp
    linarith [h.loss 6]

theorem generates (hw : L.w / 2 ≤ w) : ∃ N : I.Z, N.size + L.ℓ = w ∧ T.gen.β w ≤ N • T.gen.β L.ℓ ⊔ T.piece L.B w 0 100⁻¹ := by
  obtain ⟨_, _, _, _, _⟩ := sizes L
  have := h.large.pos
  have := ℓ_le L
  obtain ⟨p, good, small⟩ := X.exists_small I
  obtain ⟨N, k⟩ := T.exists_kills (b := L.ℓ) h.large good (fun k => (small _ ((within L le_rfl).large p k)).false) (by positivity)
    (by norm_num) (h.corank_le le_rfl le_rfl)
    ((mul_le_mul_of_nonneg_left (small R h.large).le (by positivity)).trans (by linarith [h.loss 5])) (by linarith)
  obtain ⟨v, -, size, gen⟩ := k.generates (t := w - L.ℓ) (by linarith)
  exact ⟨v, by linarith, sub_sub_cancel w L.ℓ ▸ gen w 0 100⁻¹ (by linarith) (by linarith) (by linarith [inv_le h.large])⟩

theorem narrow (hw : L.w / 2 ≤ w) : T.rk.gap (T.gen.β w) (T.gen.β (L.ℓ * L.P) ⊔ T.piece L.B w 0 100⁻¹) ≤ L.P⁻¹ := by
  obtain ⟨pos, _, _, _, _⟩ := sizes L
  have typ := (Pretheory.Typical.β (L.ℓ * L.P)).sup <| Pretheory.Ht.typical (s := .window L.P) (δ := 0 - I.logU) <|
    (T.ht_piece L.B w 0 100⁻¹).vanish (by linarith [PrimeSet.half_le_logCard (large_P L), logU_le L])
  have a := h.bezout (N := 1) (w := w - L.ℓ * L.P) (w' := w) (u := 100⁻¹) 0 one_ne_zero (by linarith)
    (by rw [Z.size_one, add_zero]; exact sub_le_self _ (by positivity)) (by linarith [inv_le (large_P L)])
  have b : T.gen.β (w - L.ℓ * L.P) ≤ T.gen.β (L.ℓ * L.P) ⊔ T.piece L.B w 0 100⁻¹ := by
    rw [T.le_iff_gap, ← (Pretheory.Typical.β _).mean_gap typ none]
    refine (Family.mean_mono_ae _ (g := fun _ => 0) ((h.killer hw one_pos).mono fun p ⟨N, ne, size, k, _⟩ => ?_)).trans_eq
      (Family.mean_const ..)
    refine (Rank.gap_mono _ ((β_le_smul_sup ne (le_add_of_nonneg_right N.size_nonneg) size).trans (sup_comm ..).le) le_rfl).trans
      ((Rank.gap_sup_sup ..).trans ?_)
    rw [k, Rank.gap_self, add_zero]
  rw [one_smul] at a
  refine (T.rk.gap_mono le_rfl (sup_le b le_sup_right)).trans (a.trans ?_)
  rw [sub_sub_cancel]
  field_simp
  linarith [wide L 4, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (ℓ_le L) 2) (sq_nonneg L.P)]

theorem independent (hw : L.w ≤ w) (hw' : w ≤ 3 / 2 * L.w) : ∃ u ∈ Set.Icc (20⁻¹ : I.K) 10⁻¹, ∀ η ∈ Set.Icc L.P⁻¹ 1, ∀ j : I.N,
    j.val ≤ 2 * L.P → ∀ Z ≤ T.gen.β w, (∀ i < j, j.val + 8 * η.log ≤ i.val → Z ≤ T.piece L.B w i.val u) →
      T.rk.gap Z (((T.gen.β w).iInf j fun i => T.piece L.B w i.val u) ⊔ T.piece L.B w j.val u) ≤ L.ℓ * η := by
  obtain ⟨_, _, w_pos, _, _⟩ := sizes L
  have hP := large_P L
  have hR := h.large.pos
  have sq : 2 * L.P ≤ L.P ^ 2 := by simpa using hP.mul_pow_le 2 one_lt_two
  have R₂ := h.large.pow two_ne_zero
  have many : w.log ≤ 4 * L.primes.logCard := (K.log_le_log (by linarith) hw').trans <| by
    rw [K.log_mul (by norm_num) w_pos]
    linarith [h.log_le (a := 3 / 2) (by norm_num) (by linarith), L.primes.logCard_nonneg, h.many]
  obtain ⟨u, mem, ind⟩ := T.independent (w := w) (u₀ := 20⁻¹) (within L sq) L.few (by linarith [logU_le L]) R₂
    (by linarith [h.loss 2, ℓ_le L]) (by rw [← pow_mul]; exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans ((wide L _).trans hw))
    many ⟨by linarith [inv_le R₂], by norm_num⟩
    (h.corank_le (by linarith) (by norm_num)) (within L le_rfl).below
  refine ⟨u, ⟨mem.1, by linarith [mem.2, inv_le R₂]⟩, fun η hη j hj Y hY near => ?_⟩
  have pos := level_pos hη.1
  obtain ⟨k, hk, cut, a, ha, sum, far⟩ := j.exists_weights pos hη.2
  have := ind 1 η k j (fun i => 2 * R * a i) zero_le_one pos hk (hj.trans sq) (by fun_prop) (fun i hi => by
    obtain ⟨pos, far⟩ := far i hi
    have few := h.few
    rw [K.log_div (by positivity) hP.pos, K.log_mul hR w_pos] at few
    rw [K.log_mul (by positivity) pos, K.log_mul two_pos hR, K.log_mul two_pos hP.pos]
    exact ⟨by positivity, by linarith [K.log_le_log w_pos hw]⟩) Y hY
  simp only [mul_one] at this
  refine (this fun i hi ge => near i hi (cut i ge)).trans ?_
  have e₁ : 1 / (L.P ^ 2) ^ 3 ≤ η := le_trans (by
    rw [one_div, ← pow_mul]; exact inv_anti₀ hP.pos (le_self_pow₀ hP.one_le (by norm_num))) hη.1
  have e₂ : 2 * (R ^ 2) ^ 10 / η ^ 2 * (2 * R * k.sum a) ≤ 64 * R ^ 21 * η := calc
    _ ≤ 2 * (R ^ 2) ^ 10 / η ^ 2 * (2 * R * (16 * η ^ 3)) := by gcongr
    _ = _ := by field_simp; ring
  rw [k.sum_const_mul _]
  have e₃ : 1 + R ^ 8 + 64 * R ^ 21 ≤ L.ℓ := by linarith only [h.loss 0, h.loss 8, h.loss 21, (sizes L).1]
  linear_combination e₁ + e₂ + η * e₃

end MarkedPrimeParameters.Bounds

open MarkedPrimeParameters.Bounds in
theorem MarkedPrimeParameters.efficient (L : MarkedPrimeParameters I X) (T : Theory I X) {R : I.K} (hR : R.Large) (le : R ^ 100 ≤ L.ℓ)
    (few : L.primes.logCard ≤ (R * L.w / L.P).log) (many : L.w.log ≤ 2 * L.primes.logCard) (h : T.h1 L.B (L.w / 8) L.P⁻¹ ≤ R) :
    L.Efficient T := by
  replace h : L.Bounds T R := ⟨hR, le, few, many, h⟩
  obtain ⟨_, -, _, -⟩ := sizes L
  have nonneg {w w'} (le : w ≤ w') : 0 ≤ L.ℓ * (w' - w) / L.w := by have := sub_nonneg.2 le; positivity
  have quarter : L.w / 4 ≤ L.w / 2 := by linarith
  have eighth : L.w / 8 ≤ L.w / 2 := by linarith
  exact {
    h1_le := fun hw => (h.h1_le (eighth.trans hw.1) le_rfl).trans (by linarith [h.loss 1])
    h1_le_add := fun hw le _ hu => sub_le_iff_le_add'.1 ((h.h1_sub_le (quarter.trans hw) le hu).trans (half_le_self (nonneg le)))
    h1_anti := fun hw le _ hu => le_add_of_le_of_nonneg (T.h1_anti_width (below (eighth.trans hw)) le (level_pos hu).le) (nonneg le)
    bezout := fun ξ hN hw le _ => h.bezout ξ hN (quarter.trans hw) le
    bezout_at := fun {N w w' u p Δ} ξ hN hw le _ hu hp hΔ =>
      have pos := level_pos hu
      have le' := le_of_add_le_of_nonneg_left le N.size_nonneg
      (T.bezout_at (below (eighth.trans hw)) hN le pos (h.log_div_le hu) hp hΔ le_rfl).trans <|
        (mul_le_mul_of_nonneg_right (h.h1_sub_le (quarter.trans hw) le' hu) (by positivity)).trans
          (by linear_combination Δ⁻¹ / 2 * nonneg le')
    killer := fun hw => (Family.ae_iff _).1 <| (h.killer hw.1 one_pos).mono fun _ ⟨N, a, b, c, _⟩ => ⟨N, a, b, c⟩
    killer_deep := fun hw hη => (Family.ae_iff _).1 <| (h.killer hw.1 hη.1).mono fun _ ⟨N, a, b, _, c⟩ => ⟨N, a, b, c⟩
    generates := fun hw => h.generates hw.1
    narrow := fun hw => h.narrow hw.1
    independent := fun hw => h.independent hw.1 hw.2 }

end FiniteCoverTheory.DivisibilityMarkings

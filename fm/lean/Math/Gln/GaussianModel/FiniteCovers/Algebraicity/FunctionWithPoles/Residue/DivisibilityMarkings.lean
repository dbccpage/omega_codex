import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.SizeClasses

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Residue
open Carrier Model Index Set MarkedPrimeParameters

variable {I : Index} {X : Primes} {T : Theory I X} {L : MarkedPrimeParameters I X} {w w' ξ ξ' u u' θ : I.K}

theorem neg_logU_le_log (a : I.K) : -I.logU ≤ a.log := (abs_le.1 (by simpa using K.mul_log_le_logU a 1)).1

theorem four_mul_logU_lt (L : MarkedPrimeParameters I X) : 4 * I.logU < L.P := by
  have := (slight_logU_div (L := L)).lt_inv (.ofNat 4)
  rw [div_lt_iff₀ L.P_pos] at this
  linarith

theorem typical {A : Carrier I} {Y : T.gen.Noise A} {H} (h : T.Ht ξ Y H) (le : ξ ≤ L.P - 3 * I.logU) :
    T.Typical (.window L.P) (-I.logU) Y (T.hat Y) := by
  refine (h.vanish ?_).typical
  have := K.mul_log_le_logU L.P 2
  push_cast at this
  linarith [PrimeSet.le_logCard L.large_P, le_abs_self L.P.log, I.large_logU.ofNat_le 10]

theorem typical_zero (L : MarkedPrimeParameters I X) {A : Carrier I} {Y : T.gen.Noise A} {H} (h : T.Ht 0 Y H) :
    T.Typical (.window L.P) (-I.logU) Y (T.hat Y) := typical h (by linarith [four_mul_logU_lt L, I.large_logU.pos])

theorem ker_le : T.piece L.B w ξ u ≤ T.gen.β w := by simpa using T.piece_le L.B w ξ u

theorem ker_mono (hw : w ≤ w') (hξ : ξ' ≤ ξ) (hu : 0 < u) (hu' : 0 < u') (h : ξ - ξ' < (u' / u).log) :
    T.piece L.B w ξ u ≤ T.piece L.B w' ξ' u' := by
  obtain ⟨c, pos, e⟩ := K.exists_log_eq (a := ξ' - ξ) (b := u' / u) (by rw [abs_of_nonpos] <;> linarith)
  have le : c ≤ 1 := (K.log_le_log_iff pos one_pos).1 (by simp [e, hξ])
  have lt : u < c * u' := by
    by_contra! k
    linarith [K.log_le_log (mul_pos pos hu') k, K.log_mul pos hu', K.log_div hu' hu]
  have := T.map_piece_le (t := w) (t' := w') (Marking.maps_dvd L.primes L.good 1 1 pos le) ξ
    (by simpa [← Noise.smul_def] using β_mono hw) lt
  simpa [← Noise.smul_def, e] using this

theorem ker_ceil (hw : w ≤ w') (hξ : ξ' ≤ ξ) (lt : ξ < ξ' + 1) (hu : 0 < u) (le : 4 * u ≤ u') :
    T.piece L.B w ξ u ≤ T.piece L.B w' ξ' u' := by
  refine ker_mono hw hξ hu (by linarith) ?_
  have : ((2 : I.K) * 2).log ≤ (u' / u).log := K.log_le_log (by norm_num) ((le_div_iff₀ hu).2 (by linarith))
  rw [K.log_mul two_pos two_pos] at this
  linarith [K.one_sub_inv_le_log (two_pos (α := I.K))]

theorem exists_common (E : L.Efficient T) (hw : w ∈ Icc (L.w / 2) (2 * L.w)) (ξ₀) {Λ : I.K} (h : 0 ≤ Λ) :
    ∃ Z, T.rk.gap (T.gen.β w) Z ≤ (Λ + 2) * (20 * L.ℓ) ∧
      ∀ ξ ∈ Icc ξ₀ (ξ₀ + Λ), ∀ w' ≥ w, ∀ u ≥ 2 / 5, Z ≤ T.piece L.B w' ξ u := by
  have one (ξ) : T.rk.gap (T.gen.β w) (T.piece L.B w ξ 10⁻¹) ≤ 20 * L.ℓ := by
    have : T.corank L.B w ξ 10⁻¹ ≤ 20 * L.ℓ := by
      nlinarith [T.h1_convex L.B w ξ 10⁻¹ L.P⁻¹, E.h1_le hw, T.h1_nonneg L.B w 10⁻¹, T.corank_nonneg L.B w ξ 10⁻¹,
        L.slight_inv.lt_inv (.ofNat 20)]
    simpa [T.corank_eq] using this
  refine ⟨(T.gen.β w).iInf (Λ.ceil + 1) fun j => T.piece L.B w (ξ₀ + j.val) 10⁻¹, ?_, fun ξ k w' hw' u hu => ?_⟩
  · refine (T.rk.gap_iInf_le _ _ _ _).trans ?_
    rw [Rank.gap_self, zero_add]
    refine (N.sum_le _ fun j _ => one (ξ₀ + j.val)).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [L.ℓ_pos]))
    push_cast; linarith [K.ceil_lt_add_one h]
  · refine (Noise.iInf_le (j := (ξ - ξ₀).ceil) (fun j => T.piece L.B w (ξ₀ + j.val) 10⁻¹) ?_).trans
      (ker_ceil hw' ?_ ?_ (by norm_num) (by linarith))
    · exact N.lt_add_one_iff.2 (K.ceil_le_iff.2 (by linarith [K.le_ceil Λ, k.2]))
    · linarith [K.le_ceil (ξ - ξ₀)]
    · linarith [K.ceil_lt_add_one (sub_nonneg.2 k.1)]

theorem independent (E : L.Efficient T) (hw : w ∈ Icc L.w (3 / 2 * L.w)) (s : L.Slight θ) (le : L.P⁻¹ ≤ θ) :
    ∃ u ∈ Icc (20⁻¹ : I.K) 10⁻¹, ∃ η, L.Slight η ∧ ∀ j : I.N, j.val ≤ 2 * L.P → ∀ Z ≤ T.gen.β w,
      (∀ i < j, |i.val - j.val| ≤ -θ.log → T.rk.gap Z (T.piece L.B w i.val u) ≤ θ ^ 2) →
      T.rk.gap Z (((T.gen.β w).iInf j fun i => T.piece L.B w i.val u) ⊔ T.piece L.B w j.val u) ≤ η := by
  obtain ⟨u, hu, h⟩ := E.independent hw
  obtain ⟨η, nonneg, e⟩ := K.exists_root s.pos.le (n := 8) (by norm_num)
  have sη : L.Slight η := .of_pow (e ▸ s) (nonneg.lt_of_ne fun k => s.pos.ne' (by simp [← e, ← k]))
  refine ⟨u, hu, θ + L.ℓ * η, s.add (L.mild_ℓ.mul_slight sη), fun j hj Z hZ near => ?_⟩
  have log : 0 ≤ -θ.log := neg_nonneg.2 (K.log_nonpos s.pos s.lt_one.le)
  obtain ⟨a, ha⟩ : ∃ a, a = (j.val + θ.log).ceil := ⟨_, rfl⟩
  have low : j.val + θ.log ≤ a.val := ha ▸ K.le_ceil _
  obtain ⟨n, hn⟩ := exists_add_of_le (show a ≤ j from ha ▸ K.ceil_le_iff.2 (by linarith))
  have val : j.val = a.val + n.val := by rw [hn, N.val_add]
  refine (T.rk.gap_triangle _ (Z.iInf n fun k => T.piece L.B w (a + k).val u) _).trans (add_le_add ?_ ?_)
  · refine (T.rk.gap_iInf_le _ _ _ _).trans ?_
    rw [Rank.gap_self, zero_add]
    refine (N.sum_le (a := θ ^ 2) _ fun k lt => near (a + k) (by rw [hn]; gcongr) ?_).trans ?_
    · rw [abs_le]; push_cast
      constructor <;> linarith [N.val_lt.2 lt, k.val_nonneg]
    · have := s.pos
      calc _ ≤ θ⁻¹ * θ ^ 2 := by gcongr; linarith [K.log_le_sub_one (inv_pos.2 this), K.log_inv θ]
        _ = _ := by field_simp
  · refine h η ⟨le.trans (e ▸ pow_le_of_le_one nonneg sη.lt_one.le (by norm_num)), sη.lt_one.le⟩ j hj _
      (Noise.iInf_le_left.trans hZ) fun i lt k => ?_
    obtain ⟨k, rfl⟩ := exists_add_of_le (show a ≤ i from ha ▸ K.ceil_le_iff.2 (by simpa [← e, K.log_pow sη.pos] using k))
    exact Noise.iInf_le (fun k => T.piece L.B w (a + k).val u) (lt_of_add_lt_add_left (hn ▸ lt))

def hull (T : Theory I X) (L : MarkedPrimeParameters I X) (w θ : I.K) (n : I.N) (w' u : I.K) : T.gen.Noise (int I) :=
  (T.gen.β w).iInf n fun k => T.piece L.B w' (k.val * θ) u

theorem gap_hull_le (E : L.Efficient T) {n : I.N} {b e : I.K} (hw' : w' ∈ Icc (L.w / 2) (2 * L.w))
    (hw : w + L.ℓ * L.P ≤ w') (hb : L.ℓ * L.P ≤ b) (hu : 100⁻¹ < u) (pos : 0 < θ)
    (hn : ∀ k < n, k.val * θ ≤ L.P - 3 * I.logU) (γ) : ∀ᶠ p in (PrimeSet.window L.P).family.ae, ∀ A : I.Z, A ≠ 0 →
      (∀ k < n, (T.marking₂ p γ (-I.logU)).gap (A • T.loc.β b) (T.hat (T.piece L.B w' (k.val * θ) u)) ≤ e) →
      T.rk.gap (T.gen.β w) (hull T L w θ n w' u) ≤ A.size + n.val * e := by
  have typ := (show T.Typical (.window L.P) (-I.logU) _ _ from .β w).iInf
    (Y := fun k => T.piece L.B w' (k.val * θ) u) fun k lt => (typical (T.ht_piece_bound _ _ _ _) (hn k lt)).ht
  filter_upwards [(Family.ae_iff _).2 typ.same, (Family.ae_iff _).2 (E.killer hw')] with p same ⟨N, hN, size, kills⟩ A hA h
  replace same := (same γ _ le_rfl).dim_eq
  rw [T.dim_hat] at same
  set r := T.marking₂ p γ (-I.logU)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N • T.loc.β w ⊔ A • T.loc.β b := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : I.N → _, K = fun k => T.hat (T.piece L.B w' (k.val * θ) u) := ⟨_, rfl⟩
  have iK : Internal K := by rw [hK]; fun_prop
  have h₁ : r.gap (T.loc.β w) Y ≤ A.size := by
    have : T.loc.β w ≤ Y ⊔ T.loc.β A.size := by
      rw [hY, sup_assoc]
      exact (β_le_smul_sup hN (by simp) (size.trans hb)).trans (sup_le_sup_left (β_le_smul_sup hA (by simp) le_rfl) _)
    linarith [r.gap_mono this (le_refl Y), r.gap_sup_le Y (T.loc.β A.size) Y, r.gap_self Y, r.gap_le_dim (T.loc.β A.size) Y,
      r.dim_β A.size_nonneg]
  have h₂ : (n.sum fun k => r.gap Y (K k)) ≤ n.val * e := by
    refine n.sum_le fun k lt => ?_
    rw [hY, hK]
    refine (r.gap_sup_le _ _ _).trans (add_le_of_nonpos_of_le ?_ (h k lt))
    refine (r.gap_mono (Noise.smul_mono (β_mono (le_sub_iff_add_le.2 hw))) (T.hat_mono (T.piece_mono _ _ le_rfl hu))).trans ?_
    refine (T.image_mono p γ _ _ (δ' := k.val * θ - I.logU) (by nlinarith [k.val_nonneg])).trans ?_
    exact (T.gap_le_none _ _ _ _ _).trans (by rw [kills, mul_zero])
  have h₃ : T.loc.β w ⊓ Y.iInf n K ≤ (T.loc.β w).iInf n K :=
    Noise.le_iInf inf_le_left fun k lt => inf_le_right.trans (Noise.iInf_le K lt)
  rw [hull, T.rk.gap_of_ge Noise.iInf_le_left, same, ← hK]
  linarith [r.dim_mono h₃, r.gap_eq (T.loc.β w) (Y.iInf n K), r.gap_triangle (T.loc.β w) Y (Y.iInf n K),
    r.gap_iInf_le n K Y Y, r.gap_self Y, r.dim_β_eq_max w, T.rk.dim_β_eq_max w]

theorem mul_le_w (L : MarkedPrimeParameters I X) : 100 * L.P ^ 3 ≤ L.w := by simpa using L.pow_le_w 100 3

set_option maxHeartbeats 1000000 in
theorem exists_count (E : L.Efficient T) (s : L.Slight θ) (le : L.P⁻¹ ≤ θ) {b} (hb : b = L.ℓ ^ 2 * L.P) :
    ∃ η, L.Slight η ∧ ∃ t ∈ Icc b (b / θ), ∃ u ∈ Icc (2 / 5 : I.K) 2⁻¹, ∃ H ≤ b, ∃ Z ≤ T.gen.β (L.w + b),
      T.rk.gap (T.gen.β (L.w + b)) Z ≤ H + η * L.P ∧ (∀ ξ ∈ Icc 0 (L.P + 1), Z ≤ T.piece L.B (L.w + t) ξ u) ∧
      ∃ n : I.N, (∀ k < n, k.val * θ ≤ L.P - 3 * I.logU) ∧ ∀ᶠ p in (PrimeSet.window L.P).family.ae, ∀ A : I.Z, A ≠ 0 →
        (∀ k < n, (T.marking₂ p (some 1) (-I.logU)).gap (A • T.loc.β b)
          (T.hat (T.piece L.B (L.w + (t + b)) (k.val * θ) (u + 3 * θ))) ≤ θ ^ 2) → H ≤ A.size := by
  have pos := s.pos; have hP := L.P_pos; have hℓ := L.ℓ_pos; have hU := I.large_logU.one_le
  have small : θ < 200⁻¹ := s.lt_inv (.ofNat 200)
  have b₀ : 0 < b := by rw [hb]; positivity
  have b₁ : 40 * (L.ℓ * L.P) ≤ b := by rw [hb, sq, mul_assoc]; gcongr; exact L.large_ℓ.ofNat_le 40
  have b₂ : b ≤ b / θ := le_div_self b₀.le pos s.lt_one.le
  have b₃ : 100 * (b / θ) ≤ L.w := by
    refine le_trans ?_ (mul_le_w L)
    rw [hb, pow_three', div_eq_mul_inv]; gcongr
    exacts [L.mild 2, inv_le_of_inv_le₀ hP le]
  have grid {Λ : I.K} (h : 0 ≤ Λ) : ∃ n : I.N, n.val * θ ≤ Λ ∧ Λ < (n.val + 1) * θ :=
    ⟨(Λ / θ).floor, (le_div_iff₀ pos).1 (K.floor_le (by positivity)), (div_lt_iff₀ pos).1 (K.lt_floor_add_one _)⟩
  obtain ⟨n, n₁, n₂⟩ := grid (Λ := L.P - 3 * I.logU) (by linarith [four_mul_logU_lt L])
  obtain ⟨m, m₁, m₂⟩ := grid (Λ := 100⁻¹) (by norm_num)
  have hn (k) (lt : k < n) : k.val * θ ≤ L.P - 3 * I.logU := le_trans (by gcongr) n₁
  have hw : L.w + b ∈ Icc (L.w / 2) (2 * L.w) := ⟨by linarith, by linarith⟩
  obtain ⟨H, hH⟩ : ∃ H : I.N → I.K, H = fun i =>
    T.rk.gap (T.gen.β (L.w + b)) (hull T L (L.w + b) θ n (L.w + (i.val + 1) * b) (2 / 5 + 4 * (i.val * θ))) := ⟨_, rfl⟩
  have bound (i) : H i ∈ Icc 0 b := by
    obtain ⟨Z, gap, h⟩ := exists_common E hw 0 hP.le
    have := i.val_nonneg
    rw [hH]
    refine ⟨T.rk.gap_nonneg _ _, le_trans (T.rk.gap_mono le_rfl (Z' := T.gen.β (L.w + b) ⊓ Z) ?_) ?_⟩
    · exact Noise.le_iInf inf_le_left fun k lt => inf_le_right.trans
        (h _ ⟨mul_nonneg k.val_nonneg pos.le, by linarith [hn k lt]⟩ _ (by nlinarith) _ (by nlinarith))
    · refine (T.rk.gap_inf_le _ _ _).trans ?_
      rw [Rank.gap_self]
      nlinarith [L.large_P.ofNat_le 2]
  obtain ⟨i, lt, fall⟩ := m.exists_small_fall H (N.val_pos.1 (by nlinarith)) (by simp only [hH, hull]; fun_prop)
  replace fall : H i - H (i + 1) ≤ 200 * (θ * b) := by
    have : m.val * (H i - H (i + 1)) ≤ b := by linarith [(bound 0).2, (bound m).1]
    have := mul_le_mul_of_nonneg_left this pos.le
    nlinarith [mul_pos pos b₀]
  have i₀ := mul_nonneg i.val_nonneg pos.le
  have i₁ : (i.val + 1) * θ ≤ 100⁻¹ := le_trans (by gcongr; exact N.val_add_one_le lt) m₁
  have t₁ : b ≤ (i.val + 1) * b := by nlinarith [i.val_nonneg]
  have t₂ : (i.val + 1) * b ≤ b / θ := by rw [le_div_iff₀ pos]; nlinarith
  obtain ⟨Z, gap, top⟩ := exists_common E hw (L.P - 3 * I.logU - 2) (Λ := 3 * I.logU + 3) (by linarith)
  refine ⟨θ + 200 * L.ℓ ^ 2 * θ + 160 * L.ℓ * (I.logU / L.P),
    (s.add (((Mild.ofNat 200).mul (L.mild_ℓ.pow 2)).mul_slight s)).add (((Mild.ofNat 160).mul L.mild_ℓ).mul_slight slight_logU_div),
    _, ⟨t₁, t₂⟩, 2 / 5 + 4 * (i.val * θ) + θ, ⟨by linarith, by linarith⟩, H (i + 1) - θ * L.P,
    by linarith [(bound (i + 1)).2, mul_pos pos hP],
    hull T L (L.w + b) θ n (L.w + (i.val + 1) * b) (2 / 5 + 4 * (i.val * θ)) ⊓ Z, inf_le_left.trans Noise.iInf_le_left,
    ?_, fun ξ hξ => ?_, n, hn, ?_⟩
  · refine (T.rk.gap_inf_le _ _ _).trans ?_
    have e : (θ + 200 * L.ℓ ^ 2 * θ + 160 * L.ℓ * (I.logU / L.P)) * L.P = θ * L.P + 200 * (θ * b) + 160 * L.ℓ * I.logU := by
      rw [hb]; field_simp
    linarith [congrFun hH i, mul_le_mul_of_nonneg_left hU hℓ.le]
  · rcases le_total (L.P - 3 * I.logU - 2) ξ with k | k
    · exact inf_le_right.trans (top ξ ⟨k, by linarith [hξ.2]⟩ _ (by linarith) _ (by linarith))
    obtain ⟨j, j₁, j₂⟩ := grid hξ.1
    have : j + 1 < n := N.val_lt.1 (lt_of_mul_lt_mul_right (by push_cast; linarith) pos.le)
    refine inf_le_left.trans ((Noise.iInf_le _ this).trans (ker_mono le_rfl (by push_cast; linarith) (by linarith) (by linarith) ?_))
    refine lt_of_lt_of_le ?_ (K.one_sub_inv_le_log (by positivity))
    have : (2 / 5 + 4 * (i.val * θ)) / (2 / 5 + 4 * (i.val * θ) + θ) < 1 - θ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [inv_div]; push_cast; linarith
  · have := mul_pos hℓ hP
    filter_upwards [gap_hull_le E (w := L.w + b) (w' := L.w + ((i.val + 1) * b + b)) (b := b) (e := θ ^ 2)
      (u := 2 / 5 + 4 * (i.val * θ) + θ + 3 * θ) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)
      pos hn (some 1)] with p h A hA k
    have : H (i + 1) ≤ A.size + n.val * θ ^ 2 := by
      refine le_trans (le_of_eq ?_) (h A hA k)
      rw [hH]; push_cast; congr 2 <;> ring
    linarith [mul_le_mul_of_nonneg_left (show n.val * θ ≤ L.P by linarith) pos.le]

theorem generates (E : L.Efficient T) (hu : 100⁻¹ < u) : ∀ᶠ p in (PrimeSet.window L.P).family.ae,
    ∃ N : I.Z, N.size ≤ L.ℓ * L.P ∧ ∀ γ, (T.marking₂ p γ (L.P / (L.ℓ ^ 11 * L.w)).log).gap (T.loc.β (2 * L.ℓ * L.P))
      (N • T.loc.β L.ℓ ⊔ T.hat (T.piece L.B L.w 0 u ⊓ T.gen.β (2 * L.ℓ * L.P))) ≤ (L.ℓ ^ 2)⁻¹ := by
  have hP := L.P_pos; have hℓ := L.ℓ_pos; have hw := L.w_pos; have one := L.large_ℓ.one_le
  have b₀ : L.ℓ ≤ L.ℓ * L.P := le_mul_of_one_le_right hℓ.le L.large_P.one_le
  have b₁ : 4 * (L.ℓ * L.P) ≤ L.w := le_trans (by rw [sq]; push_cast; gcongr; exact L.ℓ_le_P) (L.pow_le_w 4 2)
  obtain ⟨M, size, onto⟩ := E.generates (w := L.w - L.ℓ * L.P) ⟨by linarith, by linarith⟩
  have typ := typical_zero L (T.ht_piece_bound L.B L.w 0 u)
  replace onto : T.gen.β (2 * L.ℓ * L.P) ≤ M • T.gen.β L.ℓ ⊔ T.piece L.B L.w 0 u :=
    (β_mono (by linarith)).trans (onto.trans (sup_le_sup_left (T.piece_mono _ _ (by linarith) hu) _))
  filter_upwards [(Family.ae_iff _).2 (((Pretheory.Typical.β L.ℓ).smul M).sup typ).same,
    (Family.ae_iff _).2 (typ.inf (.β (2 * L.ℓ * L.P))).same, (Family.ae_iff _).2 (E.killer_deep (w := L.w) (η := (L.ℓ ^ 4)⁻¹)
      ⟨by linarith, by linarith⟩ ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩)] with p s₁ s₂ ⟨N, hN, short, kills⟩
  replace short := (Z.size_rem_le M hN).trans short
  refine ⟨M.rem N, short, fun γ => ?_⟩
  replace s₁ := (s₁ γ _ (neg_logU_le_log (L.P / (L.ℓ ^ 11 * L.w)))).le
  rw [Rank.Same.rfl.gap_eq (Rank.Same.rfl.sup (s₂ γ _ (neg_logU_le_log _)))]
  set r := T.marking₂ p γ (L.P / (L.ℓ ^ 11 * L.w)).log
  set K := T.hat (T.piece L.B L.w 0 u)
  have h₁ : r.gap (N • T.loc.β (L.w - L.ℓ * L.P)) K ≤ (L.ℓ ^ 2)⁻¹ := by
    refine (r.gap_mono le_rfl (T.hat_mono (T.piece_mono _ _ le_rfl hu))).trans ?_
    refine (T.image_mono p γ _ _ (δ' := ((L.ℓ ^ 4)⁻¹ ^ 2 * L.P / (L.ℓ * L.w)).log)
      (Index.K.log_le_log (by positivity) ?_)).trans ?_
    · field_simp; exact one_le_pow₀ one
    refine (T.gap_le_none _ _ _ _ _).trans ((mul_le_mul (L.large _) kills (Rank.gap_nonneg _ _ _) hℓ.le).trans (le_of_eq ?_))
    field_simp
  have h₂ : M • T.loc.β L.ℓ ⊔ K ≤ M.rem N • T.loc.β L.ℓ ⊔ (N • T.loc.β (L.w - L.ℓ * L.P) ⊔ K) := by
    rw [← sup_assoc]
    refine sup_le_sup_right (Noise.smul_le_iff.2 fun x h => Noise.mem_sup.2 ⟨_, Noise.smul_mem_smul _ h, _,
      Noise.smul_mem_smul _ (smul_mem (N := M.quo N) h ?_), ?_⟩) _
    · linarith [Z.size_quo_le (M := M) (N := N) M.size_nonneg (by simp)]
    · rw [smul_smul, ← add_smul, add_comm, Z.quo_add_rem]
  rw [← sup_inf_assoc_of_le _ (smul_β_le (by linarith))]
  refine (r.gap_inf_le _ _ _).trans ?_
  rw [Rank.gap_self, add_zero, ← T.hat_beta (2 * L.ℓ * L.P)]
  refine (r.gap_mono (T.hat_mono onto) le_rfl).trans ((r.gap_triangle _ (M • T.loc.β L.ℓ ⊔ K) _).trans ?_)
  rw [s₁, zero_add]
  refine (r.gap_mono h₂ le_rfl).trans ((r.gap_sup_sup _ _ _ _).trans ?_)
  simpa using (r.gap_sup_le _ K K).trans (by simpa using h₁)

end FiniteCoverTheory.DivisibilityMarkings.Residue

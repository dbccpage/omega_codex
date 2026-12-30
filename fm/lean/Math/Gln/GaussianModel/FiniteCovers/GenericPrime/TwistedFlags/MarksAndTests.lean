import Gln.GaussianModel.FiniteCovers.GenericPrime.Strips.Main
import Gln.GaussianModel.FiniteCovers.GenericPrime.Words.Main

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag Set Real Filter Topology Isolation Entropy Matrix
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Cost.Target P) {G : Gauss P.c.C} {F : Coef Z} {ε : ℝ}

structure Carries (S : Finset Nat.Primes) (c : Comb) (R ε : ℝ) (𝓕 : Z → ℕ → L.SubspaceFlag) (m : Mark P) : Prop where
  tidy (z) : ∃ σ, Tidy P c.b σ ε (m.y z)
  zero {z} : c.profile z = 0 → m.y z = 0
  fitted {i z} : Z.pos z ∈ c.interval i →
    Fitted P S c.b ε (side T (z ∈ T.H) * Z.real (c.ξ i + c.ℓ + log (c.h i))) (m.y z) fun q => bar c.b (𝓕 z q)
  nearBoundedHeightCellFlag (i) : NearBoundedHeightFlag R ε (cellFlag (P.K (2 * c.b + 2)) (c.tooth i) m.y)

theorem exists_carries (c : Comb) (e : 0 < ε) : ∃ ε' > 0, ∀ R ≥ 1, ∃ R', ∀ ξ S (𝓕 : Z → ℕ → L.SubspaceFlag), Wide ξ S →
    (∀ i, Twistable T ξ R ε' fun z => 𝓕 (z * Z.real (c.ξ i))) → ∀ ρ ≥ (0 : ℝ), ∃ m, Carries T S c R' ε (fun z q => ρ • 𝓕 z q) m := by
  obtain ⟨Q, one, big⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (c.h i * exp (c.ξ i + c.ℓ)))).exists
  obtain ⟨ε', e', H⟩ := exists_marks T ⟨c.ℓ_pos, c.ℓ_le_half⟩ c.b e one
  refine ⟨ε', e', fun R r => (H R r).imp fun R' H ξ S 𝓕 w t ρ p => ?_⟩
  choose A tw cheap using fun i => H ξ S 𝓕 _ w (t i) _ (c.h_pos i) (big i) (2 * c.b + 2) (by push_cast; linarith [c.mass_le_one i, c.b_pos]) ρ p
  classical
  let f (x : Fin c.J → Prop × L.SubspaceFlag) := if h : ∃ i, (x i).1 then (x h.choose).2 else 0
  let y z := f fun i => (Z.pos z ∈ c.interval i, A i z)
  have eq {i z} (m : Z.pos z ∈ c.interval i) : y z = A i z :=
    have h : ∃ i, Z.pos z ∈ c.interval i := ⟨i, m⟩
    (dite_eq_left h).trans (congrArg (A · z) (Comb.eq_of_mem h.choose_spec m))
  have tidy (z) : Tidy P c.b Q ε (y z) := by unfold y f; split; exacts [(tw _).tidy z, .zero (by positivity) e.le]
  let m : Mark P := ⟨y, (Stepwise.pi fun i => (Stepwise.pos_mem _ _).prod (tw i).stepwise).comp f, fun z => (tidy z).rat, fun z => (tidy z).inW⟩
  refine ⟨m, fun z => ⟨Q, tidy z⟩, fun n => dite_eq_right fun ⟨i, m⟩ => Comb.profile_ne m n, fun {i z} h => ?_, fun i => ?_⟩
  · simpa only [m, eq h] using (tw i).fitted z h
  · rw [(c.fibred_tooth P i (by omega)).cellFlag_congr m.cellIn ⟨(tw i).stepwise, fun z => ((tw i).tidy z).inW⟩
      (.of_forall fun z n => eq (Comb.mem_of_tooth n))]
    exact cheap i

theorem eventually_le_log (x : ℝ) : ∀ᶠ p : ℕ in atTop, x ≤ log p := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x

theorem eventually_lengths (A k K : ℕ) : ∀ᶠ p : ℕ in atTop, ∀ d : ℕ, log p ≤ A * log d → log d ≤ log p ^ A → 0 < d ∧ ∀ j ∈ Icc 1 k,
    K ≤ wordLen d j ∧ log (p ^ 2 : ℕ) ≤ (4 * A + 1 : ℕ) * wordLen d j ∧ wordLen d j ≤ log (p ^ 2 : ℕ) ^ (4 * A + 1) := by
  filter_upwards [eventually_le_log (A * (K + 2) + 1), eventually_le_log (2 * k), eventually_le_log 1] with p big big' one d low high
  have a := A.cast_nonneg (α := ℝ)
  have := K.cast_nonneg (α := ℝ)
  have l : K + 2 ≤ log d := (lt_of_mul_lt_mul_left (by linarith) a).le
  have pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith)
  refine ⟨pos, fun j m => ?_⟩
  have m : (j : ℝ) ∈ Icc 1 (k : ℝ) := ⟨mod_cast m.1, mod_cast m.2⟩
  have u : log (2 ^ wordLen d j) ≤ log (d ^ j) := log_le_log (by positivity) (mod_cast Nat.pow_log_le_self 2 (by positivity))
  have v : log (d ^ j) ≤ log (2 ^ (wordLen d j + 1)) := log_le_log (by positivity) (mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le)
  have t := (wordLen d j).cast_nonneg (α := ℝ)
  simp only [log_pow, Nat.cast_pow] at u v ⊢
  push_cast at v ⊢
  replace v : log d ≤ wordLen d j + 1 := by nlinarith [log_two_lt_d9, m.1]
  refine ⟨Nat.cast_le.1 (by linarith : (K : ℝ) ≤ _), by nlinarith, ?_⟩
  calc (wordLen d j : ℝ) ≤ log d * (2 * k) := by nlinarith [log_two_gt_d9, m.2]
    _ ≤ log p ^ (A + 1) := by rw [pow_succ]; gcongr
    _ ≤ _ := (pow_le_pow_right₀ one (by omega)).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem half_le_norm {y : L.SubspaceFlag} {t : ℕ} {v : ℝ} (p : 0 < t) (e : ‖y‖ = √v) (l : t ≤ 4 * v) : 1 / 2 ≤ ‖(√t)⁻¹ • y‖ := by
  rw [Flag.norm_smul _ (by positivity), e, ← div_eq_inv_mul, ← sqrt_div' _ t.cast_nonneg]
  exact le_sqrt_of_sq_le ((le_div_iff₀ (mod_cast p)).2 (by linarith))

theorem change_unit (y : L.SubspaceFlag) {t : ℕ} (p : 0 < t) (U : ℝ) : ((√U)⁻¹ * √t) • (√t)⁻¹ • y = (√U)⁻¹ • y := by
  rw [Flag.smul_smul _ (by positivity) (by positivity), mul_inv_cancel_right₀ (by positivity)]

theorem markFam_zero {n d k j : ℕ} (M : Model G (Box F.D n)) (l : k ≤ j) (z q) : markFam F M d k j z q = 0 := by
  have : Subsingleton (ZMod (2 ^ wordLen d (k - j))) := by rw [Nat.sub_eq_zero_of_le l]; simp [wordLen, ZMod.subsingleton_iff]
  rw [markFam, Subsingleton.elim (markVar _ _ _) fun _ => 0]; simp

variable {T}

theorem MarksTwist.carries (h : MarksTwist T G F) : ∀ᶠ κ : ℕ in atTop, ∀ (A k : ℕ) (c : Comb), 0 < k → ∀ ε > 0, ∃ R, ∀ᶠ p : ℕ in atTop, ∀ d : ℕ,
    log p ≤ A * log d → log d ≤ log p ^ A → ∀ S, Wide (κ * log (p ^ 2 : ℕ)) S → ∀ (M : Model G (Box F.D (p ^ 2))) (j),
      ∃ m, Carries T S c R ε (markFam F M d k j) m := by
  filter_upwards [h] with κ h A k c pos ε e
  obtain ⟨ε', e', H⟩ := exists_carries T c e
  obtain ⟨R, h⟩ := h (4 * A + 1) ε' e'
  refine (H (max R 1) (le_max_right ..)).imp fun R' H => ?_
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (h.and (eventually_ent_markVar F.D F.a κ (4 * A + 1))), eventually_lengths A k 2,
    eventually_sizes F A k 1, eventually_all.2 fun i => eventually_le_log |c.ξ i|] with p ⟨h, full⟩ len size far d low high S w M j
  obtain ⟨pd, len⟩ := len d low high
  have key (j) (l : j < k) := H _ S (fun z q => (√(wordLen d (k - j)))⁻¹ • M.flag (markVar (wordLen d (k - j)) (q ^ F.a) ((d : ℝ) ^ j • F.form z))) w
    fun i => by
      obtain ⟨two, a, b⟩ := len (k - j) ⟨by omega, by omega⟩
      have s (z) (m : |Z.pos z| ≤ 1) := (size (z * Z.real (c.ξ i)) (by have := far i; rw [Z.pos_mul, Z.pos_real]; grind)).1 d pd high j l.le
      refine ⟨fun z q => (M.const_flag _).smul (isLat_class P.Const) _, fun z m q o => ⟨.smul ⟨_, M.law_flag _⟩ _,
        half_le_norm (by omega) (M.norm_flag _) ?_⟩, fun u o => ?_⟩
      · have two : (2 : ℝ) ≤ wordLen d (k - j) := mod_cast two
        linarith [(full _ b q o _ (Icc_subset_Icc (by gcongr <;> norm_num) (by gcongr <;> norm_num) (s z m))).1]
      · have := (h _ a b M _ (s u (by simp [o]))).weaken (le_max_left R 1)
        simpa only [Coef.form, smul_vecMul, vecMul_vecMul, ← _root_.map_mul, _root_.mul_inv_rev, mul_assoc] using this
  by_cases l : j < k
  · unfold markFam
    simpa only [change_unit _ (two_pos.trans_le (len (k - j) ⟨by omega, by omega⟩).1)] using
      key j l ((√(wordLen d k))⁻¹ * √(wordLen d (k - j))) (by positivity)
  · simpa only [Flag.zero_smul, funext₂ (markFam_zero M (d := d) (not_lt.1 l))] using key 0 pos 0 le_rfl

theorem TestFunctionsTwist.twists (h : TestFunctionsTwist T G F) : ∀ᶠ κ : ℕ in atTop, ∀ (A k : ℕ) (c : Comb), ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ p : ℕ in atTop, ∀ d : ℕ,
    log p ≤ A * log d → log d ≤ log p ^ A → ∀ S, Wide (κ * log (p ^ 2 : ℕ)) S →
      ∀ (M : Model G (Box F.D (p ^ 2) × Fin (2 ^ (wordLen d 1 + extra F.a κ (p ^ 2))))) (s : ℝ), |s| ≤ 2 ^ ((p : ℝ) ^ 2 / 8) → ∀ i,
        ∃ τ, Twists T S c.b 1 ε (Z.pos ⁻¹' Ioo (c.ξ i + log p) (c.ξ i + log p + c.ℓ)) (testFam F M d k s) (Z.real (log h)) τ ∧
          P.IsTest (2 * c.b + 2) h (c.ξ i + log p) c.ℓ ε fun z => onFibre P (2 * c.b + 2) (τ z) := by
  filter_upwards [h] with κ h A k c ε e
  obtain ⟨ε', e', H⟩ := exists_twists_isTest T ⟨c.ℓ_pos, c.ℓ_le_half⟩ c.b e (w := 2 * c.b + 2) (by omega)
  obtain ⟨R, h⟩ := h (4 * A + 1) ε' e'
  obtain ⟨K, full⟩ := exists_given_testVar F.D F.a κ
  filter_upwards [H (max R 1) (le_max_right ..)] with h' H
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (h.and (eventually_ge_atTop 1)), eventually_lengths A 1 (2 * K + 1),
    eventually_all.2 fun i => eventually_sizes F A 1 |c.ξ i + c.ℓ|, eventually_le_log 0] with p ⟨h, one⟩ len size pos d low high S w M s small i
  obtain ⟨big, a, b⟩ := (len d low high).2 1 (by simp)
  have t : 0 < wordLen d 1 := by omega
  have := H _ S (fun z q => (√(wordLen d 1))⁻¹ • M.neg (testVar (q ^ F.a) (s • F.dir z))) (c.ξ i + log p) w
    ⟨fun z q => (M.const_neg _).smul (isLat_class P.Const) _, fun z _ q o => ⟨.smul ⟨_, M.law_neg _⟩ _, half_le_norm t (M.norm_neg _) (by
      have : (2 * K + 1 : ℝ) ≤ wordLen d 1 := mod_cast big
      linarith [(abs_le.1 (full _ one (wordLen d 1) (by omega) q o (s • F.dir (z⁻¹ * Z.real (c.ξ i + log p + c.ℓ))))).1, K.cast_nonneg (α := ℝ)])⟩,
      fun u o => by
        have := (h _ a b M _ ((size i (Z.real (c.ξ i + log p + c.ℓ)) (by rw [Z.pos_real]; grind)).2 s small) u o).weaken (le_max_left R 1)
        simpa only [Coef.dir, mulVec_smul, mulVec_mulVec, ← _root_.map_mul] using this⟩ ((√(wordLen d k))⁻¹ * √(wordLen d 1)) (by positivity)
  unfold testFam
  simpa only [change_unit _ t] using this

end FiniteCoverTheory.Generic

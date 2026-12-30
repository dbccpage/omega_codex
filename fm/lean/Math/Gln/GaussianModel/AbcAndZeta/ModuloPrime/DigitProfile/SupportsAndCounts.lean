import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Basic
later_mathlib

open MeasureTheory Set NNReal

noncomputable section

inductive IsIndicatorSum (q : ℝ) : ℕ → (ℝ → ℕ) → Prop
  | zero : IsIndicatorSum q 0 0
  | succ {r f t} : IsIndicatorSum q r f → 0 < t →
    IsIndicatorSum q (r + 1) (f + (Ioc t (q * t)).indicator 1)

namespace IsIndicatorSum

variable {q t : ℝ} {r r' : ℕ} {f g : ℝ → ℕ}

theorem add (hf : IsIndicatorSum q r f) (hg : IsIndicatorSum q r' g) :
    IsIndicatorSum q (r + r') (f + g) := by
  induction hg with
  | zero => simpa
  | succ _ pos ih => simpa only [add_assoc] using ih.succ pos

theorem sum {ι : Type*} {s : Finset ι} {r : ι → ℕ} {f : ι → ℝ → ℕ}
    (h : ∀ i ∈ s, IsIndicatorSum q (r i) (f i)) :
    IsIndicatorSum q (∑ i ∈ s, r i) (∑ i ∈ s, f i) := by
  simpa [Prod.fst_sum, Prod.snd_sum] using Finset.sum_induction (fun i => (r i, f i))
    (fun x => IsIndicatorSum q x.1 x.2) (fun _ _ => add) zero h

theorem nsmul (hf : IsIndicatorSum q r f) (n : ℕ) : IsIndicatorSum q (n * r) (n • f) := by
  simpa using sum (s := .range n) fun _ _ => hf

theorem indicator (hq : 1 ≤ q) (ht : 0 < t) (w : ℕ) :
    IsIndicatorSum q w ((Ioc t (q ^ w * t)).indicator 1) := by
  induction w with
  | zero => simpa using! zero
  | succ w ih =>
    have le : t ≤ q ^ w * t := le_mul_of_one_le_left ht.le (one_le_pow₀ hq)
    rw [pow_succ', mul_assoc, ← Ioc_union_Ioc_eq_Ioc le (le_mul_of_one_le_left (by positivity) hq),
      indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]
    exact ih.succ (by positivity)

theorem measurable (hf : IsIndicatorSum q r f) : Measurable f := by
  induction hf with
  | zero => exact measurable_zero
  | succ _ _ ih => exact ih.add (measurable_one.indicator measurableSet_Ioc)

theorem apply_le (hf : IsIndicatorSum q r f) (μ : ℝ) : f μ ≤ r := by
  induction hf with
  | zero => rfl
  | succ _ _ ih => exact add_le_add ih (indicator_le_self _ _ μ)

theorem exists_support_subset (hf : IsIndicatorSum q r f) :
    ∃ lo > 0, ∃ hi, f.support ⊆ Ioc lo hi := by
  induction hf with
  | zero => exact ⟨1, one_pos, 1, by simp⟩
  | @succ _ _ t _ pos ih =>
    obtain ⟨lo, hlo, hi, subset⟩ := ih
    refine ⟨min lo t, lt_min hlo pos, max hi (q * t), (Function.support_add ..).trans ?_⟩
    grind [support_indicator_subset (s := Ioc t (q * t)) (f := (1 : ℝ → ℕ))]

end IsIndicatorSum

namespace ModP.DigitProfile

section Defs

variable (a : DigitProfile)

def IsSupportedIn (n : ℕ) (lo hi : ℝ) : Prop := ∀ ⦃i μ⦄, a i μ ≠ 0 → i < n ∧ μ ∈ Ioc lo hi

def IsCompactlySupported : Prop := ∃ n, ∃ lo > 0, ∃ hi, a.IsSupportedIn n lo hi

def window (j : ℕ) (lo hi : ℝ) : DigitProfile :=
  onLowDigits j ((1 : Profile).indicator (Ioc lo hi) measurableSet_Ioc)

def ofCount (f : ℝ → ℕ) (hf : Measurable f) : DigitProfile :=
  ⟨fun i => (1 : Profile).indicator {μ | i < f μ} (measurableSet_lt measurable_const hf),
    fun _ _ h μ => indicator_le_indicator_of_subset (fun _ hμ => h.trans_lt hμ)
      (fun _ => zero_le) μ⟩

end Defs

variable {a b : DigitProfile} {m n q r r' j w : ℕ} {lo hi lo' hi' : ℝ}

theorem drop_le (a : DigitProfile) (k : ℕ) : a.drop k ≤ a :=
  fun i => a.antitone (i.le_add_right k)

theorem IsSupportedIn.apply_eq_zero_of_le (h : a.IsSupportedIn n lo hi) {i : ℕ} (le : n ≤ i)
    (μ : ℝ) : a i μ = 0 :=
  by_contra fun ne => (h ne).1.not_ge le

theorem IsSupportedIn.mono (h : a.IsSupportedIn m lo hi) (hn : m ≤ n) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') :
    a.IsSupportedIn n lo' hi' :=
  fun _ _ ne => ⟨(h ne).1.trans_le hn, Ioc_subset_Ioc hlo hhi (h ne).2⟩

theorem IsSupportedIn.of_le (h : b.IsSupportedIn n lo hi) (le : a ≤ b) : a.IsSupportedIn n lo hi :=
  fun i μ ne => h (ne_bot_of_le_ne_bot ne (le i μ))

theorem IsSupportedIn.add (ha : a.IsSupportedIn n lo hi) (hb : b.IsSupportedIn n lo hi) :
    (a + b).IsSupportedIn n lo hi :=
  fun _ _ ne => (not_and_or.1 (add_eq_zero.not.1 ne)).elim (ha ·) (hb ·)

theorem IsSupportedIn.smul (ha : a.IsSupportedIn n lo hi) (t : ℝ≥0) :
    (t • a).IsSupportedIn n lo hi :=
  fun _ _ ne => ha (right_ne_zero_of_mul ne)

theorem IsSupportedIn.isCompactlySupported (h : a.IsSupportedIn n lo hi) (pos : 0 < lo) :
    a.IsCompactlySupported := ⟨n, lo, pos, hi, h⟩

theorem IsCompactlySupported.of_le (hb : b.IsCompactlySupported) (le : a ≤ b) :
    a.IsCompactlySupported :=
  let ⟨_, _, pos, _, h⟩ := hb
  (h.of_le le).isCompactlySupported pos

theorem IsCompactlySupported.smul (ha : a.IsCompactlySupported) (t : ℝ≥0) :
    (t • a).IsCompactlySupported :=
  let ⟨_, _, pos, _, h⟩ := ha
  (h.smul t).isCompactlySupported pos

theorem IsCompactlySupported.exists_forall_isSupportedIn {κ : Type*} [Fintype κ]
    {a : κ → DigitProfile}
    (ha : ∀ i, (a i).IsCompactlySupported) :
    ∃ n, ∃ lo > 0, ∃ hi, ∀ i, (a i).IsSupportedIn n lo hi := by
  choose n lo pos hi inside using ha
  obtain ⟨N, n_le⟩ := Finite.exists_le n
  obtain ⟨H, hi_le⟩ := Finite.exists_le hi
  obtain ⟨L, L_pos, lt_lo⟩ := Pi.exists_forall_pos_add_lt pos
  exact ⟨N, L, L_pos, H, fun i => (inside i).mono (n_le i) (by simpa using (lt_lo i).le) (hi_le i)⟩

theorem window_apply (j i : ℕ) (lo hi μ : ℝ) :
    window j lo hi i μ = if i < j ∧ μ ∈ Ioc lo hi then 1 else 0 := by
  by_cases hij : i < j <;> simp [window, hij, Set.indicator_apply]

theorem window_le_one (j : ℕ) (lo hi : ℝ) : window j lo hi ≤ 1 :=
  le_def.2 fun i μ => by
    rw [window_apply]
    split_ifs <;> simp

theorem window_mono {lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    window n lo hi ≤ window n lo' hi' := le_def.2 fun j μ => by
  simp only [window_apply]
  grind [zero_le]

theorem window_add_window {t hi' : ℝ} (below : t ≤ lo) (le : lo ≤ hi) (above : hi ≤ hi') :
    window n t hi' + window n lo hi = window n t hi + window n lo hi' := by
  ext i μ : 2
  simp [window_apply]
  grind

theorem window_eq_add_inf {t hi' : ℝ} (below : t ≤ lo) (above : hi ≤ hi') :
    window n t hi' = (window n t hi' + window n lo hi) ⊓ (1 : ℝ≥0) • 1 := by
  ext i μ : 2
  change _ = min (window n t hi' i μ + window n lo hi i μ) (1 * 1)
  simp only [window_apply, Set.mem_Ioc]
  split_ifs <;> simp
  grind

theorem isSupportedIn_window (j : ℕ) (lo hi : ℝ) : (window j lo hi).IsSupportedIn j lo hi := by
  grind [IsSupportedIn, window_apply]

theorem isCompactlySupported_window (j : ℕ) (hlo : 0 < lo) (hi : ℝ) :
    (window j lo hi).IsCompactlySupported :=
  (isSupportedIn_window j lo hi).isCompactlySupported hlo

theorem ofCount_apply {f : ℝ → ℕ} (hf : Measurable f) (i : ℕ) (μ : ℝ) :
    ofCount f hf i μ = if i < f μ then 1 else 0 :=
  Set.indicator_apply {μ | i < f μ} 1 μ

theorem interlaced_ofCount {f g : ℝ → ℕ} {hf hg} (near : ∀ μ, g μ ∈ Icc (f μ) (f μ + 1)) :
    Interlaced (ofCount g hg) (ofCount f hf) := by
  constructor <;> refine le_def.2 fun i μ => ?_ <;>
    grind [ofCount_apply, drop_apply, near μ, zero_le]

theorem isSupportedIn_ofCount {f : ℝ → ℕ} (hf : Measurable f) (le : ∀ μ, f μ ≤ n)
    (subset : f.support ⊆ Ioc lo hi) : (ofCount f hf).IsSupportedIn n lo hi := fun i μ ne =>
  have lt : i < f μ := by simpa [ofCount_apply] using ne
  ⟨lt.trans_le (le μ), subset lt.ne_zero⟩

theorem _root_.IsIndicatorSum.isCompactlySupported_ofCount {q : ℝ} {f : ℝ → ℕ}
    (h : IsIndicatorSum q r f) : (ofCount f h.measurable).IsCompactlySupported :=
  let ⟨_, pos, _, subset⟩ := h.exists_support_subset
  (isSupportedIn_ofCount _ h.apply_le subset).isCompactlySupported pos

theorem window_eq_ofCount : window j lo hi = ofCount (j • (Ioc lo hi).indicator 1)
    ((measurable_one.indicator measurableSet_Ioc).const_smul j) := by
  ext i μ : 2
  by_cases mem : μ ∈ Ioc lo hi <;> simp [window_apply, ofCount_apply, mem, -mem_Ioc]

end ModP.DigitProfile

namespace FiltrationCone

open ModP DigitProfile

variable {κ : Type} {a b v : κ → DigitProfile} {n : ℕ}

def IsIndicator (v : κ → DigitProfile) : Prop := ∀ k j μ, v k j μ = 0 ∨ v k j μ = 1

def EqOneOnSupport (θ : DigitProfile) (a : κ → DigitProfile) : Prop :=
  ∀ k j μ, a k j μ ≠ 0 → θ j μ = 1

theorem EqOneOnSupport.of_le {θ} (h : EqOneOnSupport θ b) (le : a ≤ b) : EqOneOnSupport θ a :=
  fun k j μ ne => h k j μ (ne_bot_of_le_ne_bot ne (le k j μ))

theorem EqOneOnSupport.le_smul {θ} {s : ℝ≥0} (h : EqOneOnSupport θ a) (le : a ≤ s • 1) :
    a ≤ s • fun _ => θ :=
  fun k j μ => le_of_not_gt fun lt => (le k j μ).not_gt (by simpa [h k j μ lt.ne_zero] using lt)

theorem eqOneOnSupport_window {l u : ℝ} (inside : ∀ k, (a k).IsSupportedIn n l u) : EqOneOnSupport
    (window n l u) a :=
  fun k _ _ ne => (window_apply ..).trans (if_pos (inside k ne))

theorem le_smul_window {l u : ℝ} {s : ℝ≥0} (inside : ∀ k, (a k).IsSupportedIn n l u)
    (le : a ≤ s • 1) :
    a ≤ s • fun _ => window n l u :=
  (eqOneOnSupport_window inside).le_smul le

theorem exists_le_smul_window [Fintype κ] {l u : ℝ} (inside : ∀ k, (a k).IsSupportedIn n l u) :
    ∃ s : ℝ≥0, a ≤ s • fun _ => window n l u :=
  (exists_le_smul_one a).imp fun _ => le_smul_window inside

theorem IsIndicator.le_one (hv : IsIndicator v) : v ≤ (1 : ℝ≥0) • 1 :=
  fun k => le_def.2 fun j μ => by rcases hv k j μ with eq | eq <;> simp [eq]

theorem isIndicator_window {lo hi : ℝ} : IsIndicator fun _ : κ => window n lo hi :=
  fun _ _ _ => by grind [window_apply]

end FiltrationCone

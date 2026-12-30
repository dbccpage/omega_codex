import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.PerfectField
noncomputable section
open Classical
namespace PadicSections.G.TiltConstruction
variable {C : Type} [NormedField C] [IsUltrametricDist C] {l : ℕ} [Fact l.Prime]
  [Fact ¬ IsUnit (l : ball C)] [IsAdicComplete (Ideal.span {(l : ball C)}) (ball C)]

theorem preTiltRoot_succ (n : ℕ) (x : PreTilt (ball C) l) :
    rt (n + 1) x = (frobeniusEquiv (PreTilt (ball C) l) l).symm (rt n x) := by
  rw [rt, rt, Function.iterate_succ_apply']

theorem preTiltRoot_mul (n : ℕ) (x y : PreTilt (ball C) l) : rt n (x * y) = rt n x * rt n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [preTiltRoot_succ, preTiltRoot_succ, preTiltRoot_succ, ih, map_mul]

theorem preTiltRoot_pow (n : ℕ) (x : PreTilt (ball C) l) : rt n x ^ l ^ n = x := by
  induction n with
  | zero => simp [rt]
  | succ n ih => rw [pow_succ', pow_mul, preTiltRoot_succ_pow, ih]

theorem seq_mul (x y : PreTilt (ball C) l) (n : ℕ) : seq (x * y) n = seq x n * seq y n := by
  rw [seq, seq, seq, preTiltRoot_mul, map_mul]

theorem seq_ofSeq (s : ℕ → ball C) (hs : ∀ n, s (n + 1) ^ l = s n) (n : ℕ) :
    seq (ofSeq s hs) n = s n := by
  have e : rt n (ofSeq s hs) = ofSeq (fun k => s (k + n)) (fun k => by
      rw [show k + 1 + n = (k + n) + 1 by omega]; exact hs _) := by
    apply Perfection.ext
    intro m
    change PreTilt.coeff m _ = PreTilt.coeff m _
    rw [rt, PreTilt.coeff_iterate_frobeniusEquiv_symm, coeff_ofSeq, coeff_ofSeq]
  rw [seq, e, untilt_ofSeq, zero_add]

theorem eq_of_seq {x y : PreTilt (ball C) l} (h : ∀ n, seq x n = seq y n) : x = y := by
  rw [← ofSeq_seq x, ← ofSeq_seq y]
  apply Perfection.ext
  intro n
  change PreTilt.coeff n _ = PreTilt.coeff n _
  rw [coeff_ofSeq, coeff_ofSeq, h]

theorem sh_eq_zero {a : TiltField₂ C l} : sh a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨f, g, hg, rfl⟩ := ex_div a
  rw [sh_div hg, div_eq_zero_iff] at h
  rcases h with h | h
  · by_cases hf : f = 0
    · rw [hf]; simp
    · exact absurd h (ut'_ne_zero hf)
  · exact absurd h (ut'_ne_zero hg)

theorem pow_inj (n : ℕ) {x y : TiltField₂ C l} (h : x ^ l ^ n = y ^ l ^ n) : x = y := by
  induction n generalizing x y with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', pow_mul, pow_mul] at h
    exact (perf (C := C) (l := l)).1 (ih h)

theorem root_am (n : ℕ) (f g : PreTilt (ball C) l) :
    (algebraMap _ (TiltField₂ C l) (rt n f) / algebraMap _ (TiltField₂ C l) (rt n g)) ^ l ^ n =
      algebraMap _ (TiltField₂ C l) f / algebraMap _ (TiltField₂ C l) g := by
  rw [div_pow, ← map_pow, ← map_pow, preTiltRoot_pow, preTiltRoot_pow]

theorem preTiltRoot_ne_zero (n : ℕ) {g : PreTilt (ball C) l} (hg : g ≠ 0) : rt n g ≠ 0 := fun h => by
  apply hg; rw [← preTiltRoot_pow n g, h, zero_pow (pow_ne_zero n (Fact.out : l.Prime).ne_zero)]

theorem norm_seq_pow' (x : PreTilt (ball C) l) (n : ℕ) : ‖((seq x n : ball C) : C)‖ ^ l ^ n = ‖ut' x‖ :=
  norm_seq_pow x n

theorem ex_t [IsAlgClosed C] (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) : ∃ t : PreTilt (ball C) l, ut' t = (l : C) := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  let ρ : ℕ → C := fun n => Nat.rec (l : C) (fun _ z => Classical.choose (IsAlgClosed.exists_pow_nat_eq z hl0)) n
  have hρ : ∀ n, ρ (n+1) ^ l = ρ n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ρ n) hl0)
  have hρp : ∀ n, ρ n ^ l ^ n = l := by
    intro n
    induction n with
    | zero => simp [ρ]
    | succ n ih => rw [pow_succ', pow_mul, hρ, ih]
  have hb : ∀ n, ‖ρ n‖ ≤ 1 := fun n => by
    have h := congrArg norm (hρp n)
    rw [norm_pow, hl] at h
    have : ‖ρ n‖ ^ l ^ n ≤ 1 := by rw [h]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hl0)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hl0.ne')).1 this
  refine ⟨ofSeq (fun n => ⟨ρ n, hb n⟩) (fun n => Subtype.ext (by push_cast; exact hρ n)), ?_⟩
  rw [ut', untilt_ofSeq]
  rfl

theorem sys_holds [IsAlgClosed C] (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (ξ : ℕ → C)
    (hξ : ∀ n, ξ (n + 1) ^ l = ξ n) : ∃! a : TiltField₂ C l, ∀ n b, b ^ l ^ n = a → sh b = ξ n := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hξp : ∀ n, ξ n ^ l ^ n = ξ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, hξ, ih]
  have uniq : ∀ a a' : TiltField₂ C l, (∀ n b, b ^ l ^ n = a → sh b = ξ n) →
      (∀ n b, b ^ l ^ n = a' → sh b = ξ n) → a = a' := by
    intro a a' ha ha'
    obtain ⟨f, g, hg, rfl⟩ := ex_div a
    obtain ⟨f', g', hg', rfl⟩ := ex_div a'
    have key : ∀ n, ut' (rt n f) / ut' (rt n g) = ut' (rt n f') / ut' (rt n g') := fun n => by
      rw [← sh_div (preTiltRoot_ne_zero n hg), ← sh_div (preTiltRoot_ne_zero n hg'), ha n _ (root_am n f g),
        ha' n _ (root_am n f' g')]
    have e : f * g' = f' * g := eq_of_seq fun n => by
      rw [seq_mul, seq_mul]
      apply Subtype.ext
      have := key n
      rw [div_eq_div_iff (ut'_ne_zero (preTiltRoot_ne_zero n hg)) (ut'_ne_zero (preTiltRoot_ne_zero n hg'))] at this
      push_cast
      exact this
    rw [div_eq_div_iff (am_ne_zero hg) (am_ne_zero hg'), ← map_mul, ← map_mul, e]
  by_cases h0 : ξ 0 = 0
  · have hz : ∀ n, ξ n = 0 := fun n =>
      (pow_eq_zero_iff (pow_ne_zero n hl0.ne')).1 ((hξp n).trans h0)
    have P0 : ∀ n (b : TiltField₂ C l), b ^ l ^ n = 0 → sh b = ξ n := fun n b hb => by
      rw [pow_eq_zero_iff (pow_ne_zero n hl0.ne')] at hb
      rw [hb, map_zero, hz]
    exact ⟨0, P0, fun a' ha' => uniq _ _ ha' P0⟩
  · obtain ⟨t, ht⟩ := ex_t hl
    have hlC : (l : C) ≠ 0 := fun h => by
      rw [h, norm_zero] at hl
      exact (inv_pos.2 (by exact_mod_cast hl0 : (0:ℝ) < l)).ne' hl.symm
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖ξ 0‖
      (show (1:ℝ) < l by exact_mod_cast (Fact.out : l.Prime).one_lt)
    have hc : ut' (t ^ m) = (l : C) ^ m := by rw [← ht]; simp [ut', map_pow]
    have hc0 : t ^ m ≠ 0 := fun h => by
      rw [h, ut'_zero] at hc
      exact pow_ne_zero m hlC hc.symm
    have hη : ∀ n, ‖ξ n * ((seq (t ^ m) n : ball C) : C)‖ ≤ 1 := fun n => by
      have h1 : ‖ξ n * ((seq (t ^ m) n : ball C) : C)‖ ^ l ^ n = ‖ξ 0‖ * ((l : ℝ) ^ m)⁻¹ := by
        rw [norm_mul, mul_pow, ← norm_pow, hξp, norm_seq_pow', hc, norm_pow, hl, inv_pow]
      have h2 : ‖ξ 0‖ * ((l : ℝ) ^ m)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hm.le
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hl0.ne')).1 (h1 ▸ h2)
    let η : ℕ → ball C := fun n => ⟨_, hη n⟩
    have hηc : ∀ n, η (n + 1) ^ l = η n := fun n => by
      apply Subtype.ext
      have h3 := congrArg Subtype.val (preTilt_seq_succ_pow (t ^ m) n)
      push_cast at h3
      change (ξ (n+1) * ((seq (t ^ m) (n+1) : ball C) : C)) ^ l = ξ n * ((seq (t ^ m) n : ball C) : C)
      rw [mul_pow, hξ, h3]
    have P : ∀ n (b : TiltField₂ C l), b ^ l ^ n = algebraMap _ (TiltField₂ C l) (ofSeq η hηc) /
        algebraMap _ (TiltField₂ C l) (t ^ m) → sh b = ξ n := fun n b hb => by
      rw [pow_inj n (hb.trans (root_am n _ _).symm), sh_div (preTiltRoot_ne_zero n hc0)]
      have hs0 : ((seq (t ^ m) n : ball C) : C) ≠ 0 := ut'_ne_zero (preTiltRoot_ne_zero n hc0)
      change ((seq (ofSeq η hηc) n : ball C) : C) / ((seq (t ^ m) n : ball C) : C) = ξ n
      rw [seq_ofSeq]
      change ξ n * ((seq (t ^ m) n : ball C) : C) / _ = _
      field_simp
    exact ⟨_, P, fun a' ha' => uniq _ _ ha' P⟩

end PadicSections.G.TiltConstruction

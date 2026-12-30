import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltAlgebraicallyClosed.SharpAdditivity
noncomputable section
open Classical
namespace PadicSections.G.TiltAlgebraicClosedness
open PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C] [IsUltrametricDist C]

theorem norm_finsetSum_le_of_forall_le {ι : Type} (s : Finset ι) (f : ι → C) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem pow_sub_le (u v : C) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : ℕ) : ‖u ^ i - v ^ i‖ ≤ ‖u - v‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc ‖u ^ (i+1) - v ^ (i+1)‖ = ‖u * (u ^ i - v ^ i) + (u - v) * v ^ i‖ := by congr 1; ring
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ih)
          (by rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv))

theorem norm_pow_prime_sub_le (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (u v : C) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hd : ‖u - v‖ ≤ (l : ℝ)⁻¹) : ‖u ^ l - v ^ l‖ ≤ (l : ℝ)⁻¹ * ‖u - v‖ := by
  have e : u ^ l - v ^ l = (∑ i ∈ Finset.range l, (u ^ i * v ^ (l - 1 - i) - v ^ (l - 1))) * (u - v)
      + (l : C) * v ^ (l - 1) * (u - v) := by
    rw [← geom_sum₂_mul u v l, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hs : ‖∑ i ∈ Finset.range l, (u ^ i * v ^ (l - 1 - i) - v ^ (l - 1))‖ ≤ ‖u - v‖ :=
    norm_finsetSum_le_of_forall_le _ _ _ (norm_nonneg _) fun i hi => by
      have hi' : i ≤ l - 1 := by have := Finset.mem_range.1 hi; omega
      have : u ^ i * v ^ (l - 1 - i) - v ^ (l - 1) = (u ^ i - v ^ i) * v ^ (l - 1 - i) := by
        rw [sub_mul, ← pow_add, Nat.add_sub_cancel' hi']
      rw [this, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
        (pow_sub_le u v hu hv i)
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, mul_comm]; gcongr
  · rw [norm_mul, norm_mul, norm_pow, hl]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hv)) (norm_nonneg _)

theorem norm_pow_prime_pow_sub_le₂ (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (u v : C) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (m : ℕ)
    (hd : ‖u - v‖ ≤ (l : ℝ)⁻¹) : ‖u ^ l ^ m - v ^ l ^ m‖ ≤ ((l : ℝ) ^ (m + 1))⁻¹ := by
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  induction m with
  | zero => simpa using hd
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul]
    have h1 : ‖u ^ l ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    have h2 : ‖v ^ l ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
    have h3 : ((l : ℝ) ^ (m + 1))⁻¹ ≤ (l : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (le_self_pow₀ l1 (by omega))
    calc _ ≤ (l : ℝ)⁻¹ * ‖u ^ l ^ m - v ^ l ^ m‖ := norm_pow_prime_sub_le hl _ _ h1 h2 (ih.trans h3)
      _ ≤ (l : ℝ)⁻¹ * ((l : ℝ) ^ (m + 1))⁻¹ := by gcongr
      _ = ((l : ℝ) ^ (m + 1 + 1))⁻¹ := by rw [pow_succ _ (m + 1)]; ring

variable {B : Type} [Field B] [CharP B l] {O : ValuationSubring B} {sh : B →*₀ C} {θ : WittVector l O →+* C}

theorem tilt_exists_pow_prime_pow_root (hT : IsTiltOf O sh θ) (n : ℕ) (a : B) : ∃ b : B, b ^ l ^ n = a := by
  induction n generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := hT.perf.2 a
    obtain ⟨b, hb⟩ := ih c
    exact ⟨b, by rw [pow_succ, pow_mul, hb]; exact hc⟩

theorem norm_root (n : ℕ) {a b : B} (h : b ^ l ^ n = a) : ‖sh b‖ ^ l ^ n = ‖sh a‖ := by
  rw [← h, map_pow, norm_pow]

theorem rev (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) {a b : B} (ha : ‖sh a‖ ≤ 1)
    (hb : ‖sh b‖ ≤ 1) : ‖sh (a - b)‖ ≤ max ‖sh a - sh b‖ (l : ℝ)⁻¹ := by
  have h1 := add_gen hT hl (a - b) b
  rw [sub_add_cancel] at h1
  have h2 : ‖sh (a - b)‖ ≤ 1 := (norm_sharp_sub_le_max₂ hT hl a b).trans (max_le ha hb)
  have h3 : ‖sh a - sh (a - b) - sh b‖ ≤ (l : ℝ)⁻¹ :=
    h1.trans (mul_le_of_le_one_right (by positivity) (max_le h2 hb))
  calc ‖sh (a - b)‖ = ‖(sh a - sh b) + -(sh a - sh (a - b) - sh b)‖ := by congr 1; ring
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ _ := by rw [norm_neg]; exact max_le_max le_rfl h3

theorem cts (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) {a b : B} (ha : ‖sh a‖ ≤ 1)
    (hb : ‖sh b‖ ≤ 1) (m : ℕ) (hd : ‖sh (a - b)‖ ≤ ((l : ℝ)⁻¹) ^ l ^ m) :
    ‖sh a - sh b‖ ≤ ((l : ℝ) ^ (m + 1))⁻¹ := by
  have hlm : l ^ m ≠ 0 := pow_ne_zero m (Fact.out : l.Prime).ne_zero
  obtain ⟨a', ha'⟩ := tilt_exists_pow_prime_pow_root hT m a
  obtain ⟨b', hb'⟩ := tilt_exists_pow_prime_pow_root hT m b
  have hd' : (a' - b') ^ l ^ m = a - b := by rw [sub_pow_char_pow, ha', hb']
  have na : ‖sh a'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hlm).1 ((norm_root (sh := sh) m ha').trans_le ha)
  have nb : ‖sh b'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hlm).1 ((norm_root (sh := sh) m hb').trans_le hb)
  have nd : ‖sh (a' - b')‖ ≤ (l : ℝ)⁻¹ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hlm).1 ((norm_root (sh := sh) m hd').trans_le hd)
  have hl1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have close : ‖sh a' - sh b'‖ ≤ (l : ℝ)⁻¹ := by
    have h1 := add_gen hT hl (a' - b') b'
    rw [sub_add_cancel] at h1
    calc ‖sh a' - sh b'‖ = ‖(sh a' - sh (a' - b') - sh b') + sh (a' - b')‖ := by congr 1; ring
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := max_le (h1.trans (mul_le_of_le_one_right (by positivity) (max_le (nd.trans hl1) nb))) nd
  have := norm_pow_prime_pow_sub_le₂ hl (sh a') (sh b') na nb m close
  rwa [← map_pow, ← map_pow, ha', hb'] at this

theorem norm_sharp_sub_le_of_roots (hT : IsTiltOf O sh θ) (hl : ‖(l : C)‖ = (l : ℝ)⁻¹) (m : ℕ) {a b a' b' : B}
    (ha' : a' ^ l ^ m = a) (hb' : b' ^ l ^ m = b) (ha : ‖sh a‖ ≤ 1) (hb : ‖sh b‖ ≤ 1)
    (hc : ‖sh a' - sh b'‖ ≤ (l : ℝ)⁻¹) : ‖sh (a - b)‖ ≤ ((l : ℝ)⁻¹) ^ l ^ m := by
  have hlm : l ^ m ≠ 0 := pow_ne_zero m (Fact.out : l.Prime).ne_zero
  have na : ‖sh a'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hlm).1 ((norm_root (sh := sh) m ha').trans_le ha)
  have nb : ‖sh b'‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hlm).1 ((norm_root (sh := sh) m hb').trans_le hb)
  have h1 : ‖sh (a' - b')‖ ≤ (l : ℝ)⁻¹ := (rev hT hl na nb).trans (max_le hc le_rfl)
  have hd' : (a' - b') ^ l ^ m = a - b := by rw [sub_pow_char_pow, ha', hb']
  rw [← norm_root (sh := sh) m hd']
  exact pow_le_pow_left₀ (norm_nonneg _) h1 _

end PadicSections.G.TiltAlgebraicClosedness

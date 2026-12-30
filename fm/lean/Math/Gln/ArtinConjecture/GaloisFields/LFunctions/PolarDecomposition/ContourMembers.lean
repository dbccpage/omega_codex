import Gln.ArtinConjecture.GaloisFields.LFunctions.PolarDecomposition.Conjugation
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base}

def EntriesInBox (P : B.Form → Prop) (A D Hh : ℝ) (l : List (Ptc B)) : Prop :=
  (∀ a ∈ l, P a.1 ∧ |a.2.re| ≤ A ∧ |a.2.im| ≤ 3 * Hh) ∧
  (∀ a ∈ l, ∀ a' ∈ l, |(a'.2 - a.2).re| ≤ D ∧ |(a'.2 - a.2).im| ≤ 7 * Hh)
def IsSingletonOrDistinctPair (l : List (Ptc B)) : Prop := (∃ a, l = [a]) ∨ ∃ a a', l = [a, a'] ∧ a.1 ≠ a'.1

theorem map_ok {P : B.Form → Prop} {A D Hh : ℝ} {l : List (Ptc B)} (hP : ∀ π, P (B.star π) ↔ P π)
    (h : EntriesInBox P A D Hh l) (sg : Bool) (k : Fin 4) : EntriesInBox P A D Hh (l.map (mp sg k)) := by
  constructor
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2, h3⟩ := h.1 a₀ ha₀
    refine ⟨?_, ?_, ?_⟩
    · cases sg <;> simp [mp, hP, h1]
    · simpa [mp, abs_re_tf] using h2
    · simpa [mp, abs_im_tf] using h3
  · intro a ha a' ha'
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    obtain ⟨a₀', ha₀', rfl⟩ := List.mem_map.1 ha'
    obtain ⟨h1, h2⟩ := h.2 a₀ ha₀ a₀' ha₀'
    simp only [mp]
    rw [← fourfoldTransform_sub, abs_re_tf, abs_im_tf]
    exact ⟨h1, h2⟩

theorem Shp_map_mp (hst : ∀ π : B.Form, B.star (B.star π) = π) {l : List (Ptc B)} (h : IsSingletonOrDistinctPair l) (sg : Bool) (k : Fin 4) :
    IsSingletonOrDistinctPair (l.map (mp sg k)) := by
  rcases h with ⟨a, rfl⟩ | ⟨a, a', rfl, hne⟩
  · exact Or.inl ⟨_, rfl⟩
  · refine Or.inr ⟨_, _, rfl, ?_⟩
    cases sg
    · simpa [mp] using hne
    · simp only [mp, if_true]
      intro h; apply hne; rw [← hst a.1, h, hst]

variable (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem rpow_neg_eq_iota_pow (hL : 0 < W.𝓛 i) (k : ℕ) : W.𝓛 i ^ (-(k : ℝ)) = W.ι i ^ k := by
  rw [Real.rpow_neg hL.le, Real.rpow_natCast, TowerWithFamilies.ι, one_div, inv_pow]

theorem re_nonpos_of_couple (hW : W.Ax c) {π π' : B.Form} {z : ℂ} (h : Couple W c i π π' z) : z.re ≤ 0 := by
  by_contra hz
  rw [not_le] at hz
  obtain ⟨hne, hp, hp', h0, -, -⟩ := h
  have := hW.a4.eq π π' hp.1 hp'.1 z hz
  simp only [TowerWithFamilies.DL, hne, if_false, D] at this
  rw [h0] at this
  exact Complex.exp_ne_zero _ this.symm

theorem entriesInBox_mems_and_Shp (hW : W.Ax c) (hL : 0 < W.𝓛 i) (hι1 : W.ι i ≤ 1) (hH : 0 ≤ W.H c i) {M : Set B.Form} {ξ : KindPoint B}
    (hξ : OnC W c i M ξ) :
    EntriesInBox (W.Pool c i) (W.ι i + W.ι i ^ 4) (W.ι i ^ 5) (W.H c i) (kindPointMembers ξ) ∧ IsSingletonOrDistinctPair (kindPointMembers ξ) := by
  obtain ⟨κ, s⟩ := ξ
  obtain ⟨hK, t, ht, hξe⟩ := hξ
  simp only [pt, Prod.mk.injEq, true_and] at hξe
  subst hξe
  have hι : 0 < W.ι i := by rw [TowerWithFamilies.ι]; positivity
  have h4 : W.𝓛 i ^ (-4 : ℝ) = W.ι i ^ 4 := by rw [← rpow_neg_eq_iota_pow W i hL 4]; norm_num
  have h5 : W.𝓛 i ^ (-5 : ℝ) = W.ι i ^ 5 := by rw [← rpow_neg_eq_iota_pow W i hL 5]; norm_num
  have h54 : W.ι i ^ 5 ≤ W.ι i ^ 4 := pow_le_pow_of_le_one hι.le hι1 (by norm_num)
  cases κ with
  | inl π =>
    simp only [rng, Set.mem_Icc] at ht
    have hta : |t| ≤ 3 * W.H c i := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    refine ⟨⟨fun a ha => ?_, fun a ha a' ha' => ?_⟩, Or.inl ⟨_, rfl⟩⟩
    · simp only [kindPointMembers, List.mem_singleton] at ha
      subst ha
      refine ⟨hK, ?_, by simpa using hta⟩
      by_cases hM : π ∈ M
      · simp only [hM, if_true, h4, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self, add_zero]
        rw [abs_of_nonneg (by positivity)]
      · simp only [hM, if_false, add_zero, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self]
        rw [abs_of_nonneg hι.le]; have : 0 ≤ W.ι i ^ 4 := by positivity
        linarith
    · simp only [kindPointMembers, List.mem_singleton] at ha ha'
      subst ha ha'
      simp only [sub_self, zero_re, zero_im, abs_zero]
      exact ⟨by positivity, by positivity⟩
  | inr x =>
    obtain ⟨π, π', z⟩ := x
    obtain ⟨hc, hM⟩ := hK
    have hz0 := re_nonpos_of_couple W c i hW hc
    obtain ⟨hne, hp, hp', h0, hzr, hzi⟩ := hc
    rw [h5] at hzr
    simp only [rng, Set.mem_setOf_eq] at ht
    refine ⟨⟨fun a ha => ?_, fun a ha a' ha' => ?_⟩, Or.inr ⟨_, _, rfl, hne⟩⟩
    · simp only [kindPointMembers, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · refine ⟨hp, ?_, by simpa using ht.1⟩
        simp only [add_zero, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self]
        rw [abs_of_nonneg hι.le]; have : 0 ≤ W.ι i ^ 4 := by positivity
        linarith
      · refine ⟨hp', ?_, by simpa using ht.2⟩
        simp only [add_zero, sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self]
        rw [abs_of_nonneg (by linarith)]
        linarith
    · simp only [kindPointMembers, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha ha'
      have hzre : |z.re| ≤ W.ι i ^ 5 := abs_le.2 ⟨hzr, by linarith [pow_pos hι 5]⟩
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · simp only [sub_self, zero_re, zero_im, abs_zero]; exact ⟨by positivity, by positivity⟩
      · simp only [sub_sub_cancel_left, neg_re, neg_im, abs_neg]; exact ⟨hzre, hzi⟩
      · simp only [sub_sub_cancel]; exact ⟨hzre, hzi⟩
      · simp only [sub_self, zero_re, zero_im, abs_zero]; exact ⟨by positivity, by positivity⟩

end ArtinGaloisProofs.ContourPairFactorBound

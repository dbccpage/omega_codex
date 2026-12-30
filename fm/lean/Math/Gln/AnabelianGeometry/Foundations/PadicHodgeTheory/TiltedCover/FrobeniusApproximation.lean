import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.Statement
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section CvA
theorem norm_sub_le_max_of_ultrametric₂ {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] (x y : V) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _
variable {S T : Type} [NormedCommRing S] [NormedCommRing T] [IsUltrametricDist T]

theorem approximateHom_norm_map_pow_sub_le {s : S → T} {ρ : ℝ} (hs : IsApproximateHom s ρ) (hρ : ρ ≤ 1) {c : S} (hc : ‖c‖ ≤ 1) (hcn : ∀ n : ℕ, ‖c ^ n‖ ≤ 1) :
    ∀ n : ℕ, ‖s (c ^ n) - s c ^ n‖ ≤ ρ := by
  have hsc : ‖s c‖ ≤ 1 := ((hs.2 c c hc hc).1).trans (max_le hc hρ)
  intro n
  induction n with
  | zero => simpa using hs.1
  | succ n ih =>
    have h1 := (hs.2 (c ^ n) c (hcn n) hc).2.2
    have e : s (c ^ (n + 1)) - s c ^ (n + 1) = (s (c ^ n * c) - s (c ^ n) * s c) + (s (c ^ n) - s c ^ n) * s c := by
      rw [pow_succ, pow_succ]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (s (c ^ n) - s c ^ n), norm_nonneg (s c)]

theorem approximateHom_norm_sub_le_max₂ [IsUltrametricDist S] {s : S → T} {ρ : ℝ} (hs : IsApproximateHom s ρ) {x y : S} (hx : ‖x‖ ≤ 1) (hxy : ‖x - y‖ ≤ 1) :
    ‖s x - s y‖ ≤ max ‖x - y‖ ρ := by
  have hy : ‖y‖ ≤ 1 := by
    have : y = x - (x - y) := by ring
    rw [this]; exact (norm_sub_le_max_of_ultrametric₂ _ _).trans (max_le hx hxy)
  have h1 := (hs.2 (x - y) y hxy hy).2.1
  have h2 := (hs.2 (x - y) y hxy hy).1
  simp only [sub_add_cancel] at h1
  have e : s x - s y = (s x - s (x - y) - s y) + s (x - y) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans (le_max_right _ _)) h2)
end CvA

section CvB
variable {S B : Type} [NormedCommRing S] [IsUltrametricDist S] [NormedField B] [IsUltrametricDist B]

theorem one_le_norm_sub_one₂ {w : B} (hw : ‖w‖ < 1) : 1 ≤ ‖w - 1‖ := by
  by_contra h
  push Not at h
  have := norm_sub_le_max_of_ultrametric₂ w (w - 1)
  rw [sub_sub_cancel, norm_one] at this
  exact absurd this (not_le.2 (max_lt hw h))

theorem norm_sub_le_of_frobenius_fixed {l m : ℕ} [Fact l.Prime] [CharP B l] (hm : 0 < m) {s : S → B} {ρ : ℝ} (hs : IsApproximateHom s ρ) (hρ : ρ < 1)
    {c : S} (hc : ‖c‖ ≤ 1) (hcn : ∀ n : ℕ, ‖c ^ n‖ ≤ 1) (hcq : ‖c ^ l ^ m - c‖ ≤ ρ) {t : B} (ht : t ^ l ^ m = t)
    (hct : ‖s c - t‖ < 1) : ‖s c - t‖ ≤ ρ := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hq : 2 ≤ l ^ m := hl2.trans (Nat.le_self_pow hm.ne' l)
  have h1 : ‖s (c ^ l ^ m) - s c ^ l ^ m‖ ≤ ρ := approximateHom_norm_map_pow_sub_le hs hρ.le hc hcn _
  have h2 : ‖s (c ^ l ^ m) - s c‖ ≤ ρ := (approximateHom_norm_sub_le_max₂ hs (hcn _) (hcq.trans hρ.le)).trans (max_le hcq le_rfl)
  have h3 : ‖s c ^ l ^ m - s c‖ ≤ ρ := by
    have e : s c ^ l ^ m - s c = -(s (c ^ l ^ m) - s c ^ l ^ m) + (s (c ^ l ^ m) - s c) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg]; exact h1) h2)
  have hu : (s c - t) ^ l ^ m - (s c - t) = s c ^ l ^ m - s c := by
    rw [sub_pow_char_pow, ht]; ring
  have hpow : ‖(s c - t) ^ (l ^ m - 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hct (by omega)
  have hfac : (s c - t) ^ l ^ m - (s c - t) = (s c - t) * ((s c - t) ^ (l ^ m - 1) - 1) := by
    have : (s c - t) ^ l ^ m = (s c - t) * (s c - t) ^ (l ^ m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  have h4 := one_le_norm_sub_one₂ hpow
  have h5 : ‖s c - t‖ ≤ ‖(s c - t) ^ l ^ m - (s c - t)‖ := by
    rw [hfac, norm_mul]; nlinarith [norm_nonneg (s c - t)]
  rw [hu] at h5
  linarith
end CvB
end PadicSections.G.LocalCurveModels

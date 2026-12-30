import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime]

theorem padic_norm_normalized : NormalizedValueCondition p (NormedField.toAbsoluteValue (Qb p)) :=
  ⟨fun a b => IsUltrametricDist.norm_add_le_max a b, fun _ => rfl⟩

theorem norm_coeff_mul_pow_le_abs_aeval₂ {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ} (h : NormalizedValueCondition p ν) {x : B} {ρ Z : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hZ : 1 ≤ Z) (hx : ν x ≤ Z) (hr : ∀ c : Qb p, ρ ≤ ν (x - algebraMap _ B c))
    {f : (Qb p)[X]} (hf : f ≠ 0) (i : ℕ) : ‖f.coeff i‖ * (ρ / Z) ^ f.natDegree ≤ ν (aeval x f) := by
  obtain ⟨μ, l, hμ, e, hl⟩ := h6_fac f hf
  have hZ0 : 0 < Z := by linarith
  have h1 := pow_le_val_normalizedFactorProd (ν := ν) (x := x) (div_pos hρ hZ0).le l fun z _ => div_le_val_normalizedFactor h hρ hρ1 hZ hx hr z
  have e2 : ν (aeval x f) = ‖μ‖ * ν (normalizedFactorProd x l) := by
    conv_lhs => rw [e]
    rw [map_mul, aeval_C, map_mul, h.2, aeval_listPolynomial]
  rw [e2, ← hl]
  exact mul_le_mul (h6_fac_le e i) h1 (pow_nonneg (div_pos hρ hZ0).le _) (norm_nonneg _)

theorem norm_sub_eq_of_norm_lt₂ {a b : Qb p} (h : ‖b‖ < ‖a‖) : ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg,
    max_eq_left h.le]

private theorem norm_list_prod_sub_le_one (α : Qb p) (hα : ‖α‖ ≤ 1) (s : List (Qb p)) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    ‖(s.map (fun z => α - z)).prod‖ ≤ 1 := by
  induction s with
  | nil => simp
  | cons z t ih =>
    rw [List.map_cons, List.prod_cons, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (ih fun y hy => hs y (List.mem_cons_of_mem _ hy))
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hα (by rw [norm_neg]; exact hs z List.mem_cons_self))

private theorem one_le_norm_list_prod_sub (α : Qb p) (hα : 1 < ‖α‖) (s : List (Qb p)) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    1 ≤ ‖(s.map (fun z => α - z)).prod‖ ∧ (s ≠ [] → 1 < ‖(s.map (fun z => α - z)).prod‖) := by
  induction s with
  | nil => simp
  | cons z t ih =>
    have h1 := (ih fun y hy => hs y (List.mem_cons_of_mem _ hy)).1
    have h2 : 1 < ‖((z :: t).map (fun z => α - z)).prod‖ := by
      rw [List.map_cons, List.prod_cons, norm_mul, norm_sub_eq_of_norm_lt₂ (lt_of_le_of_lt (hs z List.mem_cons_self) hα)]
      nlinarith
    exact ⟨h2.le, fun _ => h2⟩

private theorem one_le_norm_sub_of_norm_list_prod_eq_one (α : Qb p) (hα : ‖α‖ ≤ 1) (s : List (Qb p)) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (hp : ‖(s.map (fun z => α - z)).prod‖ = 1) : ∀ z ∈ s, 1 ≤ ‖α - z‖ := by
  induction s with
  | nil => simp
  | cons y t ih =>
    have ht := fun z hz => hs z (List.mem_cons_of_mem y hz)
    rw [List.map_cons, List.prod_cons, norm_mul] at hp
    have h1 := norm_list_prod_sub_le_one α hα t ht
    have h2 := norm_list_prod_sub_le_one α hα [y] (fun z hz => hs z (by rw [List.mem_singleton.1 hz]; exact List.mem_cons_self))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h2
    have h3 : 1 ≤ ‖α - y‖ := by nlinarith [norm_nonneg (α - y), norm_nonneg (t.map (fun z => α - z)).prod]
    have h4 : ‖(t.map (fun z => α - z)).prod‖ = 1 := by
      refine le_antisymm h1 ?_
      nlinarith [norm_nonneg (α - y), norm_nonneg (t.map (fun z => α - z)).prod]
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact h3
    · exact ih ht h4 z hz'

private theorem monic_and_natDegree_list_prod_X_sub_C (s : List (Qb p)) :
    (s.map (fun z => X - C z)).prod.Monic ∧ (s.map (fun z => X - C z)).prod.natDegree = s.length := by
  induction s with
  | nil => simp
  | cons z t ih =>
    rw [List.map_cons, List.prod_cons]
    refine ⟨(monic_X_sub_C z).mul ih.1, ?_⟩
    rw [(monic_X_sub_C z).natDegree_mul ih.1, natDegree_X_sub_C, ih.2, List.length_cons, add_comm]

theorem exists_norm_le_one_forall_one_le_norm_sub (l : List (Qb p)) : ∃ α : Qb p, ‖α‖ ≤ 1 ∧ ∀ z ∈ l, 1 ≤ ‖α - z‖ := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : List (Qb p), ∀ z, z ∈ s ↔ z ∈ l ∧ ‖z‖ ≤ 1 :=
    ⟨l.filter (fun z => ‖z‖ ≤ 1), fun z => by simp [List.mem_filter]⟩
  have hs1 : ∀ z ∈ s, ‖z‖ ≤ 1 := fun z hz => ((hs z).1 hz).2
  have big : ∀ α : Qb p, ‖α‖ ≤ 1 → ∀ z ∈ l, z ∉ s → 1 ≤ ‖α - z‖ := by
    intro α hα z hz hzs
    have hz1 : 1 < ‖z‖ := by
      by_contra hc
      exact hzs ((hs z).2 ⟨hz, not_lt.1 hc⟩)
    rw [← norm_neg, neg_sub, norm_sub_eq_of_norm_lt₂ (lt_of_le_of_lt hα hz1)]
    exact hz1.le
  by_cases hn : s = []
  · exact ⟨0, by simp, fun z hz => big 0 (by simp) z hz (by rw [hn]; simp)⟩
  · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root ((s.map (fun z => X - C z)).prod - C 1) (by
      intro h0
      have := natDegree_eq_of_degree_eq_some h0
      rw [natDegree_sub_C, (monic_and_natDegree_list_prod_X_sub_C s).2] at this
      exact hn (List.length_eq_zero_iff.1 this))
    have hp : (s.map (fun z => α - z)).prod = 1 := by
      have h1 : eval α (s.map (fun z => X - C z)).prod = 1 := by
        have := hα
        rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this
        exact this
      rw [← h1, eval_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro z _
      simp
    have hα1 : ‖α‖ ≤ 1 := by
      by_contra hc
      have := (one_le_norm_list_prod_sub α (not_le.1 hc) s hs1).2 hn
      rw [hp, norm_one] at this
      exact lt_irrefl _ this
    refine ⟨α, hα1, fun z hz => ?_⟩
    by_cases hzs : z ∈ s
    · exact one_le_norm_sub_of_norm_list_prod_eq_one α hα1 s hs1 (by rw [hp, norm_one]) z hzs
    · exact big α hα1 z hz hzs

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H

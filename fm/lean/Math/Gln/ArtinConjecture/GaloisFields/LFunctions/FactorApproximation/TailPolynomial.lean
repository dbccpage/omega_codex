import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.DuhamelFormula
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SourceFactorBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Base}
namespace Env
variable (E : Env B)

include E in
lemma bar_inj : Function.Injective (bar : B.P → B.P) :=
  Function.Involutive.injective fun p => ((E.hM B.toPlaces E.hB).1 p).1

abbrev σ (ν : B.P →₀ ℕ) : B.P →₀ ℕ := Finsupp.mapDomain bar ν
include E in
lemma σ_inj : Function.Injective (σ : (B.P →₀ ℕ) → B.P →₀ ℕ) := Finsupp.mapDomain_injective E.bar_inj
include E in
lemma fact_σ (ν : B.P →₀ ℕ) : fact (σ ν) = fact ν := Finsupp.prod_mapDomain_index_inj E.bar_inj
include E in
lemma len_σ (ν : B.P →₀ ℕ) : len (σ ν) = len ν := by
  refine (Finsupp.prod_mapDomain_index_inj E.bar_inj).trans (Finsupp.prod_congr fun p _ => ?_)
  rw [((E.hM B.toPlaces E.hB).1 p).2.1]
include E in
lemma mono_pair {l β v : B.P → ℂ} (h : ∀ p, l p = β p * v (bar p)) (ν : B.P →₀ ℕ) :
    mono l ν = mono β ν * mono v (σ ν) := by
  have : mono v (σ ν) = mono (fun p => v (bar p)) ν := Finsupp.prod_mapDomain_index_inj E.bar_inj
  rw [this]
  simp [mono, Finsupp.prod, h, mul_pow, Finset.prod_mul_distrib]

def coef (β : B.P → ℂ) (t : ℂ) (x : B.P × (B.P →₀ ℕ)) : ℂ :=
  t ^ dg x.2 * (β x.1 * mono β x.2 * (Real.sqrt (fact (x.2 + e1 x.1)) : ℂ) / (fact x.2 : ℂ))

def gp (β : B.P → ℂ) (t : ℂ) : (B.P →₀ ℕ) →₀ ℂ :=
  ∑ x ∈ E.G, Finsupp.single (σ (x.2 + e1 x.1)) (coef β t x)

lemma ev_gp_eq_gT {l β v : B.P → ℂ} (hl : E.Supp l) (h : ∀ p, l p = β p * v (bar p)) (t : ℂ) :
    A6.ev (E.gp β t) v = A6.gT l E.Y t := by
  rw [E.gT_eq_sum_term hl, A6.ev, gp, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  have hs : (Real.sqrt (fact (x.2 + e1 x.1)) : ℂ) ≠ 0 := by
    have := fact_pos (x.2 + e1 x.1)
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast this : (0 : ℝ) < fact (x.2 + e1 x.1))).ne'
  have hf : (fact x.2 : ℂ) ≠ 0 := by exact_mod_cast (fact_pos x.2).ne'
  have hm := E.mono_pair h (x.2 + e1 x.1)
  simp only [mono_add, mono_e1] at hm
  rw [E.fact_σ, coef, term]
  field_simp
  linear_combination -(t ^ dg x.2) * hm

lemma len_bounds_of_mem_support_gp (β : B.P → ℂ) (t : ℂ) : ∀ ν ∈ (E.gp β t).support, E.Y ≤ len ν ∧ (len ν : ℝ) ≤ E.Y * E.Y := by
  intro ν hν
  obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hν)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx')
  obtain ⟨⟨h1, h2⟩, h3⟩ := E.mem_iff_le_cutoff_and_cutoff_lt_len_add.1 hx
  rw [E.len_σ]
  refine ⟨h3.le, ?_⟩
  rw [len_add, len_e1, Nat.cast_mul]
  exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (le_trans zero_le_one E.hY)

lemma gsq_gp_le_exp_sum_norm_sq {β : B.P → ℂ} (hβ : E.Supp β) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    A6.gsq (E.gp β t) ≤ Real.exp (4 * ∑ p ∈ E.P, ‖β p‖ ^ 2) := by
  set I := E.G.image fun x => x.2 + e1 x.1 with hI
  have hsup : (E.gp β t).support ⊆ I.image σ := by
    intro ν hν
    obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hν)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hx')
    exact Finset.mem_image.2 ⟨x.2 + e1 x.1, by rw [hI]; exact Finset.mem_image.2 ⟨x, hx, rfl⟩, rfl⟩
  set w : B.P → ℂ := fun p => ((4 * ‖β p‖ ^ 2 : ℝ) : ℂ) with hw
  have hw0 : ∀ p ∉ E.P, w p = 0 := fun p hp => by simp [hw, hβ p hp]
  have hb : ∀ ν ∈ I, ‖E.gp β t (σ ν)‖ ^ 2 ≤ ‖mono w ν‖ / (fact ν : ℝ) := by
    intro ν _
    set F := E.G.filter (fun x => x.2 + e1 x.1 = ν)
    have hf : (0 : ℝ) < fact ν := by exact_mod_cast fact_pos ν
    have e : E.gp β t (σ ν) = ∑ x ∈ F, coef β t x := by
      simp only [gp, Finsupp.finsetSum_apply, Finsupp.single_apply, E.σ_inj.eq_iff, F, Finset.sum_filter]
    have hx : ∀ x ∈ F, ‖coef β t x‖ ≤ (ν x.1 : ℝ) * (‖mono β ν‖ * Real.sqrt (fact ν) / (fact ν : ℝ)) := by
      intro x hx
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hx
      rw [coef, norm_mul, norm_pow]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)) (le_of_eq ?_)
      simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mono_add, mono_e1, fact_add_e1]
      simp [e1]
      field_simp
    have hinj : Set.InjOn Prod.fst (F : Set (B.P × (B.P →₀ ℕ))) := by
      intro x hx y hy hxy
      refine Prod.ext hxy ?_
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      rw [← hy', hxy] at hx'
      exact add_right_cancel hx'
    have hsum : (∑ x ∈ F, (ν x.1 : ℝ)) ≤ (2 : ℝ) ^ dg ν := by
      rw [← Finset.sum_image (f := fun p => (ν p : ℝ)) hinj]
      have h1 : F.image Prod.fst ⊆ ν.support := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        rw [← (Finset.mem_filter.1 hx).2]
        simp [e1]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => Nat.cast_nonneg _) ?_
      have h2 : (dg ν : ℝ) ≤ (2 : ℝ) ^ dg ν := by exact_mod_cast Nat.lt_two_pow_self.le
      simpa [dg, Finsupp.sum] using h2
    rw [e]
    have hA : ‖∑ x ∈ F, coef β t x‖ ≤ (2 : ℝ) ^ dg ν * (‖mono β ν‖ * Real.sqrt (fact ν) / (fact ν : ℝ)) := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hx) ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (by positivity)
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hA 2) (le_of_eq ?_)
    have hwn : ‖mono w ν‖ = (4 : ℝ) ^ dg ν * ‖mono β ν‖ ^ 2 := by
      simp [mono, dg, hw, Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_pow, pow_right_comm]
    rw [hwn, mul_pow, div_pow, mul_pow, Real.sq_sqrt hf.le, ← pow_mul, mul_comm (dg ν) 2, pow_mul]
    norm_num
    field_simp
  have h0 : ∀ p ∉ E.P, ‖w p‖ = 0 := fun p hp => by simp [hw0 p hp]
  have h := ((E.hM B.toPlaces E.hB).2.2.2.2.2.2.2 w (summable_of_ne_finset_zero h0)).2
  rw [tsum_eq_sum h0] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsup fun _ _ _ => sq_nonneg _) ?_
  rw [Finset.sum_image fun _ _ _ _ hab => E.σ_inj hab]
  refine le_trans (Finset.sum_le_sum hb) (le_trans (sum_le_hasSum I (fun μ _ => by positivity) h) (le_of_eq ?_))
  rw [Finset.mul_sum]
  simp [hw]

end Env
end ArtinGaloisProofs.SourceFactorBound

import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.FamilyMoments
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.PoissonHalfPlane
import Gln.ArtinConjecture.GaloisFields.LFunctions.Moments.DirichletPolynomialTerms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology MeasureTheory Complex
open scoped Classical Real
noncomputable section
namespace ArtinGaloisProofs.e_moments
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] [IsCMField k]

def upto (Tw : Tower k) (Y : ℝ) : Finset (PS Tw) := (finite_primePowerPairs_le Tw Y).toFinset

theorem mem_upto (Tw : Tower k) (Y : ℝ) (p : PS Tw) : p ∈ upto Tw Y ↔ 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y :=
  Set.Finite.mem_toFinset _

theorem hp_eq (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t : Tw.Dat) (u : ℂ) :
    hp Tw Δ 0 Y t u = ∑ p ∈ upto Tw Y, bb Tw Δ u p * (ps (t p.1) p.2 - mu p.1.1 p.2) := by
  rw [hp, finsum_mem_eq_finite_toFinset_sum _ ((finite_primePowerPairs_le Tw Y).subset fun p hp => ⟨hp.1, hp.2.2⟩)]
  refine Finset.sum_congr ?_ fun p _ => by rw [bb, div_mul_eq_mul_div]
  ext p
  simp only [mem_upto, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, pow_pos (q_pos p.1.1) _, h.2⟩⟩

theorem differencePolynomial_eq_sub (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) (u : ℂ) :
    hd Tw Δ Y t t' u = hp Tw Δ 0 Y t u - hp Tw Δ 0 Y t' u := by
  rw [hd, finsum_mem_eq_finite_toFinset_sum _ (finite_primePowerPairs_le Tw Y), hp_eq, hp_eq, upto, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_mul_cpow_eq_polynomialWeight_mul_sub, ← mul_sub, sub_sub_sub_cancel_right]

theorem hp_diff (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t : Tw.Dat) : Differentiable ℂ (hp Tw Δ 0 Y t) := by
  rw [funext (hp_eq Tw Δ Y t)]
  refine Differentiable.fun_sum fun p hp => (Differentiable.mul_const ?_ _)
  have hm : (p.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ((mem_upto Tw Y p).1 hp).1.ne'
  have hq : ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (q_pos p.1.1).ne'
  unfold bb
  refine (differentiable_const _).div (Differentiable.const_mul ?_ _) fun x => mul_ne_zero hm (by simp [cpow_eq_zero_iff, hq])
  exact ((differentiable_id.const_add _).const_mul _).const_cpow (Or.inl hq)

theorem hp_bdd (Tw : Tower k) (Δ : Dat k) (Y β : ℝ) (t : Tw.Dat) :
    ∃ B, ∀ z : ℂ, 0 ≤ z.re → ‖hp Tw Δ 0 Y t (z - β)‖ ≤ B :=
  ⟨∑ p ∈ upto Tw Y, ‖bb Tw Δ (-(β : ℂ)) p‖ * ‖ps (t p.1) p.2 - mu p.1.1 p.2‖, fun z hz => by
    rw [hp_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_polynomialWeight_antitone _ _ (by simpa using hz) p) (norm_nonneg _)⟩

end ArtinGaloisProofs.e_moments

namespace ArtinGalois.FamilyMoments
open ArtinGalois.InducedDatumApproximation ArtinGalois.FieldTowers ArtinGalois.Pair ArtinGaloisProofs.e_moments

theorem nMoments_holds : NMoments := by
  intro hW k _ _ hk Δ ϑ β A hβ h8 hB hS hA
  obtain ⟨N₀, h0⟩ := hW k hk Δ ϑ β A hβ h8 hB hS hA
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨g₀, hg⟩ := h0 N hN
  refine ⟨g₀, fun Tw hTN hgap δ hδ w₀ m₀ hw₀ hm₀ hΔ => ?_⟩
  obtain ⟨C', c, hc, hWt⟩ := hg Tw hTN hgap δ hδ
  set q₀ : ℝ := RamanujanSelberg.q w₀ ^ m₀ with hq₀
  have hfin : {p : PS Tw.toTower | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = q₀}.Finite :=
    (finite_primePowerPairs_le Tw.toTower q₀).subset fun p hp => ⟨hp.1, hp.2.le⟩
  set b : PS Tw.toTower → ℂ := fun p => Δ p.1.1 p.2 / ((p.2 : ℂ) * ((RamanujanSelberg.q p.1.1 ^ ((p.2 : ℝ) / 2) : ℝ) : ℂ)) with hb
  obtain ⟨c', hc', e₀, he⟩ := hWt hfin.toFinset b q₀ (c / 4) (fun p hp => hfin.mem_toFinset.1 hp)
    ⟨(⟨w₀, hw₀⟩, m₀), hfin.mem_toFinset.2 ⟨hm₀, rfl⟩, div_ne_zero hΔ (mul_ne_zero (Nat.cast_ne_zero.2 hm₀.ne')
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (q_pos w₀) _).ne'))⟩ (by positivity)
  set C := max C' 0 + 1 with hC
  have hC0 : 0 < C := by positivity
  set L : ℝ := 2 * (C * π) / c with hL'
  have hL0 : 0 < L := by positivity
  refine ⟨2 * (L + 1 / (β / 2)) * (1 + β), c', hc', e₀, fun e hee 𝒢 h𝒢 hcard => ?_⟩
  obtain ⟨m, hm0, hmc, hsq', hconc⟩ := he e hee 𝒢 h𝒢 hcard
  set Y := Tw.X e ^ ((A : ℝ) / 2) with hY
  set g : Tw.Dat → ℂ → ℂ := fun t z => hp Tw.toTower Δ 0 Y t (z - β) with hg'
  have hsq : ∀ y : ℝ, ∑ t ∈ 𝒢, m t * ‖g t (y * I)‖ ^ 2 ≤ C := fun y =>
    (hsq' _ (by simp)).trans (by linarith [le_max_left C' 0])
  have gd : ∀ t, Differentiable ℂ (g t) := fun t =>
    (hp_diff Tw.toTower Δ Y t).comp (differentiable_id.sub_const _)
  set J : Tw.Dat → ℝ := fun t => ∫ y : ℝ, ‖g t (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹ with hJ
  have gi : ∀ t, Integrable fun y : ℝ => ‖g t (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹ := fun t => by
    obtain ⟨B, hB'⟩ := hp_bdd Tw.toTower Δ Y β t
    refine integrable_inv_one_add_sq.bdd_mul (c := B ^ 2)
      ((((gd t).continuous.comp (by fun_prop)).norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB' _ (by simp)) 2
  have hJ0 : ∀ t, 0 ≤ J t := fun t => integral_nonneg fun y => by positivity
  have hJsum : ∑ t ∈ 𝒢, m t * J t ≤ C * π := by
    simp only [hJ, ← MeasureTheory.integral_const_mul]
    rw [← integral_finsetSum 𝒢 fun t _ => (gi t).const_mul _]
    rw [show C * π = ∫ y : ℝ, C * (1 + y ^ 2)⁻¹ by rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]]
    refine integral_mono (integrable_finsetSum _ fun t _ => (gi t).const_mul _)
      (integrable_inv_one_add_sq.const_mul _) fun y => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsq y) (by positivity)
  set G := 𝒢.filter fun t => J t ≤ L with hG
  have hGc : c / 2 ≤ ∑ t ∈ G, m t := by
    have h1 : (∑ t ∈ 𝒢 with ¬J t ≤ L, m t) * L ≤ C * π := by
      refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun t => ¬J t ≤ L) 𝒢)
        fun t _ _ => mul_nonneg (hm0 t) (hJ0 t)).trans hJsum)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht =>
        mul_le_mul_of_nonneg_left (not_le.1 (Finset.mem_filter.1 ht).2).le (hm0 t)
    have h2 : ∑ t ∈ G, m t + ∑ t ∈ 𝒢 with ¬J t ≤ L, m t = ∑ t ∈ 𝒢, m t :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have h3 : C * π = c / 2 * L := by rw [hL']; field_simp
    rw [h3] at h1
    have := le_of_mul_le_mul_right h1 hL0
    linarith
  obtain ⟨t', ht', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := G) (f := m) (by linarith)
  have hex : ∃ t ∈ G,
      c' < ‖∑ p ∈ hfin.toFinset, b p * ps (t p.1) p.2 - ∑ p ∈ hfin.toFinset, b p * ps (t' p.1) p.2‖ := by
    by_contra hcon
    push Not at hcon
    have h4 : ∑ t ∈ G, m t ≤ c / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => Finset.mem_filter.2 ⟨Finset.filter_subset _ _ ht, hcon t ht⟩) fun t _ _ => hm0 t).trans (hconc _)
    linarith
  obtain ⟨t, ht, hct⟩ := hex
  refine ⟨t, Finset.filter_subset _ _ ht, t', Finset.filter_subset _ _ ht', fun u hu => ?_, ?_⟩
  · have hz : β / 2 ≤ (u + β).re := by simp; linarith
    have hb1 : ∀ s ∈ G, ‖hp Tw.toTower Δ 0 Y s u‖ ≤ (1 + ‖u + β‖) * (L + 1 / (β / 2)) := by
      intro s hs'
      obtain ⟨B, hB'⟩ := hp_bdd Tw.toTower Δ Y β s
      have := half_bound (gd s) hB' (half_pos hβ) hz
      simp only [hg', add_sub_cancel_right] at this
      exact this.trans (mul_le_mul_of_nonneg_left (add_le_add (Finset.mem_filter.1 hs').2 le_rfl) (by positivity))
    have hn : 1 + ‖u + β‖ ≤ (1 + β) * (1 + ‖u‖) := by
      have := norm_add_le u (β : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hβ.le] at this
      nlinarith [norm_nonneg u]
    rw [differencePolynomial_eq_sub]
    have hP : 0 ≤ L + 1 / (β / 2) := by positivity
    refine (norm_sub_le _ _).trans ((add_le_add (hb1 t ht) (hb1 t' ht')).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hn hP]
  · refine hct.le.trans (le_of_eq ?_)
    rw [coN, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    simp only [co, hb]
    ring

end ArtinGalois.FamilyMoments

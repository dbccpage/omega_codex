import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.MajorantTail
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

def LocalExponentBound (v : B.V) (M ϑ : ℝ) : ℝ := (∑' p, om v M ϑ p) * ((W.N : ℝ) + 1) + (∑' p, om v M ϑ p * om v M ϑ p) / 2

theorem loc_A (hAx : B.toPlaces.HasBoundedNormMultiplicity) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) (i : W.Fam) (v : B.V) (t : ℝ)
    (a : B.P → ℂ) (ha : ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) (h : grp W.n (B.split v)) :
    ‖LocalGroupFactor W i v (part 0 t a) h‖ ≤ Real.exp (LocalExponentBound W v M ϑ) := by
  unfold LocalGroupFactor
  rw [eulerProduct_eq_exp_eulerProductExponent, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  exact Ex_bound W i (summable_om hAx v hM hϑ) (om_nonneg_of_nonneg v hM) (om_bar_eq v M ϑ) _ (loc_part_le v a ha hM t) _

theorem loc_cau (hAx : B.toPlaces.HasBoundedNormMultiplicity) {M ϑ : ℝ} (hM : 0 ≤ M) (hϑ : 0 < ϑ) (i : W.Fam) (v : B.V)
    (s : Set (B.P → ℂ)) (hs : ∀ a ∈ s, ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-ϑ / 2)) :
    ∀ δ > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ t' ≥ T, ∀ a ∈ s, ∀ h,
      ‖LocalGroupFactor W i v (part 0 t a) h - LocalGroupFactor W i v (part 0 t' a) h‖ ≤ δ := by
  intro δ hδ
  have hω := summable_om hAx v hM hϑ
  have hω0 := om_nonneg_of_nonneg v (ϑ := ϑ) hM
  set R := LocalExponentBound W v M ϑ
  set K1 : ℝ := ((W.N : ℝ) + 1 + M) * 2 with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set δ1 : ℝ := min 1 (δ / (2 * Real.exp R)) with hδ1
  have hδ10 : 0 < δ1 := lt_min one_pos (by positivity)
  obtain ⟨T, hT⟩ := tail_small hω hω0 (δ1 / (K1 + 1)) (by positivity)
  refine ⟨T, fun t ht t' ht' a ha h => ?_⟩
  set d : B.P → ℝ := fun p => 2 * (if (T : ℝ) < nm p then om v M ϑ p else 0) with hd
  have htail := hT T le_rfl
  have hgs : Summable fun p => if (T : ℝ) < nm p then om v M ϑ p else 0 :=
    Summable.of_nonneg_of_le (fun p => by split_ifs <;> simp [hω0 p]) (fun p => by split_ifs <;> simp [hω0 p]) hω
  have hds : Summable d := hgs.mul_left 2
  have hd0 : ∀ p, 0 ≤ d p := fun p => by simp only [hd]; split_ifs <;> simp [hω0 p]
  have hdb : ∀ p, d (bar p) = d p := fun p => by simp only [hd, primePowerNorm_bar, om_bar_eq]
  have hsumd : ∑' p, d p = 2 * ∑' p, (if (T : ℝ) < nm p then om v M ϑ p else 0) := tsum_mul_left
  have hcc : ∀ p, ‖loc v (part 0 t a) p - loc v (part 0 t' a) p‖ ≤ d p := by
    intro p
    by_cases hp : (T : ℝ) < nm p
    · have e1 := loc_part_le v a (hs a ha) hM t p
      have e2 := loc_part_le v a (hs a ha) hM t' p
      simp only [hd, if_pos hp]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [not_lt] at hp
      have hpos : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (one_le_place_norm hAx p)
      have q1 : part 0 (t : ℝ) a p = a p := by
        simp only [part]; rw [if_pos ⟨by exact_mod_cast hpos, hp.trans (by exact_mod_cast ht)⟩]
      have q2 : part 0 (t' : ℝ) a p = a p := by
        simp only [part]; rw [if_pos ⟨by exact_mod_cast hpos, hp.trans (by exact_mod_cast ht')⟩]
      simp only [loc, q1, q2, sub_self, norm_zero]
      exact hd0 p
  have hEx := Ex_diff W i hω hω0 (om_bar_eq v M ϑ) M hM (majorant_le_const hAx v hM hϑ) hds hd0 hdb _ _
    (loc_part_le v a (hs a ha) hM t) (loc_part_le v a (hs a ha) hM t') hcc (associatedPoint W v h)
  have hsmall : ((W.N : ℝ) + 1 + M) * ∑' p, d p ≤ δ1 := by
    rw [hsumd]
    have : K1 * (δ1 / (K1 + 1)) ≤ δ1 := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc ((W.N : ℝ) + 1 + M) * (2 * ∑' p, (if (T : ℝ) < nm p then om v M ϑ p else 0))
        = K1 * ∑' p, (if (T : ℝ) < nm p then om v M ϑ p else 0) := by rw [hK1]; ring
      _ ≤ K1 * (δ1 / (K1 + 1)) := mul_le_mul_of_nonneg_left htail hK10
      _ ≤ δ1 := this
  have hw : ‖EulerProductExponent W i (loc v (part 0 t' a)) (associatedPoint W v h)‖ ≤ R :=
    Ex_bound W i hω hω0 (om_bar_eq v M ϑ) _ (loc_part_le v a (hs a ha) hM t') _
  have h1 : ‖EulerProductExponent W i (loc v (part 0 t a)) (associatedPoint W v h) - EulerProductExponent W i (loc v (part 0 t' a)) (associatedPoint W v h)‖ ≤ δ1 :=
    hEx.trans hsmall
  unfold LocalGroupFactor
  rw [eulerProduct_eq_exp_eulerProductExponent, eulerProduct_eq_exp_eulerProductExponent]
  refine (exp_lip _ _ R hw (h1.trans (min_le_left _ _))).trans ?_
  have h2 : δ1 ≤ δ / (2 * Real.exp R) := min_le_right _ _
  calc 2 * Real.exp R * ‖EulerProductExponent W i (loc v (part 0 t a)) (associatedPoint W v h) - EulerProductExponent W i (loc v (part 0 t' a)) (associatedPoint W v h)‖
      ≤ 2 * Real.exp R * (δ / (2 * Real.exp R)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = δ := by field_simp

end ArtinGaloisProofs.FactorizationOverPlaces

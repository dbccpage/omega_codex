import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.LocalExponentSum
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section expo
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)
  (hM : MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity)

def cut (s : ℝ) : Finset B.P := (((hM _ hP).2.1 s).1).toFinset

include hM hP in
theorem mem_cut (s : ℝ) (p : B.P) : p ∈ cut hM hP s ↔ (nm p : ℝ) ≤ s := by simp [cut]

include hM hP in
theorem part_at (s : ℝ) (a : B.P → ℂ) (p : B.P) : part 0 s a p = if (nm p : ℝ) ≤ s then a p else 0 := by
  have h2 := ((hM _ hP).1 p).2.2.2
  have h0 : (0 : ℝ) < nm p := by exact_mod_cast (by omega : 0 < nm p)
  simp only [part, h0, true_and]

include hM hP in
theorem tsum_part1 (s : ℝ) (f g : B.P → ℂ) : ∑' p, part 0 s f p * g p = ∑ p ∈ cut hM hP s, f p * g p := by
  rw [tsum_eq_sum (s := cut hM hP s) fun p hp => by
    rw [part_at hM hP, if_neg ((mem_cut hM hP s p).not.1 hp), zero_mul]]
  exact Finset.sum_congr rfl fun p hp => by rw [part_at hM hP, if_pos ((mem_cut hM hP s p).1 hp)]

include hM hP in
theorem tsum_part2 (s : ℝ) (f : B.P → ℂ) : pr (part 0 s f) (part 0 s f) = ∑ p ∈ cut hM hP s, f p * f (bar p) := by
  unfold pr
  rw [tsum_part1 hM hP]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb : nm (bar p) = nm p := ((hM _ hP).1 p).2.1
  rw [part_at hM hP, if_pos (by rw [hb]; exact (mem_cut hM hP s p).1 hp)]

include hM hP in
theorem sum_swap (s : ℝ) (f g : B.P → ℂ) :
    ∑ p ∈ cut hM hP s, f p * g (bar p) = ∑ p ∈ cut hM hP s, g p * f (bar p) := by
  have hbar : ∀ p, bar (bar p) = p := fun p => ((hM _ hP).1 p).1
  have hnb : ∀ p, nm (bar p) = nm p := fun p => ((hM _ hP).1 p).2.1
  refine Finset.sum_nbij' bar bar (fun p hp => ?_) (fun p hp => ?_) (fun p _ => hbar p) (fun p _ => hbar p)
    (fun p _ => ?_)
  · rw [mem_cut hM hP, hnb]; exact (mem_cut hM hP s p).1 hp
  · rw [mem_cut hM hP, hnb]; exact (mem_cut hM hP s p).1 hp
  · rw [hbar, mul_comm]

include hM hP in
theorem expo (e₂ s : ℝ) (z : W.Pt i) (u : ℂ) (t : LineParameters h)
    (hs : Summable fun p => W.φ p * az W ψ (lz W i t) (bar p)) :
    pr W.φ (az W ψ (lz W i t)) + WeightExpansionGrouping.TruncatedThetaExponent W c i ψ e₂ s z u t - WeightExpansionGrouping.TruncatedPhiExponent W c i e₂ s z (u + lυ W i u t) =
      ∑' p, LocalExponent W c i ψ e₂ s z u t p := by
  set H : B.P → ℂ := fun p => LocalExponent W c i ψ e₂ s z u t p - W.φ p * az W ψ (lz W i t) (bar p) with hH
  have hH0 : ∀ p ∉ cut hM hP s, H p = 0 := fun p hp => by
    simp only [hH, LocalExponent, if_neg ((mem_cut hM hP s p).not.1 hp), add_zero, sub_self]
  have hHs : Summable H := (hasSum_sum_of_ne_finset_zero hH0).summable
  have e1 : ∑' p, LocalExponent W c i ψ e₂ s z u t p = pr W.φ (az W ψ (lz W i t)) + ∑ p ∈ cut hM hP s, H p := by
    have e0 : ∑' p, H p = ∑ p ∈ cut hM hP s, H p := tsum_eq_sum hH0
    rw [← e0, pr, ← hs.tsum_add hHs]
    exact tsum_congr fun p => by simp only [hH]; ring
  rw [e1]
  have hsw := sum_swap hM hP s (Θφ W i u t) (Θψ W i ψ u t)
  have key : ∑ p ∈ cut hM hP s, (Θφ W i u t p + Θψ W i ψ u t p) * (Θφ W i u t (bar p) + Θψ W i ψ u t (bar p)) =
      ∑ p ∈ cut hM hP s, (Θφ W i u t p * Θφ W i u t (bar p) + 2 * (Θφ W i u t p * Θψ W i ψ u t (bar p)) +
          Θψ W i ψ u t p * Θψ W i ψ u t (bar p)) := by
    calc _ = ∑ p ∈ cut hM hP s, (Θφ W i u t p * Θφ W i u t (bar p) + 2 * (Θφ W i u t p * Θψ W i ψ u t (bar p)) +
            Θψ W i ψ u t p * Θψ W i ψ u t (bar p)) +
          (∑ p ∈ cut hM hP s, Θψ W i ψ u t p * Θφ W i u t (bar p) -
            ∑ p ∈ cut hM hP s, Θφ W i u t p * Θψ W i ψ u t (bar p)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hsw, sub_self, add_zero]
  simp only [WeightExpansionGrouping.TruncatedThetaExponent, WeightExpansionGrouping.TruncatedPhiExponent, tsum_part1 hM hP, tsum_part2 hM hP, Pi.add_apply]
  have e2 : ∑ p ∈ cut hM hP s, H p = ∑ p ∈ cut hM hP s, (Θφ W i u t p + Θψ W i ψ u t p) * WeightExpansionGrouping.ell W c i e₂ z p -
      (∑ p ∈ cut hM hP s, (Θφ W i u t p * Θφ W i u t (bar p) + 2 * (Θφ W i u t p * Θψ W i ψ u t (bar p)) +
          Θψ W i ψ u t p * Θψ W i ψ u t (bar p))) / 2 -
      ∑ p ∈ cut hM hP s, sh W.φ (u + lυ W i u t) p * WeightExpansionGrouping.ell W c i e₂ z p +
      (∑ p ∈ cut hM hP s, sh W.φ (u + lυ W i u t) p * sh W.φ (u + lυ W i u t) (bar p)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => by
      simp only [hH, LocalExponent, if_pos ((mem_cut hM hP s p).1 hp)]; ring
  rw [e2, key]
  ring
end expo

end ArtinGaloisProofs.WeightFactorizationAssembly

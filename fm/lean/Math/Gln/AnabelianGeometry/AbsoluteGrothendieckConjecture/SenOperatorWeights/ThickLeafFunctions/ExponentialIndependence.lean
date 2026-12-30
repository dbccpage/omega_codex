import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Slices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialSmallDisc

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
open AbsoluteGrothendieck.L0 (es Conv)
variable [IsUltrametricDist CC] [CharZero CC]

theorem sum_filter_expSeries_mul_eq_zero [DecidableEq CC] (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {ι : Type} (s : Finset ι)
    (y : ι → Fin (m + 1) → CC) (g : ι → PS m CC) (hg : ∀ a ∈ s, MvPowerSeries.IsRestricted r (g a))
    (i : Fin (m + 1)) (hy : ∀ a ∈ s, ∀ b ∈ s, y a i ≠ y b i → expConvergenceRadius p < r i * ‖y a i - y b i‖)
    (h0 : ∑ a ∈ s, ex (y a) * g a = 0) (c : CC) :
    ∑ a ∈ s.filter (fun a => y a i = c), ex (y a) * g a = 0 := by
  let G : CC → PS m CC := fun c => ∑ a ∈ s.filter (fun a => y a i = c), ex (Function.update (y a) i 0) * g a
  have hG : ∀ c, ∑ a ∈ s.filter (fun a => y a i = c), ex (y a) * g a = ex (Pi.single i c) * G c := fun c => by
    simp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, expSeries_mul_expSeries]
    congr 2
    funext k
    by_cases hk : k = i
    · subst hk; simp [(Finset.mem_filter.mp ha).2]
    · simp [hk]
  have hsum : ∑ c ∈ s.image (fun a => y a i), ex (Pi.single i c) * G c = 0 := by
    rw [← h0, ← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image fun a => y a i) (g := fun a => y a i)
      (fun a ha => Finset.mem_image_of_mem _ ha)]
    exact Finset.sum_congr rfl fun c _ => (hG c).symm
  by_cases hc : c ∈ s.image (fun a => y a i)
  · rw [hG, eq_zero_of_coordinateSlice_eq_zero i (f := G c) fun J hJ => ?_, mul_zero]
    refine W71.Fn.fn_indep hL (hr i) _ (s.image fun a => y a i) le_rfl id (fun c => coordinateSlice i J (G c))
      (fun c _ => ?_) (fun c hc c' hc' hne => ?_) ?_ c hc
    · simp only [G]
      rw [coordinateSlice_sum]
      refine W71.Fn.fn_conv_sum (hr i).le _ _ fun a ha => ?_
      rw [sl_mul_free i J hJ fun I hI => ?_]
      · exact W71.Fn.fn_conv_sum (hr i).le _ _ fun q _ => W71.Fn.fn_conv_mul (hr i).le (W71.Fn.fn_conv_C _)
          (coordinateSlice_converges hr i _ (hg a (Finset.mem_filter.mp ha).1))
      · rw [GaussPointLeaf.coeff_expSeries]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hI])
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc'
      exact hy a ha b hb hne
    · have := congrArg (coordinateSlice i J) hsum
      rw [coordinateSlice_sum] at this
      simp only [sl_mul_ex i J hJ] at this
      refine this.trans ?_
      ext n; simp [sl_coeff]
  · refine Finset.sum_eq_zero fun a ha => absurd ?_ hc
    exact Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

theorem eq_zero_of_sum_expSeries_mul_eq_zero (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i) {ι : Type} (s : Finset ι)
    (y : ι → Fin (m + 1) → CC) (g : ι → PS m CC) (hg : ∀ a ∈ s, MvPowerSeries.IsRestricted r (g a))
    (hy : ∀ i, ∀ a ∈ s, ∀ b ∈ s, y a i ≠ y b i → expConvergenceRadius p < r i * ‖y a i - y b i‖)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, y a = y b → a = b)
    (h0 : ∑ a ∈ s, ex (y a) * g a = 0) : ∀ a ∈ s, g a = 0 := by
  classical
  intro a ha
  have key : ∀ S : Finset (Fin (m + 1)),
      ∑ b ∈ s.filter (fun b => ∀ i ∈ S, y b i = y a i), ex (y b) * g b = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert i S _ ih =>
      have := sum_filter_expSeries_mul_eq_zero hL hr _ y g (fun b hb => hg b (Finset.mem_filter.mp hb).1) i
        (fun b hb c hc => hy i b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1) ih (y a i)
      rw [Finset.filter_filter] at this
      rw [← this]
      refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
      simp only [Finset.forall_mem_insert, and_comm]
  have e : s.filter (fun b => ∀ i ∈ Finset.univ, y b i = y a i) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
    exact ⟨fun hb => hinj b hb.1 a ha (funext hb.2), fun hb => by subst hb; exact ⟨ha, fun _ => rfl⟩⟩
  have := key Finset.univ
  rw [e, Finset.sum_singleton] at this
  exact (mul_eq_zero.mp this).resolve_left (GaussPointLeaf.expSeries_ne_zero₂ _)
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm

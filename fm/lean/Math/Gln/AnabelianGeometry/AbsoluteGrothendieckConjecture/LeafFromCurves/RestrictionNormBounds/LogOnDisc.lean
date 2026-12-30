import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Monomials

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem subst_OP (hsub : SubAuxiliaryStatement) {r : ℝ} (hr0 : 0 < r) {n : ℕ}
    (hl : ∀ j, IsRestricted (fun _ : Fin S.g => r) (primePowLogFamily D n j) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (primePowLogFamily D n j) ≤ S.rad j) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    IsRestricted (fun _ : Fin S.g => r) (subst (primePowLogFamily D n) f) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (subst (primePowLogFamily D n) f) ≤ S.gauss f :=
  hsub Cp (Fin S.g) (Fin S.g) S.rad (fun _ => r) (primePowLogFamily D n) f
    (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) (fun _ => hr0) (constantCoeff_primePowLogFamily D n) (fun j => (hl j).1)
    (fun j => (hl j).2) (Subring.mem_inf.1 hf).1

theorem sig_small (hds : D.Pds) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j, IsRestricted (fun _ : Fin S.g => r) (primePowLogFamily D n j) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (primePowLogFamily D n j) ≤ S.rad j := by
  have hl : ∀ j, IsRestricted (fun _ : Fin S.g => r) (D.l j) := fun j => hds.2.2.2.2.2 r hr0 hr1 j
  set M : ℝ := ∑ j, polyradiusGaussNorm (fun _ : Fin S.g => r) (D.l j) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => polyradiusGaussNorm_nonneg _ _
  have hMj : ∀ j, polyradiusGaussNorm (fun _ : Fin S.g => r) (D.l j) ≤ M := fun j =>
    Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin S.g => r) (D.l j))
      (fun j _ => polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ j)
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty S.rad with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).2 fun j _ => AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S j
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hm0 (by linarith : (0 : ℝ) < M + 1)) hq1
  refine ⟨N, fun n hn j => ⟨isRestricted.mul _ (isRestricted_C _ _) (hl j), ?_⟩⟩
  have hpn : ‖((p : Cp) ^ n)‖ = (p : ℝ)⁻¹ ^ n := by rw [norm_pow, S.norm_p]
  rw [primePowLogFamily, polyradiusGaussNorm_C_mul₂ _ _ (hl j) (fun _ => hr0), hpn]
  have h1 : (p : ℝ)⁻¹ ^ n ≤ (p : ℝ)⁻¹ ^ N := pow_le_pow_of_le_one hq0 hq1.le hn
  have h2 : (p : ℝ)⁻¹ ^ N * (M + 1) ≤ m := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).1 hN
    linarith
  calc (p : ℝ)⁻¹ ^ n * polyradiusGaussNorm (fun _ : Fin S.g => r) (D.l j)
      ≤ (p : ℝ)⁻¹ ^ N * (M + 1) :=
        mul_le_mul h1 ((hMj j).trans (by linarith)) (polyradiusGaussNorm_nonneg _ _) (by positivity)
    _ ≤ m := h2
    _ ≤ S.rad j := Finset.inf'_le _ (Finset.mem_univ j)

end

end AbsoluteGrothendieck.TiltCurvesLeaf

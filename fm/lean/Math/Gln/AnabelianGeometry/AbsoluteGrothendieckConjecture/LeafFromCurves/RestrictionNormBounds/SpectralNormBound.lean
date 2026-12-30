import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.Regrouping

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA
  MvPowerSeries Finsupp

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem isRestricted_restriction_and_gaussNorm_le_qnorm (hsub : SubAuxiliaryStatement) (hu : D.Pua) (hk : D.RestrictionMapIdentities₂) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hl : ∀ j, IsRestricted (fun _ : Fin S.g => r) (primePowLogFamily D n j) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (primePowLogFamily D n j) ≤ S.rad j)
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (y : S.Ainf) (hy : y ∈ S.A n ⊤) :
    IsRestricted (fun _ : Fin S.g => r) (D.k n y) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (D.k n y) ≤ S.qnorm y := by
  have hrep : (tateRepresentatives S y).Nonempty := tateRepresentableSubring_rep S (A_le_R0 S n hy)
  obtain ⟨N, a, f, h, rfl⟩ := exists_eq_sum_fin_mono S n ⊤ hy
  obtain ⟨B, hBl, hkB, hOP⟩ := restriction_sum_mono_eq_sum_component D hk hT a f h
  rw [hkB]
  have hterm : ∀ b ∈ B,
      IsRestricted (fun _ : Fin S.g => r)
        (subst (primePowLogFamily D n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          D.ua ((p : ℚ_[p]) ^ n • b)) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r)
        (subst (primePowLogFamily D n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          D.ua ((p : ℚ_[p]) ^ n • b)) ≤ S.qnorm (∑ i, S.mono (a i) (f i)) := by
    intro b hb
    obtain ⟨h1, h2⟩ := subst_OP D hsub hr0 hl (hOP b hb)
    obtain ⟨h3, h4⟩ := isRestricted_unitSeries_and_gaussNorm_le_one D hu hr0 hr1 (prime_pow_smul_mem_lat_zero (hBl b hb))
    refine ⟨isRestricted.mul _ h1 h3, ?_⟩
    rw [polyradiusGaussNorm_mul (fun _ => hr0) h1 h3]
    calc _ ≤ S.gauss (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) * 1 :=
          mul_le_mul h2 h4 (polyradiusGaussNorm_nonneg _ _)
            (MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a)
      _ ≤ _ := by rw [mul_one]; exact componentOfRepresentative_le S b hrep
  exact ⟨restr_sum _ B _ fun b hb => (hterm b hb).1,
    polyradiusGaussNorm_sum_le_of_isRestricted (fun _ => hr0) B _ (fun b hb => (hterm b hb).1)
      (zero_le_qnorm S _) fun b hb => (hterm b hb).2⟩

theorem restrictionNormBounded_of_inheritsHypotheses (hsub : SubAuxiliaryStatement) (hN : W4Norm S) (hu : D.Pua) (hds : D.Pds) (hk : D.RestrictionMapIdentities₂) :
    D.RestrictionNormBounded := by
  intro r hr0 hr1
  obtain ⟨n0, hn0⟩ := hN.T_sub
  obtain ⟨N1, hN1⟩ := sig_small D hds hr0 hr1
  refine ⟨max n0 N1, fun n hn x hx => ?_⟩
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) :=
    fun a ha => S.lat_mono (le_of_max_le_left hn) (hn0 ha)
  have hl := hN1 n (le_of_max_le_right hn)
  have hb := fun y hy => isRestricted_restriction_and_gaussNorm_le_qnorm D hsub hu hk hr0 hr1 hl hT y hy
  refine ⟨(hb x hx).1, ?_⟩
  show polyradiusGaussNorm (fun _ : Fin S.g => r) (D.k n x) ≤ S.snorm x
  unfold W4Base.snorm
  refine le_ciInf fun m => ?_
  set Gx := polyradiusGaussNorm (fun _ : Fin S.g => r) (D.k n x) with hGx
  have hG0 : 0 ≤ Gx := polyradiusGaussNorm_nonneg _ _
  have hxm : x ^ (m + 1) ∈ S.A n ⊤ := Subring.pow_mem _ hx _
  have hkp : D.k n (x ^ (m + 1)) = (D.k n x) ^ (m + 1) := by
    rw [restriction_eq_logRestrictionRingHom, restriction_eq_logRestrictionRingHom, map_pow]
  have h1 : Gx ^ (m + 1) ≤ S.qnorm (x ^ (m + 1)) := by
    rw [hGx, ← gauss_pow_eq (fun _ => hr0) (hb x hx).1, ← hkp]
    exact (hb _ hxm).2
  have hexp : (1 / ((m : ℝ) + 1)) = (((m + 1 : ℕ) : ℝ))⁻¹ := by push_cast; ring
  rw [hexp]
  calc Gx = (Gx ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hG0 (Nat.succ_ne_zero m)).symm
    _ ≤ S.qnorm (x ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hG0 _) h1 (by positivity)

end

end AbsoluteGrothendieck.TiltCurvesLeaf

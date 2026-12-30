import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Regrouping

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem restr_sum {g : ℕ} (rh : Fin g → ℝ) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin g) Cp) (hF : ∀ i ∈ s, IsRestricted rh (F i)) :
    IsRestricted rh (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero (R := Cp) rh
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isRestricted.add _ (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem polyradiusGaussNorm_sum_le_of_isRestricted {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries (Fin g) Cp) (hF : ∀ i ∈ s, IsRestricted rh (F i))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, polyradiusGaussNorm rh (F i) ≤ M) :
    polyradiusGaussNorm rh (∑ i ∈ s, F i) ≤ M := by
  refine polyradiusGaussNorm_le_of_forall_le hM fun t => ?_
  have hw := polyradius_prod_pow_pos₂ hrh t
  rw [map_sum, ← le_div_iff₀ hw]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM hw.le) fun i hi => ?_
  rw [le_div_iff₀ hw]
  exact (norm_coeff_mul_le_polyradiusGaussNorm (hF i hi) t).trans (hb i hi)

theorem polyradiusGaussNorm_one {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    polyradiusGaussNorm rh (1 : MvPowerSeries (Fin g) Cp) = 1 := by
  classical
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_) ?_
  · rw [coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · have := norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_one (R := Cp) rh) 0
    simpa using this

theorem gauss_pow_eq {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {F : MvPowerSeries (Fin g) Cp} (hF : IsRestricted rh F) (m : ℕ) :
    polyradiusGaussNorm rh (F ^ m) = polyradiusGaussNorm rh F ^ m := by
  induction m with
  | zero => simp [polyradiusGaussNorm_one hrh]
  | succ m ih =>
    rw [pow_succ, polyradiusGaussNorm_mul hrh (isRestricted_pow_and_gaussNorm_pow_le₂ rh hrh hF m).1 hF, ih, pow_succ]

theorem gaussNorm_ainfExpMapScaled_le_qnorm (hM : IsUnit (multLeafLinMatrix S hgh).det) {c n : ℕ} (hcn : c ≤ n)
    (hNc : ∀ j i, (p : ℝ)⁻¹ ^ c * ‖multLeafLinMatrixInv S hgh j i‖ ≤ S.rad j)
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (y : S.Ainf) (hy : y ∈ S.A n ⊤) :
    IsRestricted (fun _ : Fin S.g => levelRadius p (n - c)) (ainfExpMapScaled S hgh n y) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c)) (ainfExpMapScaled S hgh n y) ≤ S.qnorm y := by
  have hr0 := levelRadius_pos₂ (p := p) (n - c)
  have hr1 := r_lt_one (p := p) (n - c)
  have hrep : (tateRepresentatives S y).Nonempty := tateRepresentableSubring_rep S (A_le_R0 S n hy)
  obtain ⟨N, a, f, h, rfl⟩ := exists_eq_sum_fin_mono S n ⊤ hy
  obtain ⟨B, _, hk, hOP⟩ := ainfExpMapScaled_eq_sum_components S hgh hM hT a f h
  rw [hk]
  have hterm : ∀ b ∈ B,
      IsRestricted (fun _ : Fin S.g => levelRadius p (n - c))
        (subst (scaledLogFamily S hgh n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • b)) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c))
        (subst (scaledLogFamily S hgh n) (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) *
          multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • b)) ≤ S.qnorm (∑ i, S.mono (a i) (f i)) := by
    intro b hb
    obtain ⟨h1, h2⟩ := gaussNorm_subst_scaledLogFamily_le_gauss S hgh hcn hNc (hOP b hb)
    obtain ⟨h3, h4⟩ := isRestricted_multLeafGroupElement_and_norm_le_one S hgh hr0 hr1 ((p : ℚ_[p]) ^ n • b)
    refine ⟨isRestricted.mul _ h1 h3, ?_⟩
    rw [polyradiusGaussNorm_mul (fun _ => hr0) h1 h3]
    calc _ ≤ S.gauss (componentOfRepresentative S b (∑ i, S.mono (a i) (f i))) * 1 :=
          mul_le_mul h2 h4 (polyradiusGaussNorm_nonneg _ _)
            (MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a)
      _ ≤ _ := by rw [mul_one]; exact componentOfRepresentative_le S b hrep
  exact ⟨restr_sum _ B _ fun b hb => (hterm b hb).1,
    polyradiusGaussNorm_sum_le_of_isRestricted (fun _ => hr0) B _ (fun b hb => (hterm b hb).1)
      (zero_le_qnorm S _) fun b hb => (hterm b hb).2⟩

theorem restriction_norm_le_spectral_norm (hM : linearFormMatrixIsUnit S hgh) : restrictionSpectralBound S hgh := by
  intro hd _ _ c n0 hsh n hn x hx
  obtain ⟨hNc, _, hcn0, hTn0⟩ := hsh
  have hcn : c ≤ n := hcn0.trans hn
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn (hTn0 ha)
  have hr0 := levelRadius_pos₂ (p := p) (n - c)
  have hb := fun y hy => gaussNorm_ainfExpMapScaled_le_qnorm S hgh (hM hd) hcn hNc hT y hy
  refine ⟨(hb x hx).1, ?_⟩
  show polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c)) (ainfExpMapScaled S hgh n x) ≤ S.snorm x
  unfold W4Base.snorm
  refine le_ciInf fun m => ?_
  set Gx := polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c)) (ainfExpMapScaled S hgh n x) with hGx
  have hG0 : 0 ≤ Gx := polyradiusGaussNorm_nonneg _ _
  have hxm : x ^ (m + 1) ∈ S.A n ⊤ := Subring.pow_mem _ hx _
  have hkp : ainfExpMapScaled S hgh n (x ^ (m + 1)) = (ainfExpMapScaled S hgh n x) ^ (m + 1) := by
    rw [ainfExpMapScaled_eq_restrictionRingHom, ainfExpMapScaled_eq_restrictionRingHom, map_pow]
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

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf

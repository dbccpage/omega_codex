import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.SectionGaussBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SpectralNormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Monomials


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.SpectralNormBound₂ AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

theorem snorm_jet_torsionCosetPullback_le_atEveryPrime (hp3 : 2 ≤ p) (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (hq : preservesLattice q)
    {m : ℕ} (ze : Fin h → ℂ_[p]) (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∃ k0 n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n → ∀ f : padicComplexPowerSeries p h,
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) →
        S.snorm (Y.jt n (torsionCosetPullback O Y q ze f)) ≤
          polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p (n + k0)) f := by
  classical
  obtain ⟨k0, hk0⟩ := exists_pow_smul_mem_T S (fun i : Fin h => cg_b O q i)
  obtain ⟨k1, -, hk1⟩ := rad_exists (p := p) hze (x := 0) (by norm_num)
  refine ⟨k0, max L.n0 k1, le_max_left _ _, fun n hn2 f hf => ?_⟩
  have hn : L.n0 ≤ n := (le_max_left _ _).trans hn2
  have hk1n : k1 ≤ n + k0 := by have := le_max_right L.n0 k1; omega
  have hrn := Y.rho_mem n
  have hrn0 : 0 < Y.rho n :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hrn.1
  have hrn1 : Y.rho n < 1 := hrn.2.1
  set ρ := torsionPointRadius p (n + k0) with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; unfold torsionPointRadius; positivity
  have hρ0 : 0 ≤ ρ := hρpos.le
  have hρz : ∀ i, ‖ze i - 1‖ ≤ ρ := fun i =>
    (hk1 i).trans (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.cyclotomicRadius_mono p k1 (n + k0) hk1n)
  set H := translateSubstHom O Y q ze hq with hHdef
  set g := taylorSeriesAt (fun i => ze i - 1) f with hgdef
  have hpull : torsionCosetPullback O Y q ze f = H g := torsionCosetPullback_eq_translateSubstHom O Y q ze hq f
  have hfρ : f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ := hf _ (torsionPointRadius_mem_admissibleNormRadii_atEveryPrime hp3 (n + k0))
  have hgρ := taylorSeriesAt_mem_and_gaussNorm_le hρpos le_rfl hρz hfρ
  obtain ⟨k2, hk2a, hk2b⟩ := rad_exists (p := p) hze hrn1
  have hgn : g ∈ tateAlgebraEqualRadius ℂ_[p] h (Y.rho n) :=
    (taylorSeriesAt_mem_and_gaussNorm_le hrn0 hk2a hk2b (hf _ (torsionPointRadius_mem_admissibleNormRadii_atEveryPrime hp3 k2))).1
  have hzt : ∀ i, torsionCosetSubst O Y q ze i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun i =>
    torsionCosetSubst_mem_tateAlgebra O Y q ze hq n i
  have hzR : ∀ i, Y.jt n (torsionCosetSubst O Y q ze i) ∈ tateRepresentableSubring S := fun i =>
    A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (hzt i))
  have hzρ : ∀ i, S.snorm (Y.jt n (torsionCosetSubst O Y q ze i)) ≤ ρ := fun i =>
    snorm_jt_torsionCosetSubst_le_atEveryPrime O Y q ze hp3 hq hze hk0 hn i
  set A := polyradiusGaussNorm (fun _ : Fin h => ρ) f with hA
  have hA0 : 0 ≤ A := MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)
  have hgA : ∀ I : Fin h →₀ ℕ, ‖coeff I g‖ * ∏ i, ρ ^ I i ≤ A := by
    intro I
    rw [← Finsupp.prod_fintype I (fun _ k => ρ ^ k) (fun _ => pow_zero _)]
    exact (MvPowerSeries.le_gaussNorm _ _ _
      (Filter.Tendsto.bddAbove_range_of_cofinite hgρ.1) I).trans hgρ.2
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hfin : {I : Fin h →₀ ℕ |
      ¬ (‖coeff I g‖ * I.prod (fun _ k => Y.rho n ^ k) < ε / 2)}.Finite :=
    Filter.eventually_cofinite.1 (hgn.eventually (gt_mem_nhds (half_pos hε)))
  set Fs := hfin.toFinset with hFs
  set N := ∑ I ∈ Fs, I.degree with hN
  have hbox : ∀ I ∈ Fs, I ∈ exponentBoxIic (m := h) N := by
    intro I hI
    apply mem_exponentBoxIic_of_degree_le
    rw [hN]
    exact Finset.single_le_sum (f := fun J => J.degree) (fun _ _ => Nat.zero_le _) hI
  set P : padicComplexPowerSeries p h := ∑ I ∈ exponentBoxIic (m := h) N, monomial I (coeff I g) with hP
  have hPt : ∀ r, P ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun r =>
    Subring.sum_mem _ fun I _ => der_mono_mem r I _
  have hcoeffP : ∀ J, coeff J P = if J ∈ exponentBoxIic (m := h) N then coeff J g else 0 := by
    intro J
    rw [hP, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hterm : ∀ I : Fin h →₀ ℕ,
      C (O.io (coeff I g)) * ∏ i, torsionCosetSubst O Y q ze i ^ I i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    fun I => mul_mem (C_mem_tateAlgebraEqualRadius _ _) (prod_mem fun i _ => pow_mem (hzt i) _)
  have hHP : H P = ∑ I ∈ exponentBoxIic (m := h) N,
      C (O.io (coeff I g)) * ∏ i, torsionCosetSubst O Y q ze i ^ I i := by
    rw [hP, map_sum]
    exact Finset.sum_congr rfl fun I _ => translateSubstHom_monomial O Y q ze hq I _
  have hjterm : ∀ I : Fin h →₀ ℕ, Y.jt n (C (O.io (coeff I g)) * ∏ i, torsionCosetSubst O Y q ze i ^ I i) =
      S.mono 0 (C (O.io (coeff I g))) * ∏ i, Y.jt n (torsionCosetSubst O Y q ze i) ^ I i := by
    intro I
    rw [Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ _) _ (prod_mem fun i _ => pow_mem (hzt i) _), Y.jt_C n hn,
      leaf_jt_prod Y hn _ _ (fun i _ => pow_mem (hzt i) _)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => leaf_jt_pow Y hn _ (hzt i) _
  have hjP : S.snorm (Y.jt n (H P)) ≤ A := by
    rw [hHP, leaf_jt_sum Y hn _ _ (fun I _ => hterm I)]
    refine (snorm_sum_le S _ _ (fun I _ => A_le_R0 S n
      (Y.levelRestriction_mem₂ n hn _ (hterm I))) hA0 (fun I _ => ?_)).1
    rw [hjterm, snorm_mono_C_mul, O.io_norm]
    have hpr := snorm_prod_pow_le_and_mem₂ S (fun i => Y.jt n (torsionCosetSubst O Y q ze i)) hzR hρ0 hzρ
      (fun i => I i) Finset.univ
    exact (mul_le_mul_of_nonneg_left hpr.1 (norm_nonneg _)).trans (hgA I)
  have hgp := gaussNorm_translateSubstHom_le O Y q ze hq hze hrn0 hrn1 (sub_mem hgn (hPt _))
  have hgtail : polyradiusGaussNorm (fun _ : Fin h => Y.rho n) (g - P) ≤ ε / 2 := by
    unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    refine Real.iSup_le (fun J => ?_) (half_pos hε).le
    simp only [map_sub, hcoeffP]
    split_ifs with hJ
    · simp only [sub_self, norm_zero, zero_mul]; exact (half_pos hε).le
    · simp only [sub_zero]
      have hJF : J ∉ Fs := fun hh => hJ (hbox J hh)
      rw [hFs, Set.Finite.mem_toFinset] at hJF
      simp only [Set.mem_ofPred_eq, not_not] at hJF
      exact hJF.le
  have htail : S.snorm (Y.jt n (H (g - P))) ≤ ε / 2 :=
    ((Y.levelRestriction_norm n hn _ hgp.1).trans hgp.2).trans hgtail
  have hPm := (gaussNorm_translateSubstHom_le O Y q ze hq hze hrn0 hrn1 (hPt (Y.rho n))).1
  have e0 : Y.jt n (H g) = Y.jt n (H P) + Y.jt n (H (g - P)) := by
    rw [← Y.jt_add n hn _ hPm _ hgp.1, ← map_add, add_sub_cancel]
  rw [hpull, e0]
  have hR1 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ hPm)
  have hR2 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ hgp.1)
  refine lt_of_le_of_lt ((snorm_add_le S hR1 hR2).trans (max_le_max hjP htail)) ?_
  rcases le_total A (ε / 2) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

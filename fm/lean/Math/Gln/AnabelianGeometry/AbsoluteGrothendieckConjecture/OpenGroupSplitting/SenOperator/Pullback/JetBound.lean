import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Derivation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

open AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Gen

variable (S : W4Base p Cp G)

end Gen

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem snorm_jet_iwasawaPullback_le_gaussNorm (hp3 : 3 ≤ p) (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) :
    ∃ k0 : ℕ, ∀ n, L.n0 ≤ n → ∀ f : padicComplexPowerSeries p (d + 1 + e),
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) →
        S.snorm (Y.jt n (iwasawaPullbackCp O Y f)) ≤
          polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p (n + k0)) f := by
  classical
  have hv0 : ∀ i : Fin (d + 1 + e), (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
    intro i j
    simp only [pow_zero]
    rw [Pi.single_apply]
    split_ifs <;> simp
  obtain ⟨k0, hk0⟩ := exists_forall_pow_smul_mem_T S
    (fun i : Fin (d + 1 + e) => (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h))
  refine ⟨k0, fun n hn f hf => ?_⟩
  have hrn := Y.rho_mem n
  have hrn0 : 0 < Y.rho n :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hrn.1
  have hrn1 : Y.rho n < 1 := hrn.2.1
  set ρ := torsionPointRadius p (n + k0) with hρdef
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; unfold torsionPointRadius; positivity
  have hzt : ∀ i, basisElementSubOne₂ O Y i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun i => by
    rw [← iwasawaPullbackCp_X]
    exact (gaussNorm_iwasawaPullbackCp_le O Y hrn0 hrn1 (der_X_mem _ i)).1
  have hjz : ∀ i, Y.jt n (basisElementSubOne₂ O Y i) =
      S.mono (((p : ℚ_[p]) ^ n)⁻¹ • (Pi.single (Fin.cast O.hh.symm i) 1 : padicRationalSpace p S.h)) 1 - 1 := by
    intro i
    have e1 : Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) = basisElementSubOne₂ O Y i + 1 := by
      rw [basisElementSubOne₂, sub_add_cancel]
    have h1 := Y.jt_add n hn _ (hzt i) 1 (one_mem _)
    rw [← e1, Y.levelRestriction_unit n hn _ (hv0 i), leaf_jt_one Y hn] at h1
    rw [h1]; ring
  have hzR : ∀ i, Y.jt n (basisElementSubOne₂ O Y i) ∈ tateRepresentableSubring S := fun i =>
    A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ (hzt i))
  have hzρ : ∀ i, S.snorm (Y.jt n (basisElementSubOne₂ O Y i)) ≤ ρ := fun i => by
    rw [hjz i]
    exact ((snorm_mono_sub_one_lt_levelRadius_of_mem_T S n k0 (hv0 i) (hk0 i)).le).trans (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.r_le_rho p hp3 (n + k0))
  have hfρ : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ρ := hf _ (rho_mem_admissibleNormRadii hp3 (n + k0))
  obtain ⟨m, hm⟩ := ((rho_tendsto_one (p := p)).eventually (le_mem_nhds hrn1)).exists
  have hfn : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (Y.rho n) :=
    (tate_restricted_of_radius_le_and_polyradiusGaussNorm_le hrn0 hm (hf _ (rho_mem_admissibleNormRadii hp3 m))).1
  set A := polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => ρ) f with hA
  have hA0 : 0 ≤ A := MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)
  have hgA : ∀ I : Fin (d + 1 + e) →₀ ℕ, ‖coeff I f‖ * ∏ i, ρ ^ I i ≤ A := by
    intro I
    rw [← Finsupp.prod_fintype I (fun _ k => ρ ^ k) (fun _ => pow_zero _)]
    exact MvPowerSeries.le_gaussNorm _ _ _ (Filter.Tendsto.bddAbove_range_of_cofinite hfρ) I
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hfin : {I : Fin (d + 1 + e) →₀ ℕ |
      ¬ (‖coeff I f‖ * I.prod (fun _ k => Y.rho n ^ k) < ε / 2)}.Finite :=
    Filter.eventually_cofinite.1 (hfn.eventually (gt_mem_nhds (half_pos hε)))
  set Fs := hfin.toFinset with hFs
  set N := ∑ I ∈ Fs, I.degree with hN
  have hbox : ∀ I ∈ Fs, I ∈ exponentBoxIic (m := d + 1 + e) N := by
    intro I hI
    apply mem_exponentBoxIic_of_degree_le
    rw [hN]
    exact Finset.single_le_sum (f := fun J => J.degree) (fun _ _ => Nat.zero_le _) hI
  set P : padicComplexPowerSeries p (d + 1 + e) := ∑ I ∈ exponentBoxIic (m := d + 1 + e) N, monomial I (coeff I f) with hP
  have hPt : ∀ r, P ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun r =>
    Subring.sum_mem _ fun I _ => der_mono_mem r I _
  have hcoeffP : ∀ J, coeff J P = if J ∈ exponentBoxIic (m := d + 1 + e) N then coeff J f else 0 := by
    intro J
    rw [hP, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hterm : ∀ I : Fin (d + 1 + e) →₀ ℕ,
      C (O.io (coeff I f)) * ∏ i, basisElementSubOne₂ O Y i ^ I i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun I =>
    mul_mem (C_mem_tateAlgebraEqualRadius _ _) (prod_mem fun i _ => pow_mem (hzt i) _)
  have hpullP : iwasawaPullbackCp O Y P =
      ∑ I ∈ exponentBoxIic (m := d + 1 + e) N, C (O.io (coeff I f)) * ∏ i, basisElementSubOne₂ O Y i ^ I i := by
    rw [← leafPullbackRingHom₂_apply, hP, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [monomial_eq_C_mul_prod_pow, map_mul, map_prod]
    simp only [map_pow, leafPullbackRingHom₂_apply, iwasawaPullbackCp_C, iwasawaPullbackCp_X]
  have hjterm : ∀ I : Fin (d + 1 + e) →₀ ℕ, Y.jt n (C (O.io (coeff I f)) * ∏ i, basisElementSubOne₂ O Y i ^ I i) =
      S.mono 0 (C (O.io (coeff I f))) * ∏ i, Y.jt n (basisElementSubOne₂ O Y i) ^ I i := by
    intro I
    rw [Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ _) _ (prod_mem fun i _ => pow_mem (hzt i) _), Y.jt_C n hn,
      leaf_jt_prod Y hn _ _ (fun i _ => pow_mem (hzt i) _)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => leaf_jt_pow Y hn _ (hzt i) _
  have hjP : S.snorm (Y.jt n (iwasawaPullbackCp O Y P)) ≤ A := by
    rw [hpullP, leaf_jt_sum Y hn _ _ (fun I _ => hterm I)]
    refine (snorm_sum_le S _ _ (fun I _ => A_le_R0 S n
      (Y.levelRestriction_mem₂ n hn _ (hterm I))) hA0 (fun I _ => ?_)).1
    rw [hjterm, snorm_mono_C_mul, O.io_norm]
    have hpr := snorm_prod_pow_le_prod_pow_and_mem S (fun i => Y.jt n (basisElementSubOne₂ O Y i)) hzR hρ0 hzρ (fun i => I i)
      Finset.univ
    exact (mul_le_mul_of_nonneg_left hpr.1 (norm_nonneg _)).trans (hgA I)
  have hgp := gaussNorm_iwasawaPullbackCp_le O Y hrn0 hrn1 (sub_mem hfn (hPt _))
  have hgtail : polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => Y.rho n) (f - P) ≤ ε / 2 := by
    unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    refine Real.iSup_le (fun J => ?_) (half_pos hε).le
    simp only [map_sub, hcoeffP]
    split_ifs with hJ
    · simp only [sub_self, norm_zero, zero_mul]; exact (half_pos hε).le
    · simp only [sub_zero]
      have hJF : J ∉ Fs := fun hh => hJ (hbox J hh)
      rw [hFs, Set.Finite.mem_toFinset] at hJF
      simp only [Set.mem_setOf_eq, not_not] at hJF
      exact hJF.le
  have htail : S.snorm (Y.jt n (iwasawaPullbackCp O Y (f - P))) ≤ ε / 2 :=
    ((Y.levelRestriction_norm n hn _ hgp.1).trans hgp.2).trans hgtail
  have hPm := (gaussNorm_iwasawaPullbackCp_le O Y hrn0 hrn1 (hPt (Y.rho n))).1
  have e0 : Y.jt n (iwasawaPullbackCp O Y f) = Y.jt n (iwasawaPullbackCp O Y P) + Y.jt n (iwasawaPullbackCp O Y (f - P)) := by
    rw [← Y.jt_add n hn _ hPm _ hgp.1, ← iwasawaPullbackCp_add, add_sub_cancel]
  rw [e0]
  have hR1 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ hPm)
  have hR2 := A_le_R0 S n (Y.levelRestriction_mem₂ n hn _ hgp.1)
  refine lt_of_le_of_lt ((snorm_add_le S hR1 hR2).trans (max_le_max hjP htail)) ?_
  rcases le_total A (ε / 2) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem h2b_fixQ (σ : padicInertiaSubgroup p) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] ℂ_[p] q = algebraMap ℚ_[p] ℂ_[p] q :=
  padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) q

theorem h2b_chi_conj (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicChar p (σ⁻¹ * τ * σ) = inertiaCyclotomicChar p τ := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (inertiaCyclotomicChar p τ), mul_assoc, inv_mul_cancel, mul_one]

theorem h2b_chiC_conj (σ τ : padicInertiaSubgroup p) : cyclotomicCharCp p (σ⁻¹ * τ * σ) = cyclotomicCharCp p τ := by
  unfold cyclotomicCharCp
  rw [h2b_chi_conj]

theorem h2b_e0 (σ : padicInertiaSubgroup p) (t : ℂ_[p]) :
    σ • t = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ t := rfl

section Lin

variable {I : Type} [Fintype I] [DecidableEq I] (U : padicInertiaSubgroup p → Matrix I I ℤ_[p])

theorem h2b_rho_add (σ : padicInertiaSubgroup p) (x y : I → ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p U) σ (x + y) = semilinearMatrixAction p (repMatrixComplexPadic p U) σ x + semilinearMatrixAction p (repMatrixComplexPadic p U) σ y := by
  funext i
  simp only [semilinearMatrixAction, tsum_fintype, Pi.add_apply, h2b_e0, map_add, mul_add,
    Finset.sum_add_distrib]

theorem h2b_rho_sub (σ : padicInertiaSubgroup p) (x y : I → ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p U) σ (x - y) = semilinearMatrixAction p (repMatrixComplexPadic p U) σ x - semilinearMatrixAction p (repMatrixComplexPadic p U) σ y := by
  funext i
  simp only [semilinearMatrixAction, tsum_fintype, Pi.sub_apply, h2b_e0, map_sub, mul_sub,
    Finset.sum_sub_distrib]

theorem h2b_rho_smul (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (x : I → ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p U) σ (c • x) = (σ • c) • semilinearMatrixAction p (repMatrixComplexPadic p U) σ x := by
  funext i
  simp only [semilinearMatrixAction, tsum_fintype, Pi.smul_apply, smul_eq_mul, h2b_e0, map_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem h2b_app_add (A : I → I → ℂ_[p]) (x y : I → ℂ_[p]) :
    infiniteMatrixMulVec p A (x + y) = infiniteMatrixMulVec p A x + infiniteMatrixMulVec p A y := by
  funext i
  simp [infiniteMatrixMulVec, tsum_fintype, mul_add, Finset.sum_add_distrib]

theorem h2b_app_smul (A : I → I → ℂ_[p]) (c : ℂ_[p]) (x : I → ℂ_[p]) :
    infiniteMatrixMulVec p A (c • x) = c • infiniteMatrixMulVec p A x := by
  funext i
  simp only [infiniteMatrixMulVec, tsum_fintype, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem h2b_rho_mul (Hr : Subgroup (padicInertiaSubgroup p)) (hU : isContinuousPadicRep p Hr U) {σ τ : padicInertiaSubgroup p}
    (hσ : σ ∈ Hr) (hτ : τ ∈ Hr) (v : I → ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p U) (σ * τ) v =
      semilinearMatrixAction p (repMatrixComplexPadic p U) σ (semilinearMatrixAction p (repMatrixComplexPadic p U) τ v) := by
  funext i
  have hι : ∀ (g : padicInertiaSubgroup p) (a : ℤ_[p]),
      MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] g ((rankOneBaseCp p).ι a) = (rankOneBaseCp p).ι a :=
    fun g a => AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe g a
  have hmul : ∀ t : ℂ_[p], (σ * τ) • t = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ
      (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ t) := fun t => mul_smul σ τ t
  simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, padicIntToComplexPadic, hU.1 σ hσ τ hτ, Matrix.mul_apply, map_sum,
    map_mul, Finset.sum_mul, hmul, h2b_e0, hι, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem h2b_vnorm_rho [Nonempty I] (σ : padicInertiaSubgroup p) (x : I → ℂ_[p]) :
    vectorSupNorm p (semilinearMatrixAction p (repMatrixComplexPadic p U) σ x) ≤ (Fintype.card I : ℝ) * vectorSupNorm p x := by
  have hb : ∀ j, ‖x j‖ ≤ vectorSupNorm p x := fun j => by
    unfold vectorSupNorm
    exact le_ciSup (Set.finite_range fun i => ‖x i‖).bddAbove j
  unfold vectorSupNorm
  refine ciSup_le fun i => ?_
  simp only [semilinearMatrixAction, tsum_fintype]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.univ, ‖repMatrixComplexPadic p U σ i j * σ • x j‖ ≤ ⨆ i, ‖x i‖ := fun j _ => by
    rw [norm_mul, AbsoluteGrothendieck.SenDataFromTilt.Claim.norm_baseGaloisGroup_smul p]
    calc ‖repMatrixComplexPadic p U σ i j‖ * ‖x j‖ ≤ 1 * ‖x j‖ :=
          mul_le_mul_of_nonneg_right (AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.norm_rankOneBaseCp_iota_le_one _) (norm_nonneg _)
      _ ≤ ⨆ i, ‖x i‖ := by rw [one_mul]; exact hb j
  refine (Finset.sum_le_sum this).trans ?_
  simp

end Lin

theorem h2b_diff {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (Hr H1 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix I I ℤ_[p])
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hle : H1 ≤ Hr) (hU : isContinuousPadicRep p Hr U) {σ : padicInertiaSubgroup p}
    (hσ : σ ∈ H1) {u w : I → ℂ_[p]} (hd : hasSenDerivAt p H1 (repMatrixComplexPadic p U) u w) :
    hasSenDerivAt p H1 (repMatrixComplexPadic p U) (semilinearMatrixAction p (repMatrixComplexPadic p U) σ u)
      (semilinearMatrixAction p (repMatrixComplexPadic p U) σ w) := by
  obtain ⟨-, Hv, hvo, hvle, hfix, hlim⟩ := hd
  let f : padicInertiaSubgroup p → padicInertiaSubgroup p := fun τ => σ⁻¹ * τ * σ
  have hfc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  let Hv' : Subgroup (padicInertiaSubgroup p) := Hv.comap (MulAut.conj σ⁻¹).toMonoidHom ⊓ H1
  have hmem : ∀ τ, τ ∈ Hv' ↔ f τ ∈ Hv ∧ τ ∈ H1 := by
    intro τ
    simp [Hv', f]
  have hopen : IsOpen (Hv' : Set (padicInertiaSubgroup p)) := by
    have : (Hv' : Set (padicInertiaSubgroup p)) = f ⁻¹' (Hv : Set (padicInertiaSubgroup p)) ∩ (H1 : Set (padicInertiaSubgroup p)) := by
      ext τ
      exact hmem τ
    rw [this]
    exact (hvo.preimage hfc).inter hH1
  have hτσ : ∀ τ, τ * σ = σ * f τ := fun τ => by simp [f, mul_assoc]
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hv', hopen, inf_le_right, fun τ hτ hχ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hmem τ).1 hτ
    rw [← h2b_rho_mul p U Hr hU (hle h2) (hle hσ), hτσ,
      h2b_rho_mul p U Hr hU (hle hσ) (hle (hvle h1)),
      hfix (f τ) h1 (by rw [h2b_chi_conj]; exact hχ)]
  · have hT : Tendsto f (𝓝[{τ | τ ∈ Hv' ∧ inertiaCyclotomicChar p τ ≠ 1}] 1)
        (𝓝[{τ | τ ∈ Hv ∧ inertiaCyclotomicChar p τ ≠ 1}] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : f 1 = 1 := by simp [f]
        have := hfc.tendsto 1
        rw [h1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact ⟨((hmem τ).1 hτ.1).1, by rw [h2b_chi_conj]; exact hτ.2⟩
    have h2 := (hlim.comp hT).const_mul (Fintype.card I : ℝ)
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun τ =>
      Real.iSup_nonneg fun i => norm_nonneg _) ?_ h2
    filter_upwards [self_mem_nhdsWithin] with τ _
    have hc : σ • (cyclotomicCharCp p (f τ) - 1)⁻¹ = (cyclotomicCharCp p (f τ) - 1)⁻¹ := by
      rw [h2b_e0, map_inv₀, map_sub, map_one, ← h2b_e0, cyclotomicCharCp, h2b_fixQ]
    have hg : (fun i => (cyclotomicCharCp p (f τ) - 1)⁻¹ * (semilinearMatrixAction p (repMatrixComplexPadic p U) (f τ) u i - u i)
        - w i) = (cyclotomicCharCp p (f τ) - 1)⁻¹ • (semilinearMatrixAction p (repMatrixComplexPadic p U) (f τ) u - u) - w := by
      funext i
      simp
    have heq : (fun i => (cyclotomicCharCp p τ - 1)⁻¹ *
        (semilinearMatrixAction p (repMatrixComplexPadic p U) τ (semilinearMatrixAction p (repMatrixComplexPadic p U) σ u) i -
          semilinearMatrixAction p (repMatrixComplexPadic p U) σ u i) - semilinearMatrixAction p (repMatrixComplexPadic p U) σ w i) =
        semilinearMatrixAction p (repMatrixComplexPadic p U) σ (fun i => (cyclotomicCharCp p (f τ) - 1)⁻¹ *
          (semilinearMatrixAction p (repMatrixComplexPadic p U) (f τ) u i - u i) - w i) := by
      have hτ1 : τ ∈ H1 := by
        rename_i hτ
        exact ((hmem τ).1 hτ.1).2
      have hf1 : f τ ∈ Hv := by
        rename_i hτ
        exact ((hmem τ).1 hτ.1).1
      rw [hg, h2b_rho_sub, h2b_rho_smul, h2b_rho_sub, hc,
        ← h2b_rho_mul p U Hr hU (hle hσ) (hle (hvle hf1)), ← hτσ,
        h2b_rho_mul p U Hr hU (hle hτ1) (hle hσ)]
      funext i
      simp [h2b_chiC_conj, f]
    show vectorSupNorm p _ ≤ _
    rw [heq]
    exact h2b_vnorm_rho p U σ _

theorem derivCommutesWithAction_holds : derivCommutesWithAction p := by
  intro I _ _ Hr H1 U Θ hH1 hle hU hD σ hσ v
  rcases isEmpty_or_nonempty I with hI | hI
  · funext i
    exact hI.elim i
  set S := Submodule.span ℂ_[p] {x : I → ℂ_[p] | ∃ w, hasSenDerivAt p H1 (repMatrixComplexPadic p U) x w} with hS
  have hv : v ∈ S := by
    have hcl : IsClosed (S : Set (I → ℂ_[p])) := Submodule.closed_of_finiteDimensional S
    rw [← SetLike.mem_coe, ← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨k, a, u, hu, hlt⟩ := hD.2 v (tendsto_cofinite_zero_of_finite p v) ε hε
    refine ⟨∑ l, a l • u l, S.sum_mem fun l _ => S.smul_mem _ (Submodule.subset_span (hu l).2), ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hlt
    refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i => norm_nonneg _)).2 fun i => ?_
    exact le_ciSup (f := fun i => ‖(v - ∑ l, a l • u l) i‖) (Set.finite_range _).bddAbove i
  refine Submodule.span_induction (p := fun x _ => semilinearMatrixAction p (repMatrixComplexPadic p U) σ (infiniteMatrixMulVec p Θ x) =
      infiniteMatrixMulVec p Θ (semilinearMatrixAction p (repMatrixComplexPadic p U) σ x)) ?_ ?_ ?_ ?_ hv
  · rintro x ⟨w, hxw⟩
    have h1 := hD.1 x w (tendsto_cofinite_zero_of_finite p x) hxw
    have h2 := hD.1 _ _ (tendsto_cofinite_zero_of_finite p _) (h2b_diff p Hr H1 U hH1 hle hU hσ hxw)
    rw [← h1, h2]
  · have h0 : infiniteMatrixMulVec p Θ (0 : I → ℂ_[p]) = 0 := by
      funext i
      simp [infiniteMatrixMulVec]
    have h0' : semilinearMatrixAction p (repMatrixComplexPadic p U) σ (0 : I → ℂ_[p]) = 0 := by
      funext i
      simp [semilinearMatrixAction, h2b_e0]
    rw [h0, h0', h0]
  · intro x y _ _ hx hy
    rw [h2b_app_add, h2b_rho_add, hx, hy, h2b_rho_add, h2b_app_add]
  · intro c x _ hx
    rw [h2b_app_smul, h2b_rho_smul, hx, h2b_rho_smul, h2b_app_smul]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

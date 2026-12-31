import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TraceFormWeight.SemiInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.DeterminantWeightStatement

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det4
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Det1 AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] instIsDomainPadicIntMvPowerSeries
variable (A : ChainFormData p) {act : OpenInertiaAction p A.h} {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)}
  {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]} {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)} {s : ℤ → ℕ}

theorem exists_weight_vector_at_torsion_point (hDp : Dp_Cut p) (hF : UniqueFactorizationMonoid (padicIntMvPowerSeries p A.h)) (hG : A.Gal act U N T s)
    (hr : Module.finrank (padicIntMvPowerSeries p A.h) A.J = 2 * neg s + 1) {m : Fin (2 * neg s) → A.P} {a g : padicIntMvPowerSeries p A.h}
    {lam : (Fin (2 * neg s + 1) → Fin A.R) → padicIntMvPowerSeries p A.h} (hT : A.WedgeDeterminantFactorisation (2 * neg s) m a lam g)
    (c : padicInertiaSubgroup p → padicIntMvPowerSeries p A.h) (hc : ∀ σ ∈ act.G, ∀ J,
      columnMinor (fun i => auxiliaryActionDatum p act U σ ((Fin.cons A.ρ m : Fin (2 * neg s + 1) → A.P) i)) J =
        openActionSubst p act σ a * c σ * lam J)
    {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) (h1 : ζ ≠ 1) {I : Fin (2 * neg s + 1) → Fin A.R}
    (hI : ev p ζ (lam I) ≠ 0) :
    ∃ (γ : ℤ) (H : Subgroup (padicInertiaSubgroup p)) (x : ℂ_[p]), γ ≤ neg s ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ x ≠ 0 ∧
      ∀ σ ∈ H, ev p ζ (c σ) * (σ : padicAbsGaloisGroup p) • x = chi p (σ : padicAbsGaloisGroup p) ^ (γ + 1) * x := by
  have hi := linearIndependent_cons_rho_of_traceFormData A hF hT
  obtain ⟨hm, ha, -, hN, hl, -⟩ := hT
  have hA := hG.1
  have hA0 := hG.2.1
  have hp : p ≠ 2 := by have := hA0.1.1.1; omega
  set n : Fin (2 * neg s + 1) → A.P := Fin.cons A.ρ m with hn
  have hnJ : ∀ i, n i ∈ A.J := fun i => Fin.cases hA.2.2.2.2.2.1 hm i
  obtain ⟨e, he⟩ := id hζ
  obtain ⟨K, oK, lK, hK⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.exists_open_subgroup_congruenceLevel hA0.1.1 (e + 1)
  obtain ⟨H4, o4, f4⟩ := pt_fix hp A.h e
  let E := torsionEvalHom hζ
  have hE : ∀ f, E f = ev p ζ f := torsionEvalHom_apply hζ
  have hak : ∀ j, a • minorContraction lam I j ∈ A.J := fun j => by
    rw [smul_dualRow_eq_sum_adjugate_smul n a lam hN]
    exact A.J.sum_mem fun i _ => A.J.smul_mem _ (hnJ i)
  have hw : ∀ (w : A.P) (d : padicIntMvPowerSeries p A.h), d ≠ 0 → d • w ∈ A.J → (fun l => ev p ζ (w l)) =
      ∑ j, (ev p ζ (w (I j)) / ev p ζ (lam I)) • fun l => ev p ζ (minorContraction lam I j l) := by
    intro w d hd hw
    obtain ⟨D, β, hD, hβ⟩ := exists_smul_eq_sum_of_finrank_eq A.J n hnJ hi hr _ hw
    rw [smul_smul] at hβ
    funext l
    have := congrArg E (congrFun (smul_eq_sum_smul_dualRow_of_span n a lam ha hN I (mul_ne_zero hD hd) hβ) l)
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_mul, map_sum] at this ⊢
    simp only [hE] at this
    refine mul_left_cancel₀ hI ?_
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  obtain ⟨γ, H, x, hγ, oH, hx, hH⟩ := hDp A act U N T s hG ζ hζ h1 (fun j l => ev p ζ (minorContraction lam I j l))
    (fun σ => Matrix.of fun i j => ev p ζ (auxiliaryActionDatum p act U σ (minorContraction lam I i) (I j)) / ev p ζ (lam I)) (K ⊓ H4)
    (oK.inter o4) (linearIndependent_of_columnMinor_ne_zero _ I (by
      have : (Matrix.of fun i j => ev p ζ (minorContraction lam I i (I j))) = diagonal fun _ => ev p ζ (lam I) := by
        ext i j
        rw [of_apply, dualRow_apply n a lam ha hN, diagonal_apply]
        split_ifs
        · rfl
        · exact pt_ev_zero hζ
      rw [columnMinor, this, det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => hI))
    (fun i => by
      have h2 := hA.2.2.2.2.2.2 _ (hak i)
      rw [← boundaryLinearMap_apply, map_smul, boundaryLinearMap_apply, smul_eq_mul] at h2
      rw [← ap_ev_d A hζ, (mul_eq_zero.1 h2).resolve_left ha, pt_ev_zero hζ])
    (Submodule.span_le.2 (by
      rintro _ ⟨z, hz, rfl⟩
      rw [hw z 1 one_ne_zero (by rwa [one_smul])]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
    (fun σ hσ i => by
      obtain ⟨t, ht, -⟩ := exists_ringEquiv_substitution_comm_inv hA0.1.1 (lK hσ.1)
      have eT : ∀ x, semilinearMulVec₂ (t : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h) (U σ) x = auxiliaryActionDatum p act U σ x := fun x => by
        simp only [semilinearMulVec₂, auxiliaryActionDatum, RingHom.coe_coe, ht]
      have h2 := hA0.2.2.2.2.2 σ (lK hσ.1) _ (hak i)
      rw [← eT, semilinearMulVec_smul, eT] at h2
      have h3 := hw _ _ (fun e => ha (t.injective (e.trans (map_zero t).symm))) h2
      refine Eq.trans ?_ h3
      rw [auxiliaryActionDatum, pt_ev_mulVec hζ]
      simp only [f4 σ hσ.2 ζ he, pt_ev_sub he (hK σ hσ.1)])
  refine ⟨γ, H ⊓ K, x, hγ, oH.inter oK, hx, fun σ hσ => ?_⟩
  rw [← hH σ hσ.1]
  congr 1
  obtain ⟨t, ht, -⟩ := exists_ringEquiv_substitution_comm_inv hA0.1.1 (lK hσ.2)
  have eT : ∀ x, semilinearMulVec₂ (t : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h) (U σ) x = auxiliaryActionDatum p act U σ x := fun x => by
    simp only [semilinearMulVec₂, auxiliaryActionDatum, RingHom.coe_coe, ht]
  have h2 := pow_mul_columnMinor_semilinearMulVec n a lam ha hN (t : padicIntMvPowerSeries p A.h →+* padicIntMvPowerSeries p A.h) (U σ) I I
  simp only [eT, hc σ (lK hσ.2), RingHom.coe_coe, ← ht] at h2
  have ta : t a ≠ 0 := fun e => ha (t.injective (e.trans (map_zero t).symm))
  have h3 : t (lam I) ^ (2 * neg s + 1) * c σ * lam I =
      t (lam I) * columnMinor (fun j => auxiliaryActionDatum p act U σ (minorContraction lam I j)) I :=
    mul_left_cancel₀ ta (by linear_combination h2)
  have h4 := congrArg E h3
  rw [columnMinor, map_mul, map_mul, map_mul, map_pow, RingHom.map_det, ht, hE, hE, hE, pt_ev_sub he (hK σ hσ.2)] at h4
  have h5 : E.mapMatrix (Matrix.of fun i j => auxiliaryActionDatum p act U σ (minorContraction lam I i) (I j)) = ev p ζ (lam I) •
      Matrix.of fun i j => ev p ζ (auxiliaryActionDatum p act U σ (minorContraction lam I i) (I j)) / ev p ζ (lam I) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hE]
    field_simp
  rw [h5, det_smul, Fintype.card_fin] at h4
  exact mul_left_cancel₀ (mul_ne_zero hI (pow_ne_zero (2 * neg s + 1) hI)) (by linear_combination h4)

theorem traceFormSemiInvariantWeight_of_factorial_of_koszul (p : ℕ) [Fact p.Prime] : Fact_Cut p → Kos_Cut p → Dp_Cut p → TraceFormSemiInvariantWeight p := by
  intro hF _ hDp A act U N T s hG _ hr m a lam g hT
  choose! c hc1 hc2 using fun σ (hσ : σ ∈ act.G) => traceForm_semiInvariant A (hF A.h) hG.1 hG.2.1 hr hT hσ
  let ψ : padicInertiaSubgroup p → padicIntMvPowerSeries p A.h := fun σ => MvPowerSeries.C (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hψ : ∀ σ, ψ σ * MvPowerSeries.C (inertiaCyclotomicCharVal p σ) = 1 := fun σ => by
    rw [← map_mul, Units.inv_mul, map_one]
  refine ⟨fun σ => ψ σ ^ (2 * neg s + 2) * (c σ * inv p A.h (c σ)), fun σ hσ => ?_, ?_⟩
  · rw [mul_assoc, ← hc1 σ hσ, ← mul_assoc, ← mul_pow, hψ, one_pow, one_mul]
  rintro ζ hζ h1 ⟨I, hI⟩ ⟨I', hI'⟩
  obtain ⟨γ, H, x, hγ, oH, hx, hH⟩ := exists_weight_vector_at_torsion_point A hDp (hF A.h) hG hr hT c hc2 hζ h1 hI
  obtain ⟨γ', H', x', hγ', oH', hx', hH'⟩ := exists_weight_vector_at_torsion_point A hDp (hF A.h) hG hr hT c hc2 (ap_tor_inv hζ)
    (fun e => h1 (inv_eq_one.1 e)) hI'
  refine ⟨γ + γ' - 2 * neg s, by omega, H ⊓ H', x * x', oH.inter oH', mul_ne_zero hx hx', fun σ hσ => ?_⟩
  have hχ : chi p (σ : padicAbsGaloisGroup p) ≠ 0 := AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.chi_inertia_ne_zero₂ p σ
  have e1 : torsionEvalHom hζ (ψ σ) = (chi p (σ : padicAbsGaloisGroup p))⁻¹ := by
    have := congrArg (torsionEvalHom hζ) (hψ σ)
    rw [map_mul, map_one, torsionEvalHom_apply hζ (MvPowerSeries.C (inertiaCyclotomicCharVal p σ)), ap_ev_C hζ] at this
    have e2 : SenOperatorDepthTwo.Top.padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) = chi p (σ : padicAbsGaloisGroup p) := AbsoluteGrothendieck.FreeProPHodgeTateWeights.padicIntToCp_eq_algebraMap p _
    rw [e2] at this
    exact eq_inv_of_mul_eq_one_left this
  have e3 : (σ : padicAbsGaloisGroup p) • (x * x') = (σ : padicAbsGaloisGroup p) • x * (σ : padicAbsGaloisGroup p) • x' := smul_mul' _ _ _
  rw [← torsionEvalHom_apply hζ, map_mul, map_mul, map_pow, e1, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_inv hζ, e3]
  have e4 : chi p (σ : padicAbsGaloisGroup p) ^ (γ + γ' - 2 * neg s) = (chi p (σ : padicAbsGaloisGroup p))⁻¹ ^ (2 * neg s + 2) *
      (chi p (σ : padicAbsGaloisGroup p) ^ (γ + 1) * chi p (σ : padicAbsGaloisGroup p) ^ (γ' + 1)) := by
    rw [inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hχ, ← zpow_add₀ hχ]
    congr 1
    push_cast
    ring
  rw [e4]
  linear_combination (chi p (σ : padicAbsGaloisGroup p))⁻¹ ^ (2 * neg s + 2) *
    ((ev p ζ⁻¹ (c σ) * (σ : padicAbsGaloisGroup p) • x') * hH σ hσ.1 + (chi p (σ : padicAbsGaloisGroup p) ^ (γ + 1) * x) * hH' σ hσ.2)

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det4

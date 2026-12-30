import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.TwistedQuotientLimit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.NearIdentityQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.JetCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.W71.Ch MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem theta_eigenvector_of_pure_weight : AbsoluteGrothendieck.CurveHodgeTateWeights.CharacterVectorIsSenEigenvector p := by
  intro hp3 d e R act c up U T hB G L x0 F hL A res hio hres V n w hV hn r
  ext k
  classical
  obtain ⟨hHT, -, H1, n1, c', hSen⟩ := hB
  obtain ⟨th, u0, hLI⟩ := hSen.2.2.2.2.1
  have hPin := (hSen.2.2.2.2.2 th u0 hLI).2 0
  have hH1G : H1 ≤ act.G := hSen.2.1
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) 0)
  set β := beta p G.io G.θ c with hβ
  obtain ⟨N, M, hMD, hMsp⟩ := exists_finite_differentiable_family_spanning_jets (p := p) (h := d + 1 + e) (R := R) k hr0 hr1
    (fun v => ∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p 0) H1 U v w) (fun v hv => hv.choose_spec.1) hPin.2
  choose W hW using hMD
  have hWE : ∀ l, W l = fun i => senDerivation₂ p d e c th (M l i) + T.mulVec (M l) i := fun l => hPin.1 _ _ (hW l)
  choose Hv hHvo hHvH hHvfix hHvlim using fun l => (hW l).2.2
  set V' : Subgroup (padicInertiaSubgroup p) := V ⊓ H1 ⊓ ⨅ l, Hv l with hV'
  have hV'o : IsOpen (V' : Set (padicInertiaSubgroup p)) := by
    rw [hV', Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hV.inter hSen.1).inter (isOpen_iInter_of_finite fun l => hHvo l)
  have hV'm : ∀ u ∈ V', u ∈ V ∧ u ∈ act.G ∧ ∀ l, u ∈ Hv l := fun u hu =>
    ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1, hH1G (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).2,
      Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hu).2⟩
  set x : Fin N → (Fin R × Fin (k + 1) → G.CC) := fun l => vectorJetTruncation k (fun r => onS G.io β (M l r)) with hx
  have hall : ∀ y, y ∈ Submodule.span G.CC (Set.range x) := fun y =>
    mem_span_vectorJetTruncation_onS hHT hLI G.io G.θ (AbsoluteGrothendieck.W71.Ch.gaussField_theta_ne_zero₂ 0) M hMsp y
  obtain ⟨κ, bi, hbi, hsp, hli⟩ := exists_linearIndependent' G.CC x
  have : Finite κ := Finite.of_injective bi hbi
  let _ : Fintype κ := Fintype.ofFinite κ
  let Bs : Module.Basis κ G.CC (Fin R × Fin (k + 1) → G.CC) :=
    Module.Basis.mk hli (by rw [hsp]; intro y _; exact hall y)
  have hBs : ∀ t, Bs t = x (bi t) := fun t => Module.Basis.mk_apply _ _ _
  set co := Bs.equivFun with hco
  set nb := vectorJetTruncation k n with hnb
  set lam : κ → G.CC := co nb with hlam
  have hnb' : nb = ∑ t, lam t • Bs t := (Bs.sum_equivFun nb).symm
  have hn' : nb = vectorJetTruncation k (fun r => ∑ t, PowerSeries.C (lam t) * onS G.io β (M (bi t) r)) := by
    rw [vectorJetTruncation_sum_C_mul k lam (fun t r => onS G.io β (M (bi t) r)), hnb']
    exact Finset.sum_congr rfl fun t _ => by rw [hBs]
  have hσio : ∀ σ : isometricAutFixing A.H, ∀ a, (σ.1 : G.CC →+* G.CC) (G.io a) = G.io ((res σ : padicInertiaSubgroup p) • a) :=
    fun σ a => by have := hres σ a; rwa [hio] at this
  have hσθ : ∀ σ : isometricAutFixing A.H, ∀ j, (σ.1 : G.CC →+* G.CC) (G.θ j) = G.θ j := fun σ j =>
    σ.2.2 _ (y_mem_arithmeticForm_H A j)
  have hkey : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V' →
      G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w • nb =
        ∑ t, σ.1 (lam t) • vectorJetTruncation k (fun r => onS G.io β (semilinearVectorAction₂ p act U (res σ) (M (bi t)) r)) := by
    intro σ hσ
    have e1 : semilinearMatrixAction₃ (fun r l => onZ G.io β (U (res σ) r l)) (σ.1 : G.CC →+* G.CC)
        (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) n =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w • n := by
      funext r
      rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul]
      exact hn σ (hV'm _ hσ).1 r
    have e2 := vectorJetTruncation_eq_of_seriesVanishesToOrder (k := k) fun r => (semilinearMatrixAction_sub (fun r l => onZ G.io β (U (res σ) r l))
      (σ.1 : G.CC →+* G.CC) (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) n
      (fun r => ∑ t, PowerSeries.C (lam t) * onS G.io β (M (bi t) r)) r).symm ▸
        seriesVanishesToOrder_semilinearMatrixAction _ _ _ (fun r => vanishingCoeffs_sub_of_truncation_eq hn' r) r
    have e3 := funext (semilinearMatrixAction_sum_C_mul (fun r l => onZ G.io β (U (res σ) r l)) (σ.1 : G.CC →+* G.CC)
      (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) lam (fun t r => onS G.io β (M (bi t) r)))
    rw [e1, map_smul] at e2
    rw [e2, e3, vectorJetTruncation_sum_C_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [action_onS_eq_onS_actV hHT U G.io G.θ (σ.1 : G.CC →+* G.CC) (res σ) (hV'm _ hσ).2.1 (hσio σ) (hσθ σ) (M (bi t))]
    rfl
  have hιinj : Function.Injective (rankOneBaseCp p).ι := by
    rw [rankOneBaseCp_iota_eq_zc]
    intro a b h
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)
  have hχeq : ∀ u : padicInertiaSubgroup p, G.io (chi p (u : padicAbsGaloisGroup p)) = 1 → inertiaCyclotomicCharVal p u = 1 := by
    intro u h
    refine hιinj ?_
    rw [map_one]
    exact G.io.injective (by rw [map_one]; exact h)
  have hfix : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V' → inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) = 1 →
      ∀ s, σ.1 (lam s) = lam s := by
    intro σ hσ hχ s
    have h1 := hkey σ hσ
    have hχ1 : G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) = 1 := by
      rw [chi_inertia_eq_iota_chi, hχ, map_one, map_one]
    have h2 : ∀ t, semilinearVectorAction₂ p act U (res σ) (M (bi t)) = M (bi t) := fun t =>
      hHvfix (bi t) _ ((hV'm _ hσ).2.2 (bi t)) hχ
    simp only [hχ1, one_zpow, one_smul, h2] at h1
    have h3 : nb = ∑ t, σ.1 (lam t) • Bs t := by
      rw [h1]
      exact Finset.sum_congr rfl fun t _ => by rw [hBs]
    exact (basis_equivFun_eq_of_eq_sum_smul Bs nb _ h3 s).symm
  set A0 : κ → κ → G.CC := fun s t => co (vectorJetTruncation k (fun r => onS G.io β (W (bi t) r))) s with hA0
  set err : padicInertiaSubgroup p → Fin N → Fin R → padicComplexPowerSeries p (d + 1 + e) := fun u l i =>
    C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p u - 1))⁻¹ * (semilinearVectorAction₂ p act U u (M l) i - M l i) - W l i with herr
  set E0 : isometricAutFixing A.H → κ → κ → G.CC := fun σ s t =>
    co (vectorJetTruncation k (fun r => onS G.io β (err (res σ) (bi t) r))) s with hE0
  have hid : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ V' → inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) ≠ 1 → ∀ s,
      G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w * lam s =
        σ.1 (lam s) + (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) - 1) *
          ∑ t, (A0 s t + E0 σ s t) * σ.1 (lam t) := by
    intro σ hσ hχ s
    have ha : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1) ≠ 0 := by
      intro h0
      apply hχ
      rw [← sub_eq_zero]
      exact hιinj (by rw [h0, map_zero])
    have hιχ : G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1)) =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) - 1 := by
      rw [map_sub, map_sub, map_one, map_one, chi_inertia_eq_iota_chi]
    have hdec : ∀ t, vectorJetTruncation k (fun r => onS G.io β (semilinearVectorAction₂ p act U (res σ) (M (bi t)) r)) =
        Bs t + (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) - 1) •
          (vectorJetTruncation k (fun r => onS G.io β (err (res σ) (bi t) r)) + vectorJetTruncation k (fun r => onS G.io β (W (bi t) r))) := by
      intro t
      rw [truncation_onS_eq_add_smul_difference_quotient k G.io β _ ha (M (bi t)) (semilinearVectorAction₂ p act U (res σ) (M (bi t))) (W (bi t)), hBs, hιχ]
    exact pow_mul_basis_equivFun_eq_add_sub_one_mul_sum Bs nb _ w (fun t => σ.1 (lam t)) _ _ _ (hkey σ hσ) hdec s
  have hco : Continuous (co : (Fin R × Fin (k + 1) → G.CC) → κ → G.CC) :=
    co.toLinearMap.continuous_of_finiteDimensional
  have hB : ∀ s t, Tendsto (fun σ => A0 s t + E0 σ s t) (twistedQuotientFilter A res V') (𝓝 (A0 s t)) := by
    intro s t
    have hmono : Tendsto (fun σ : isometricAutFixing A.H => ((res σ : A.U) : padicInertiaSubgroup p)) (twistedQuotientFilter A res V')
        (𝓝[{u | u ∈ Hv (bi t) ∧ inertiaCyclotomicCharVal p u ≠ 1}] 1) :=
      tendsto_comap.mono_right (nhdsWithin_mono _ fun u hu => ⟨(hV'm u hu.1).2.2 (bi t), hu.2⟩)
    have h1 : Tendsto (fun σ : isometricAutFixing A.H => vectorJetTruncation k (fun r => onS G.io β (err (res σ) (bi t) r)))
        (twistedQuotientFilter A res V') (𝓝 0) := by
      refine trS_lim k G.io G.io_norm β _ (jetCoefficients_lim hr0 hr1 _ ?_ ((hHvlim (bi t)).comp hmono))
      exact Eventually.of_forall fun σ i => Subring.sub_mem _ (Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (Subring.sub_mem _ (actV_mem_tateAlgebraEqualRadius act U 0 _ _ (hW (bi t)).1 i) ((hW (bi t)).1 i))) ((hW (bi t)).2.1 i)
    have h2 : Tendsto (fun σ => E0 σ s t) (twistedQuotientFilter A res V') (𝓝 0) := by
      have h3 := (((continuous_apply s).comp hco).tendsto 0).comp h1
      have h4 : ((fun q : κ → G.CC => q s) ∘ ⇑co) 0 = 0 := by simp
      rw [h4] at h3
      exact h3
    simpa using h2.const_add (A0 s t)
  have hχlim : Tendsto (fun σ : isometricAutFixing A.H => G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)))
      (twistedQuotientFilter A res V') (𝓝 1) := by
    have hc : Continuous fun u : padicInertiaSubgroup p => G.io (GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p u)) := G.zp_cont.comp inertiaCyclotomicChar_cont
    have hm : Tendsto (fun σ : isometricAutFixing A.H => ((res σ : A.U) : padicInertiaSubgroup p)) (twistedQuotientFilter A res V') (𝓝 1) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have h1 := (hc.tendsto 1).comp hm
    have h2 : G.io (GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p))) = 1 := by
      show G.io (GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p 1 : ℤ_[p]ˣ) : ℤ_[p])) = 1
      rw [map_one, Units.val_one, map_one, map_one]
    rw [h2] at h1
    exact h1
  have hχne : ∀ᶠ σ in twistedQuotientFilter A res V', G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 1 := by
    unfold twistedQuotientFilter
    rw [Filter.eventually_comap]
    filter_upwards [self_mem_nhdsWithin] with u hu σ hσ
    rw [← hσ] at hu
    exact fun h0 => hu.2 (hχeq _ h0)
  have hidE : ∀ᶠ σ in twistedQuotientFilter A res V', ∀ s, G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ w * lam s =
      σ.1 (lam s) + (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) - 1) *
        ∑ t, (A0 s t + E0 σ s t) * σ.1 (lam t) := by
    unfold twistedQuotientFilter
    rw [Filter.eventually_comap]
    filter_upwards [self_mem_nhdsWithin] with u hu σ hσ
    rw [← hσ] at hu
    exact hid σ hu.1 hu.2
  have hμ : ∀ s, (w : G.CC) * lam s - ∑ t, A0 s t * lam t = 0 := by
    intro s
    have hl := tendsto_difference_quotient_of_near_identity (F := twistedQuotientFilter A res V') (fun σ => G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)))
      (fun σ t => σ.1 (lam t)) (fun σ s t => A0 s t + E0 σ s t) lam A0 w hχlim hχne (fun σ t => σ.2.1 _) hB
      hidE s
    exact twisted_difference_quotient_limit_eq_zero hp3 A res hio hres V' hV'o (lam s) _ (fun σ hσ hχ => hfix σ hσ hχ s) hl
  have f1 : vectorJetTruncation k (ThetaConnection (T.map (onS G.io β)) n) =
      vectorJetTruncation k (ThetaConnection (T.map (onS G.io β)) (fun r => ∑ t, PowerSeries.C (lam t) * onS G.io β (M (bi t) r))) :=
    vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => by rw [Th_apply_sub_Th_apply]; exact Th_Z _ (fun r => vanishingCoeffs_sub_of_truncation_eq hn' r) r
  have e : ∀ t, vectorJetTruncation k (ThetaConnection (T.map (onS G.io β)) (fun r => onS G.io β (M (bi t) r))) =
      vectorJetTruncation k (fun r => onS G.io β (W (bi t) r)) := by
    intro t
    rw [theta_onS_eq_onS_add_mulVec hHT hLI T G.io G.θ (M (bi t)), hWE (bi t)]
  have f2 : vectorJetTruncation k (ThetaConnection (T.map (onS G.io β)) n) = (w : G.CC) • nb := by
    rw [f1, Th_sum_C_mul _ lam (fun t r => onS G.io β (M (bi t) r)), vectorJetTruncation_sum_C_mul]
    simp only [e]
    exact sum_smul_eq_smul_of_basis_eigen_equations Bs nb lam _ (w : G.CC) hnb' hμ
  have f3 := congrFun f2 (r, Fin.last k)
  rw [← map_intCast (PowerSeries.C (R := G.CC)) w, PowerSeries.coeff_C_mul]
  exact f3

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js

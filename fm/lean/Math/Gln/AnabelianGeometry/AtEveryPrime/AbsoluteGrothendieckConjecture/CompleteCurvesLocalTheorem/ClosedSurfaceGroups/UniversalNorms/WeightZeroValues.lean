import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.WeightZeroValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.UniversalNorms.TransferCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.StableLines
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TwistGroup

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem weight_zero_mod_cusps_of_weight_one_vanish_atEveryPrime (hp3 : 2 ≤ p) {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {q : ℕ} (x : Fin q → M.up.V) {act c up U}
    (hD : CompleteCurveLocalTheorem₂.Up.TransportRankOne.DataAtEveryPrime p M.up act c up U) (hd : ∀ f, L0.dZ p M.δ (M.D (x f)) = 0)
    (hTW : ∀ ζ, TransportRankOne.IsPrimePowerTorsionPoint p ζ → ∀ f, (M.T.map (TransportRankOne.evZ p ζ)).mulVec (TorsionPointFibre.vz p ζ (M.D (x f))) = TorsionPointFibre.vz p ζ (M.D (x f)))
    (hC : M.C = Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (x f)))
    (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hx : ∀ f, ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∃ t : M.B,
      M.D (X.P.ρ σ (x f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p t) • M.D (x f))
    (y : X.P.F) (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W →
      ∃ hy : X.pr y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨X.pr y, hy⟩ = 0) :
    IsWeightZeroModTwistedValues p M.T (fun f => M.D (x f)) (M.D y) := by
  classical
  intro ζ hζ
  have hS := AbsoluteGrothendieck.TransportRankOne.torsionTranslationRingHom_main p
  obtain ⟨hP, hF, hB⟩ := id hD
  obtain ⟨H, N, π, w, dl, y0, hH1', hH, hHG, hfix, -, hk, hw, -, -, -, -, -, hcrd, hT⟩ := TorsionPointFibre.exists_isFibreCoordinates_mod_stable_lines_atEveryPrime hp3 hB
    (H0 := H1 ⊓ act.G) (hH1.inter act.G_open) (fun σ hσ => CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra.dZ_omv_eq_act_atEveryPrime M.up act c up U hD hσ.2) hC hd
    (fun σ hσ f => by
      obtain ⟨t, ht⟩ := hx f ⟨σ, hP.1 hσ.2⟩ hσ.1
      exact ⟨_, (hF.2.2.2.2 ⟨σ, hP.1 hσ.2⟩ hσ.2 _ (x f).2).symm.trans ht⟩) hζ
  replace hT := hT fun v hv => by
    obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    rw [Matrix.mulVec_sum]
    exact sum_mem fun f _ => by
      rw [Matrix.mulVec_smul, hTW ζ hζ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  obtain ⟨n, hn⟩ := id hζ
  obtain ⟨⟨E, hE, hEC, -⟩, hEt, -, -, -, hcE⟩ := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds_atEveryPrime (p := p) M.h).2.2 n ζ hn
  have hE' : ∀ f, TransportRankOne.evZ p ζ (TransportRankOne.iA p f) = E f := fun f => (evZ_iA_eq_ev ζ f).trans (hE f).symm
  let e : X.P.F → Fin M.FreeModuleRank₂ → ℂ_[p] := fun u r => E (M.D u r)
  let V1 := (abModPowKernelAtEveryPrime M n).comap X.pr
  have hle : V1 ≤ M.up.V := fun u hu => (M.hV u).2 hu.1
  have hadd : ∀ u ∈ V1, ∀ u' ∈ V1, e (u * u') = e u + e u' := by
    intro u hu u' hu'
    funext r
    show E (M.up.D (u * u') r) = E (M.D u r) + E (M.D u' r)
    rw [hF.1 u (hle hu) u' (hle hu'), Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      ← hE' (th p _), M.hab u (hle hu), evZ_iA_th_eq_one_of_toZModPow_eq_zero hn _ hu.2, one_mul]
  have hcont : Continuous fun u : M.up.V => e u := continuous_pi fun r => by
    simp only [e, hE]
    exact hcE M.up.V Set.univ (fun v => M.D v r)
      (fun I => (continuous_coeff_of_locallyConstant_mod_pow (fun v : M.up.V => M.D v r) (fun k => hF.2.2.2.1 k r) I).continuousOn)
      |> continuousOn_univ.1
  have he : ∀ u, e u = TorsionPointFibre.vz p ζ (M.D u) := fun u => funext fun r => (hE' _).symm
  have hgal : ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u ∈ M.up.V, e (X.P.ρ σ u) = TransportRankOne.fib p U ζ σ (e u) := by
    intro σ hσ u hu
    rw [he, he, ← TorsionPointFibre.value_action_eq_fibre_action hS hζ U (hfix σ hσ)]
    exact congrArg _ (hF.2.2.2.2 σ (hHG hσ) u hu)
  have hd1 : ∀ u ∈ V1, e u ⬝ᵥ TorsionPointFibre.dv p (fun r => M.up.ab (M.up.b r)) ζ = 0 := fun u hu => by
    rw [he, TorsionPointFibre.vz_dotProduct_dv hS hζ, show L0.dZ p (fun r => M.up.ab (M.up.b r)) (M.D u) = _ from
      CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra.dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M.up act c up U hD u (hle hu), hE', map_sub, map_one, ← hE', M.hab u (hle hu),
      evZ_iA_th_eq_one_of_toZModPow_eq_zero hn _ hu.2, sub_self]
  obtain ⟨hyW, hkill⟩ := hy n (abModPowKernelAtEveryPrime M n) (fx4_Vk_isModPowerKernel_atEveryPrime M n)
  refine (hk _).1 ?_
  show π (Matrix.mulVec _ (TorsionPointFibre.vz p ζ (M.D y))) = 0
  rw [← he, hT, show e y ⬝ᵥ _ = 0 from hd1 y hyW, zero_smul, add_zero]
  funext l
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw l) with hl | hl
  · simp [hl]
  · let L : (Fin M.FreeModuleRank₂ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (LinearMap.proj l).comp π
    have hL : ∀ u, L u = π u l := fun _ => rfl
    have k1 : ∀ m ∈ M.C, L (fun r => E (m r)) = 0 := by
      intro m hm
      rw [hC] at hm
      obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
      rw [show (fun r => E ((∑ f, k f • M.D (x f)) r)) = ∑ f, E (k f) • e (x f) from funext fun r => by
        simp [e, Finset.sum_apply], map_sum]
      exact Finset.sum_eq_zero fun f _ => by
        rw [map_smul, hL, he, (hk _).2 (Submodule.subset_span ⟨f, rfl⟩), Pi.zero_apply, smul_zero]
    have k2 : ∀ u ∈ V1, ∀ u' : X.P.F, X.pr u' = X.pr u → L (e u') = L (e u) := by
      intro u hu u' h
      have h1 : u⁻¹ * u' ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x := (X.pr_ker _).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])
      have h2 : u⁻¹ * u' ∈ V1 := V1.mul_mem (V1.inv_mem hu) (show X.pr u' ∈ abModPowKernelAtEveryPrime M n from h ▸ hu)
      have h3 := hadd u hu _ h2
      rw [mul_inv_cancel_left] at h3
      rw [h3, map_add, k1 _ (Submodule.subset_span ⟨_, h1, rfl⟩), add_zero]
    choose s hs using X.pr_surjective₅
    have hs1 : ∀ u : abModPowKernelAtEveryPrime M n, s u ∈ V1 := fun u => show X.pr (s u) ∈ abModPowKernelAtEveryPrime M n from (hs u).symm ▸ u.2
    refine mul_eq_zero_of_right _ ?_
    rw [← hL, ← k2 y hyW _ (hs _)]
    refine hkill (fun u => L (e (s u))) ⟨H ⊓ X.H0, hH.inter X.hyp.1.2.1,
      inf_le_right, ⟨?_, fun u u' => ?_⟩, fun σ hσ u hu' => ?_⟩
    · have hq := (isQuotientMap_pr₃_atEveryPrime X).restrictPreimage_isOpen (isOpen_abModPowKernel_atEveryPrime M n)
      rw [hq.continuous_iff]
      refine ((L.continuous_of_finiteDimensional.comp hcont).comp
        (f := fun u : X.pr ⁻¹' (abModPowKernelAtEveryPrime M n : Set X.F) => (⟨u, hle u.2⟩ : M.up.V))
        (continuous_subtype_val.subtype_mk _)).congr fun u => (k2 u u.2 _ (hs _)).symm
    · rw [← map_add, ← hadd _ (hs1 u) _ (hs1 u')]
      exact k2 _ (V1.mul_mem (hs1 u) (hs1 u')) _ (by rw [hs, map_mul, hs, hs]; rfl)
    · let τ : X.P.H0 := ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩
      have e1 : X.pr (X.P.ρ τ (s u)) = X.ρ σ u := by rw [X.pr_eq τ σ rfl, hs]
      show L (e (s (X.ρ σ u))) = _ * (σ : padicInertiaSubgroup p) • L (e (s u))
      rw [k2 (X.P.ρ τ (s u)) (show X.pr _ ∈ abModPowKernelAtEveryPrime M n from e1 ▸ hu') _ ((hs _).trans e1.symm),
        hgal τ hσ.1 _ (hle (hs1 u)), hL, hL, hcrd _ hσ.1, show e (s u) ⬝ᵥ _ = 0 from hd1 _ (hs1 u),
        TransportRankOne.TorsionPointFibre₂.inertia_smul_zero₄, mul_zero, zero_smul, add_zero, zpow_one, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.rankOneBaseCp_iota, hl, pow_one]
      rfl

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms

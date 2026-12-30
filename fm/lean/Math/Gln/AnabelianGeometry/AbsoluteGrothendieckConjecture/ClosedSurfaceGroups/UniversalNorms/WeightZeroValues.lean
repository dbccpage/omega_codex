import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.TransferCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UniversalNorms.WeightOnePart

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem wt0c_D_of_weightOne_vanish (hp3 : 3 ≤ p) {X : Ctx p} (M : Mod X) {q : ℕ} (x : Fin q → M.up.V)
    (hC : M.C = Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (x f)))
    (H1 : Subgroup (padicInertiaSubgroup p)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hx : ∀ f, ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∃ t : M.B,
      M.D (X.P.ρ σ (x f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p t) • M.D (x f))
    (y : X.P.F) (hy : ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W →
      ∃ hy : X.pr y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨X.pr y, hy⟩ = 0) :
    HasWeightZeroModulo p M.T (fun f => M.D (x f)) (M.D y) := by
  classical
  intro ζ hζ
  have hS := AbsoluteGrothendieck.TransportRankOne.torsionTranslationRingHom_main p
  obtain ⟨-, -, act, c, up, U, hP, hF, hB⟩ := M.up.ex
  obtain ⟨⟨H, v, w, hH, hv⟩, -⟩ := AbsoluteGrothendieck.TransportRankOne.senMatrixOnTorsionFibre_holds p hp3 M.d M.e M.FreeModuleRank act c up U M.T hB ζ hζ
  obtain ⟨-, H0', H1', n1, c', hG, -⟩ := hB
  obtain ⟨H2, hH2, hyp174, hfix⟩ := AbsoluteGrothendieck.TransportRankOne.Fl.exists_isOpen_evZ_inertiaAction_eq_smul hS hG hζ
  obtain ⟨n, hn⟩ := id hζ
  obtain ⟨⟨E, hE, hEC, -⟩, hEt, -, -, -, hcE⟩ := (AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) M.h).2.2 n ζ hn
  have hE' : ∀ f, TransportRankOne.evZ p ζ (TransportRankOne.iA p f) = E f := fun f => (evZ_iA_eq_ev ζ f).trans (hE f).symm
  let e : X.P.F → Fin M.FreeModuleRank → ℂ_[p] := fun u r => E (M.D u r)
  let V1 := (modPowerKernel M n).comap X.pr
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
  have hgal : ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ u ∈ M.up.V, e (X.P.ρ σ u) = TransportRankOne.fib p U ζ σ (e u) := by
    intro σ hσ u hu
    have hσG : (σ : padicInertiaSubgroup p) ∈ act.G := hG.1.2 (hyp174 hσ)
    funext r
    show E (M.up.D (X.P.ρ σ u) r) = _
    rw [hF.2.2.2.2 σ hσG u hu]
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, TransportRankOne.fib, Matrix.map_apply, e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hE' (U σ r s), ← hE' (openActionSubst _ _ _ _), ← AbsoluteGrothendieck.TransportRankOne.Fl.polydiscAction_iA (act := act),
      hfix σ hσ _ ((hS _).1 _), hE']
  have hcrd := fun σ hσ => AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.equivFun_fib_eq_chi_pow_mul_smul U ζ v w H (fun l σ hσ => (hv l).2.2 σ hσ) σ hσ
  have hp0 : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key := weight_mul_mem_span_of_fixed_dotProduct hp3 (H := H ⊓ H2 ⊓ H1 ⊓ X.P.H0) (((hH.inter hH2).inter hH1).inter X.P.hyp.1.2.1) hp0 w
    (fun l => (hv l).1) (fun f => v.equivFun (e (x f))) (fun σ hσ f => ?_) (v.equivFun (e y)) fun a a0 a1 a2 => ?_
  · simp only [hE']
    rw [← AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.equivFun_mulVec_eigenbasis v w _ (fun l => (hv l).2.1) (e y)] at key
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 key
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨k, v.equivFun.injective ?_⟩
    rw [← show _ = v.equivFun (Matrix.mulVec _ (e y)) from hk, map_sum]
    simp only [map_smul]
    rfl
  · obtain ⟨t, ht⟩ := hx f ⟨σ, hσ.2⟩ hσ.1.2
    refine ⟨E (th p t), ?_, fun l => ?_⟩
    · rw [hE, show DeterminantFactorization.ev p ζ (th p t) = _ from hEt t, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
    · have h1 := hgal ⟨σ, hσ.2⟩ hσ.1.1.2 _ (x f).2
      have h2 : e (X.P.ρ ⟨σ, hσ.2⟩ (x f)) = (chi p (σ : padicAbsGaloisGroup p) * E (th p t)) • e (x f) := by
        funext r
        simp only [e, ht, Pi.smul_apply, smul_eq_mul, map_mul, hEC]
        rfl
      have h3 := congrFun (hcrd σ hσ.1.1.1 (e (x f))) l
      rw [← show _ = TransportRankOne.fib p U ζ σ (e (x f)) from h1, h2, map_smul] at h3
      exact h3.symm
  · let L : (Fin M.FreeModuleRank → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (dotProductBilin ℂ_[p] ℂ_[p] a).comp v.equivFun.toLinearMap
    have hL : ∀ u, L u = a ⬝ᵥ v.equivFun u := fun _ => rfl
    have k1 : ∀ m ∈ M.C, L (fun r => E (m r)) = 0 := by
      intro m hm
      rw [hC] at hm
      obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
      rw [show (fun r => E ((∑ f, k f • M.D (x f)) r)) = ∑ f, E (k f) • e (x f) from funext fun r => by
        simp [e, Finset.sum_apply], map_sum]
      exact Finset.sum_eq_zero fun f _ => by rw [map_smul, hL, a2, smul_zero]
    have k2 : ∀ u ∈ V1, ∀ u' : X.P.F, X.pr u' = X.pr u → L (e u') = L (e u) := by
      intro u hu u' h
      have h1 : u⁻¹ * u' ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x := (X.pr_ker _).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])
      have h2 : u⁻¹ * u' ∈ V1 := V1.mul_mem (V1.inv_mem hu) (show X.pr u' ∈ modPowerKernel M n from h ▸ hu)
      have h3 := hadd u hu _ h2
      rw [mul_inv_cancel_left] at h3
      rw [h3, map_add, k1 _ (Submodule.subset_span ⟨_, h1, rfl⟩), add_zero]
    choose s hs using X.pr_surjective₅
    have hs1 : ∀ u : modPowerKernel M n, s u ∈ V1 := fun u => show X.pr (s u) ∈ modPowerKernel M n from (hs u).symm ▸ u.2
    obtain ⟨hyW, hkill⟩ := hy n (modPowerKernel M n) (fx4_Vk_isModPowerKernel M n)
    rw [← hL, ← k2 y hyW _ (hs _)]
    refine hkill (fun u => L (e (s u))) ⟨H ⊓ H2 ⊓ H1 ⊓ X.H0, ((hH.inter hH2).inter hH1).inter X.hyp.1.2.1,
      inf_le_right, ⟨?_, fun u u' => ?_⟩, fun σ hσ u hu' => ?_⟩
    · have hq := (isQuotientMap_pr₂ X).restrictPreimage_isOpen (isOpen_modPowerKernel₂ M n)
      rw [hq.continuous_iff]
      refine ((L.continuous_of_finiteDimensional.comp hcont).comp
        (f := fun u : X.pr ⁻¹' (modPowerKernel M n : Set X.F) => (⟨u, hle u.2⟩ : M.up.V))
        (continuous_subtype_val.subtype_mk _)).congr fun u => (k2 u u.2 _ (hs _)).symm
    · rw [← map_add, ← hadd _ (hs1 u) _ (hs1 u')]
      exact k2 _ (V1.mul_mem (hs1 u) (hs1 u')) _ (by rw [hs, map_mul, hs, hs]; rfl)
    · let τ : X.P.H0 := ⟨σ, (X.mem_H0_iff₂ σ).2 σ.2⟩
      have e1 : X.pr (X.P.ρ τ (s u)) = X.ρ σ u := by rw [X.pr_eq τ σ rfl, hs]
      show L (e (s (X.ρ σ u))) = _ * (σ : padicInertiaSubgroup p) • L (e (s u))
      rw [k2 (X.P.ρ τ (s u)) (show X.pr _ ∈ modPowerKernel M n from e1 ▸ hu') _ ((hs _).trans e1.symm),
        hgal τ hσ.1.1.2 _ (hle (hs1 u)), hL, hL, hcrd _ hσ.1.1.1, zpow_one, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      have e2 := RingHom.map_dotProduct (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) a (v.equivFun (e (s u)))
      rw [show (σ : padicInertiaSubgroup p) • (a ⬝ᵥ v.equivFun (e (s u))) = _ from e2, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      show a l * (chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w l * (σ : padicInertiaSubgroup p) • _) =
        chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) • a l * (σ : padicInertiaSubgroup p) • _)
      rw [a1 σ ⟨hσ.1, τ.2⟩ l]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hv l).1 with h | h
      · simp [a0 l h]
      · rw [h, pow_one, mul_left_comm]

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.UniversalNormsCuspSpan

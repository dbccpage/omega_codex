import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.AbelRelation.TorsionPointFibre
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorOnFunctions
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.TransportRankOne.Cof AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 MvPowerSeries
open AbsoluteGrothendieck.TransportRankOne (evZ iA IsPrimePowerTorsionPoint fib senMatrixOnTorsionFibre_holds torsionTranslationRingHom_main)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem evZ_trace_sen_matrix_of_torsion (hI : ClassHypotheses p) {X : Ctx p} {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p X.ρ s) {M : Mod X} (z : Pt M)
    (ζ : Fin M.h → ℂ_[p]) (hζ : IsPrimePowerTorsionPoint p ζ) :
    evZ p ζ M.T.trace = (M.FreeModuleRank : ℂ_[p]) - (M.V.index * s 0 + 1 : ℕ) := by
  classical
  have hp : 3 ≤ p := lt_of_le_of_ne (Fact.out : p.Prime).two_le X.hyp.1.1.symm
  have hS := torsionTranslationRingHom_main p
  obtain ⟨hVo, -, act, c, up, U, hP, ⟨hP1, hF⟩, hB⟩ := exists_pair_foxDerivationMatrix M
  obtain ⟨⟨H, v, w, hH, hv⟩, -⟩ := senMatrixOnTorsionFibre_holds p hp M.d M.e M.FreeModuleRank act c up U M.T hB ζ hζ
  obtain ⟨-, H0', H1, n1, c', hG, hSA⟩ := hB
  obtain ⟨H2, hH2, hyp174, hfix⟩ := AbsoluteGrothendieck.TransportRankOne.Fl.exists_isOpen_evZ_inertiaAction_eq_smul hS hG hζ
  obtain ⟨n, hn⟩ := id hζ
  obtain ⟨⟨g, m, α, β, y, hM, hC⟩, hcu⟩ := hI.cu X M
  obtain ⟨-, -, -, -, -, hspan, -, hz⟩ := hcu g m α β y hM hC
  obtain ⟨a0, t, H3, -, -, hH3, -, -, ht, -⟩ := hz z
  obtain ⟨E, hE, hEC, -⟩ := ((AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.groupRingEvaluationRules_holds (p := p) M.h).2.2 n ζ hn).1
  have hE' : ∀ f, E f = evZ p ζ (iA p f) := fun f => (hE f).trans (evZ_iA_eq_ev ζ f).symm
  obtain ⟨hth, ψ, hψ, hψE⟩ := exists_isPPowerOrderChar_of_torsion hP.2.2.1 hn E hE
  let ψ1 : M.up.V →* ℂ_[p]ˣ := ψ.comp ((X.pr.comp M.up.V.subtype).codRestrict M.V fun y => (M.hV y).1 y.2)
  have hψ1 : ∀ y : M.up.V, (ψ1 y : ℂ_[p]) = E (th p (M.up.ab y)) := fun y => by rw [M.hab _ y.2]; exact hψE _
  have hG2 : H2 ≤ act.G := hyp174.trans hG.1.2
  have hsub : ∀ σ ∈ H2, ∀ f, E (openActionSubst p act σ f) = σ • E f := fun σ hσ f => by
    rw [hE', hE', ← AbsoluteGrothendieck.TransportRankOne.Fl.polydiscAction_iA (act := act), hfix σ hσ _ ((hS _).1 _)]
  let e : X.P.F → Fin M.FreeModuleRank → ℂ_[p] := fun u r => E (M.D u r)
  have hgal : ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H ⊓ H2 → ∀ u ∈ M.up.V, ∀ l, v.equivFun (e (X.P.ρ σ u)) l =
      chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w l * (σ : padicInertiaSubgroup p) • v.equivFun (e u) l := by
    intro σ hσ u hu l
    have : e (X.P.ρ σ u) = fib p U ζ σ (e u) := by
      funext r
      show E (M.D (X.P.ρ σ u) r) = _
      rw [hF.2.2.2.2 σ (hG2 hσ.2) u hu]
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, fib, Matrix.map_apply, map_sum, map_mul, hsub σ hσ.2, ← hE', e]
      rfl
    rw [this, AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.equivFun_fib_eq_chi_pow_mul_smul U ζ v w H (fun l σ hσ => (hv l).2.2 σ hσ) σ hσ.1]
  have hK1 : ∀ σ (hσ : σ ∈ H2) (u : M.up.V), acW p X.P.ρ M.up.V σ u =
      ⟨X.P.ρ ⟨σ, hP1.1 (hG2 hσ)⟩ u, (hP1.2.1 _ (hG2 hσ) _).2 u.2⟩ := fun σ hσ u => CleanQuotientHodgeTate.restrictedAction_eq_of_mem p _ _ _ _
  let Φ : Fin M.FreeModuleRank → M.up.V → ℂ_[p] := fun l u => v.coord l (e u)
  have hZ : ∀ lam : (Fin M.FreeModuleRank → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (fun u : M.up.V => lam (e u)) ∈ crossedHomSubmodule p M.up.V ψ1 :=
    ab0_fibZ hF hn E hE hψ1
  have heb : ∀ r, e (M.up.b r) = Pi.single r 1 := ab0_fibB hF E
  have hlam : ∀ (a : Fin M.FreeModuleRank → ℂ_[p]) (u : M.up.V), (∑ l, a l • Φ l) u = (∑ l, a l • v.coord l) (e u) :=
    fun a u => by simp only [Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply, Φ]
  have hcnt := ab0_desc hp X.hyp.1 hU hVo hψ (H := H ⊓ H2) (hH.inter hH2) (fun σ hσ => hP.1 (hG2 hσ.2))
    (fun σ hσ => hP1.1 (hG2 hσ.2)) (fun σ hσ => hP.2.1 σ (hG2 hσ.2)) X.pr X.pr_cont X.pr_surjective₅ X.pr_eq M.hV
    (ψ1 := ψ1) (fun _ => rfl) Φ w (fun l => hZ _)
    (Fintype.linearIndependent_iff.2 fun a ha l => by
      have h1 : ∑ l, a l • v.coord l = 0 := (Pi.basisFun ℂ_[p] _).ext fun r => by
        rw [Pi.basisFun_apply, ← heb, ← hlam, ha]; rfl
      have h2 := LinearMap.congr_fun h1 (v l)
      simpa [Finsupp.single_apply] using h2)
    (fun φ hφ => by
      let lam := (Pi.basisFun ℂ_[p] (Fin M.FreeModuleRank)).constr ℂ_[p] fun r => φ (M.up.b r)
      have h1 := crossedHom_eq_zero_of_basis_eq_zero X.P.hyp.1.2.2.1 M.up.ex.1 M.up.ex.2.1 (sub_mem hφ (hZ lam)) fun r => by
        rw [Pi.sub_apply, heb, ← Pi.basisFun_apply, Module.Basis.constr_basis, sub_self]
      refine ⟨fun l => lam (v l), (sub_eq_zero.1 h1).trans (funext fun u => ?_)⟩
      rw [hlam]
      exact LinearMap.congr_fun (v.ext fun l => by simp) _)
    (fun l σ hσ u => by
      rw [hK1 σ hσ.2, ← TransportRankOne.TorsionPointFibre₂.chi_pow_eq_cyclotomicCharPow]
      exact hgal ⟨σ, _⟩ hσ u u.2 l)
    (fun l => (hv l).1)
    (fun l hl u hu => by
      have h1 : ∀ f, v.coord l (e (y f)) = 0 := fun f =>
        eq_zero_of_smul_eq_chi_mul_rootOfUnity hp (H := H ⊓ H2 ⊓ H3) ((hH.inter hH2).inter hH3) (pow_ne_zero n (by omega : p ≠ 0)) fun σ hσ => by
          have h2 := hgal ⟨σ, hP1.1 (hG2 hσ.1.2)⟩ hσ.1 _ (y f).2 l
          have h3 : e (X.P.ρ ⟨σ, hP1.1 (hG2 hσ.1.2)⟩ (y f)) =
              (chi p (σ : padicAbsGaloisGroup p) * E (th p (M.up.ab (t f σ)))) • e (y f) := funext fun r => by
            show E (M.D _ r) = _
            rw [(ht f ⟨σ, hP1.1 (hG2 hσ.1.2)⟩ hσ.2).2.2.1, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, hEC]
            rfl
          rw [h3, hl, pow_zero, one_mul, map_smul] at h2
          exact ⟨_, hth _, h2.symm⟩
      have h2 : M.D u ∈ M.C := Submodule.subset_span ⟨u, (X.pr_ker u).1 hu, rfl⟩
      rw [hspan] at h2
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
      have h3 : e u = ∑ f, E (a f) • e (y f) := funext fun r => by
        simp only [e, ← ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      simp only [Φ, h3, map_sum, map_smul, h1, smul_zero, Finset.sum_const_zero])
    (fun σ hσ u => by
      show (ψ1 _ : ℂ_[p]) - 1 = _ * σ • ((ψ1 u : ℂ_[p]) - 1)
      rw [hK1 σ hσ.2, hψ1, hψ1, binomialMonomial_action_eq_openActionSubst hP1 ⟨σ, _⟩ (hG2 hσ.2) u.2, hsub σ hσ.2, chiPow_zero, one_mul]
      exact ((map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _).trans (by rw [map_one]; rfl)).symm)
  obtain ⟨-, -, htr⟩ := PointsSpecialisationsForms.GenusZeroDeterminant.trace_eq_sum_weights_of_eigenbasis (M.T.map (evZ p ζ)) v w v.linearIndependent
    (fun x => ⟨_, (v.sum_repr x).symm⟩) fun l => (hv l).2.1
  have h1 : evZ p ζ M.T.trace = (M.T.map (evZ p ζ)).trace :=
    TransportRankOne.Fl.evZ_sum hS hζ _ fun i r hr => hSA.2.2.1 r hr i i
  have h2 : ∑ l, w l + Fintype.card {l // w l = 0} = M.FreeModuleRank := by
    rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun _ => 1) fun l _ => by have := (hv l).1; split_ifs <;> omega]
    simp
  rw [h1, htr, ← hcnt, eq_sub_iff_add_eq]
  exact_mod_cast h2

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.AbelRelation₂

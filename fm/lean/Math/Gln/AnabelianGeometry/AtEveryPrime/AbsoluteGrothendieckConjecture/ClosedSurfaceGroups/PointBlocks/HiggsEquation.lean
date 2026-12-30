import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.HiggsEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.ActionToEquation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.CocycleModuloCusps

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js Filter Topology PowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}
variable {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
  (hP : Pair p X.P.ρ M.up.V act M.up.ab)
  (hX : IsFoxDerivationMatrix (R := M.FreeModuleRank) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U)
  (hB : Bare p M.d M.e M.FreeModuleRank act c up U M.T)
variable (z : PtAtEveryPrime M) {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
  (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) {res : isometricAutFixing A.H →* A.U} {cc : RingAut z.G.CC → X.F} (hio : A.io = z.G.io)
  (hres : GaussFieldAbelConverse.IsRes A res) (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
  (hco : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
  (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
    factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
variable {x : z.G.CC} (hx : ∀ σ : isometricAutFixing A.H,
    z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))
  (eβ : beta p z.G.io z.G.θ c = z.β)
  {n : ℕ} {W : Matrix (Fin M.FreeModuleRank) (Fin n) (padicIntMvPowerSeries p M.h)} {La : Matrix (Fin n) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)}
  {g : padicIntMvPowerSeries p M.h} (hLa : La * W = g • (1 : Matrix (Fin n) (Fin n) _)) (hg : restrictSeriesHomAtEveryPrime z g ≠ 0)
  (hR : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, ∃ k, M.D y = W *ᵥ k)

include hLa hR in
theorem saturationMatrix_mulVec_D_eq_zero_of_mem_rad_atEveryPrime (y : X.P.F) (hy : y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x) : saturationMatrix W La g *ᵥ M.D y = 0 := by
  obtain ⟨k, e⟩ := hR y hy
  rw [e, saturationMatrix_mulVec_mulVec_eq_zero hLa]

include hLa in
theorem map_leftInverse_mul_map_eq_smul_one_atEveryPrime : La.map (restrictSeriesHomAtEveryPrime z) * W.map (restrictSeriesHomAtEveryPrime z) = restrictSeriesHomAtEveryPrime z g • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [← Matrix.map_mul, hLa]
  ext i j
  simp [Matrix.one_apply, apply_ite (restrictSeriesHomAtEveryPrime z)]

include hP hX hB hio hres hV hco hx eβ hLa hg hR in
theorem higgs_components_equation_mod_cusps_atEveryPrime {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hW1 : ∀ σ ∈ act.G ⊓ H, ∀ f, ∃ t : padicIntMvPowerSeries p M.h, auxiliaryActionDatum p act U σ (fun r => W r f) = t • fun r => W r f)
    {y : Fin n → z.G.CC} (hW2 : ∀ f, IsEig z.β z.T (y f) fun r => W.map (restrictSeriesHomAtEveryPrime z) r f)
    {N : Fin (M.d + 1) → Fin M.FreeModuleRank → PowerSeries z.G.CC}
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) N) (k : Fin (M.d + 1)) :
    (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ N k = restrictSeriesHomAtEveryPrime z g • N k ∧
    (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ (restrictSeriesHomAtEveryPrime z g • ThetaConnection z.T (es x • N k) -
      (PowerSeries.X * derivative (R := z.G.CC) (restrictSeriesHomAtEveryPrime z g)) • (es x • N k) -
      ((1 + C x * PowerSeries.X) * restrictSeriesHomAtEveryPrime z g) • (es x • N k)) = 0 := by
  have hQ := saturationMatrix_mulVec_D_eq_zero_of_mem_rad_atEveryPrime hLa hR
  have hL' := map_leftInverse_mul_map_eq_smul_one_atEveryPrime z hLa
  have eQ := saturationMatrix_map W La g (restrictSeriesHomAtEveryPrime z)
  have hHy := W71.etaExistsUnique_holds₂ p
  have hQN : (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ N k = restrictSeriesHomAtEveryPrime z g • N k := by
    have h1 := HS_lin hS ((saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z)) fun δ _ _ => de_fixes_restrictSeriesHom_atEveryPrime z δ _
    have h2 := higgsComponents_smul_of_fixed hS _ fun δ => de_fixes_restrictSeriesHom_atEveryPrime z δ g
    rw [eQ] at h1 h2 ⊢
    simp only [saturationMatrix_mulVec_saturationMatrix hL'] at h1
    exact congrFun (HS_uniq hHy h1 h2) k
  have hΦW : ∀ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) ∈ act.G ⊓ H → ∀ k, (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ
      sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (W.map (restrictSeriesHomAtEveryPrime z) *ᵥ k) = 0 := fun σ hσ k => by
    choose t ht using hW1 _ hσ
    have h1 : ∀ f r, ∑ l, onZ z.G.io z.β (U (res σ) r l) * rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p)))
        (restrictSeriesHomAtEveryPrime z (W l f)) = restrictSeriesHomAtEveryPrime z (W r f) * restrictSeriesHomAtEveryPrime z (t f) := fun f r => by
      have h2 := congrFun (sectionAction_restrictSeriesHom_atEveryPrime (U := U) z hB.1 eβ hσ.1 (isometricAutFixing_lies_over_res_atEveryPrime z hL A hio hres σ) fun r => W r f) r
      rw [ht, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm] at h2
      exact h2
    rw [show sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (W.map (restrictSeriesHomAtEveryPrime z) *ᵥ k) = W.map (restrictSeriesHomAtEveryPrime z) *ᵥ
      fun f => restrictSeriesHomAtEveryPrime z (t f) * rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (k f) from funext fun r => by
        simp only [sectionAction, semilinearMatrixAction₃, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum,
          ← mul_assoc, ← h1, Finset.sum_mul]
        exact Finset.sum_comm, eQ, saturationMatrix_mulVec_mulVec_eq_zero hL']
  refine ⟨hQN, ?_⟩
  have hO : IsOpen ((act.G ⊓ H : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := act.G_open.inter hH
  have h9 := eigen_equation_mod_of_action_mod_atEveryPrime (W71.Ch.two_le_prime_of_towerOfLevels_atEveryPrime X) hB z.G hL A res hio hres _ hO eβ _ (fun _ => rfl) hW2 hL' hg
    (eQ ▸ hΦW) (N k) (eQ ▸ hQN) (fun σ hσ => ?_) x
  · rw [eQ]
    exact h9
  have hov := isometricAutFixing_lies_over_res_atEveryPrime z hL A hio hres σ
  set γ := rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (restrictSeriesHomAtEveryPrime z g) with hγ
  have γf : ∀ δ : z.G.De, mapSeriesCoeffs δ γ = γ := fun δ => by rw [hγ, act_restrictSeriesHom_atEveryPrime z hB.1 eβ hσ.1 hov, de_fixes_restrictSeriesHom_atEveryPrime]
  have hU : ∀ v, ((saturationMatrix W La g * U (res σ)).map (restrictSeriesHomAtEveryPrime z) *ᵥ fun l =>
      rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (v l)) = (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ
        sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) v := fun v => by
    rw [Matrix.map_mul, ← mulVec_mulVec]
    congr 1
    funext r
    simp only [sectionAction, semilinearMatrixAction₃, Matrix.mulVec, dotProduct, Matrix.map_apply, restrictSeriesHom_apply_atEveryPrime]
  have h6 := mulVec_higgs_eq_chi_smul (W71.w71_Ex_atEveryPrime p).1 hHy hS (higgsComponents_smul_of_fixed hS γ γf) hov ((saturationMatrix W La g * U (res σ)).map (restrictSeriesHomAtEveryPrime z))
    (fun δ _ _ => de_fixes_restrictSeriesHom_atEveryPrime z δ _) (γ • (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x σ.1)
    ⟨{x0}, basePoint_finsetAlgebraicOver_FF_atEveryPrime z hL, fun δ hδ δ' e r => by
      have h0 := hδ x0 (Finset.mem_singleton_self _)
      have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
      have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
      have h7 := mulVec_expTwistedCochain_mul_apply_atEveryPrime hX z hL A hres hV hco hx hQ δ' h0' σ r
      rw [show δ'.1 * σ.1 = σ.1 * (isometricAutOfFixesAtEveryPrime z hL A δ h0).1 from RingEquiv.ext e,
        mulVec_expTwistedCochain_mul_sectionAction_atEveryPrime hP hX hB z hL A hio hres hV hco hx eβ hQ σ hσ.1] at h7
      have h8 : (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1 = restrictSeriesHomAtEveryPrime z g • expTwistedCochainAtEveryPrime z cc x δ.1 -
          W.map (restrictSeriesHomAtEveryPrime z) *ᵥ (La.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) := by rw [eQ, saturationMatrix_mulVec]
      rw [hU, h8, sectionAction_sub, sectionAction_smul, mulVec_sub, hΦW σ hσ, sub_zero, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, γf, Pi.add_apply, isometricAutOfFixesAtEveryPrime] at h7 ⊢
      linear_combination -γ * h7⟩ k
  rw [hU, eQ] at h6
  exact h6

include hres hV hx in
theorem dd_higgs_component_eq_zero_atEveryPrime (hdd : ∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1)
    (hW : ∀ f, dd z.β M.δ (fun r => W.map (restrictSeriesHomAtEveryPrime z) r f) = 0)
    {N : Fin (M.d + 1) → Fin M.FreeModuleRank → PowerSeries z.G.CC}
    (hS : hasHiggsComponents (fun δ : z.G.De => (saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) N) (k : Fin (M.d + 1)) :
    dd z.β M.δ (N k) = 0 := by
  let Φ : Matrix (Fin 1) (Fin M.FreeModuleRank) (PowerSeries z.G.CC) := Matrix.of fun _ r => es (z.β (M.δ r)) - 1
  have hΦ : ∀ v, (Φ *ᵥ v) 0 = dd z.β M.δ v := fun v =>
    show ∑ r, Φ 0 r * v r = _ from Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h1 := HS_lin hS Φ fun δ _ r => by
    simp only [Φ, Matrix.of_apply, map_sub, map_one, fieldExtension_map_es]
    exact congrArg (fun t => es t - 1) (δ.2.2 _ (beta_mem_FF₂_atEveryPrime z _))
  have h2 : hasHiggsComponents (fun δ : z.G.De => Φ *ᵥ ((saturationMatrix W La g).map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1)) fun _ => 0 :=
    ⟨fun _ => restrictSeriesHomAtEveryPrime z g * es (-x), fun n => ⟨{x0}, basePoint_finsetAlgebraicOver_FF_atEveryPrime z hL, fun δ hδ r => ⟨fun _ => by simp, by
      have h0 := hδ x0 (Finset.mem_singleton_self _)
      have h3 : dd z.β M.δ (expTwistedCochainAtEveryPrime z cc x δ.1) = mapSeriesCoeffs δ (es (-x)) - es (-x) := by
        rw [expTwistedCochainAtEveryPrime, dd_series_smul]
        simp only [restrictSeriesHom_apply_atEveryPrime]
        rw [hdd _ (liftToMarked_mem_atEveryPrime (cocycle_mem_V_of_fixes_basePoint_atEveryPrime z hL A hV δ h0)), pr_liftToMarked_atEveryPrime, fieldExtension_map_es, mul_sub, ← expSeries_add₅, mul_one,
          RingHom.coe_coe, map_neg]
        congr 2
        linear_combination sub_eq_neg_beta_ab_of_fixed_atEveryPrime z hL A hres hx δ h0
      beta_reduce
      rw [Subsingleton.elim r 0, hΦ, saturationMatrix_map, saturationMatrix_mulVec, dd_map_sub, dd_series_smul, h3, EigensectionsModSubmodule.sc_mv, dd_finset_sum]
      simp only [dd_series_smul, hW]
      simp [de_fixes_restrictSeriesHom_atEveryPrime, mul_sub]⟩⟩⟩
  rw [← hΦ]
  exact congrFun (congrFun (HS_uniq (W71.etaExistsUnique_holds₂ p) h1 h2) k) 0

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt

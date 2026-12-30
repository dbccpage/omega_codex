import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.CocycleModuloCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.FormsKillingCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.WeightedForms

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
  {Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)} (hQ : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x, Q *ᵥ M.D y = 0)

def expTwistedCochainAtEveryPrime (cc : RingAut z.G.CC → X.F) (x : z.G.CC) (σ : RingAut z.G.CC) : Fin M.FreeModuleRank → PowerSeries z.G.CC :=
  es (-x) • fun r => restrictSeriesHomAtEveryPrime z (M.D (liftToMarkedAtEveryPrime X (cc σ)) r)

theorem mulVec_expTwistedCochain_apply_atEveryPrime (Q : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M.h)) (σ : RingAut z.G.CC) (r : Fin M.FreeModuleRank) :
    (Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x σ) r = es (-x) * restrictSeriesHomAtEveryPrime z ((Q *ᵥ M.D (liftToMarkedAtEveryPrime X (cc σ))) r) := by
  rw [expTwistedCochainAtEveryPrime, mulVec_smul, map_restrictSeriesHom_mulVec_atEveryPrime]
  rfl

include hres hx in
theorem sub_eq_neg_beta_ab_of_fixed_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) : δ.1 x - x = -z.β (M.ab (cc δ.1)) := by
  have h1 := hx (isometricAutOfFixesAtEveryPrime z hL A δ h0)
  rw [res_isometricAutOfFixes_eq_one_atEveryPrime z hL A hres] at h1
  simpa [chi_map_one, isometricAutOfFixesAtEveryPrime] using h1

include hX hres hV hco hQ in
theorem restrictSeriesHom_mulVec_D_mul_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) (r : Fin M.FreeModuleRank) :
    restrictSeriesHomAtEveryPrime z ((Q *ᵥ M.D (liftToMarkedAtEveryPrime X (cc (δ.1 * τ.1)))) r) = restrictSeriesHomAtEveryPrime z ((Q *ᵥ M.D (liftToMarkedAtEveryPrime X (cc δ.1))) r) +
      es (z.β (M.ab (cc δ.1))) * mapSeriesCoeffs δ (restrictSeriesHomAtEveryPrime z ((Q *ᵥ M.D (liftToMarkedAtEveryPrime X (cc τ.1))) r)) := by
  rw [cocycle_mul_of_fixes_basePoint_atEveryPrime z hL A hres hco δ h0, mulVec_D_liftToMarked_mul_atEveryPrime hX hQ (cocycle_mem_V_of_fixes_basePoint_atEveryPrime z hL A hV δ h0) (hV τ), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_mul, restrictSeriesHom_th_atEveryPrime, de_fixes_restrictSeriesHom_atEveryPrime]

include hX hres hV hco hx hQ in
theorem mulVec_expTwistedCochain_mul_apply_atEveryPrime (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) (r : Fin M.FreeModuleRank) :
    (Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x (δ.1 * τ.1)) r = (Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) r +
      mapSeriesCoeffs δ ((Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x τ.1) r) := by
  simp only [mulVec_expTwistedCochain_apply_atEveryPrime, restrictSeriesHom_mulVec_D_mul_atEveryPrime hX z hL A hres hV hco hQ δ h0, map_mul, fieldExtension_map_es, mul_add, ← mul_assoc, ← expSeries_add₅]
  congr 3
  rw [RingHom.coe_coe, map_neg]
  linear_combination sub_eq_neg_beta_ab_of_fixed_atEveryPrime z hL A hres hx δ h0

include hP hX hB hio hres hV hco hx eβ hQ in
theorem mulVec_expTwistedCochain_mul_sectionAction_atEveryPrime (σ : isometricAutFixing A.H) (hσ : (res σ : padicInertiaSubgroup p) ∈ act.G) (τ : isometricAutFixing A.H) :
    Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x (σ.1 * τ.1) = Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x σ.1 + Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ
      sectionAction z.G z.β (U (res σ)) σ.1 (res σ : padicInertiaSubgroup p) (expTwistedCochainAtEveryPrime z cc x τ.1) := by
  have hP' := pair_of_pair_cover_atEveryPrime M act hP
  have h2 : cc (σ.1 * τ.1) = _ := hco σ τ ⟨_, hP'.1 hσ⟩ rfl
  have h5 : rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (es (-x)) = es (-x) * es (z.β (M.ab (cc σ.1))) := by
    rw [semilinearMap_es, ← expSeries_add₅, RingHom.coe_coe, map_neg]
    congr 1
    linear_combination -hx σ
  funext r
  rw [Pi.add_apply, mulVec_expTwistedCochain_apply_atEveryPrime, mulVec_expTwistedCochain_apply_atEveryPrime, expTwistedCochainAtEveryPrime, sectionAction_smul, sectionAction_restrictSeriesHom_atEveryPrime z hB.1 eβ hσ (isometricAutFixing_lies_over_res_atEveryPrime z hL A hio hres σ),
    mulVec_smul, map_restrictSeriesHom_mulVec_atEveryPrime, h5, h2, mulVec_D_liftToMarked_mul_atEveryPrime hX hQ (hV σ) ((hP'.2.1 ⟨_, hP'.1 hσ⟩ hσ _).mpr (hV τ)),
    mulVec_D_liftToMarked_rho_atEveryPrime hP hX hQ _ hσ (hV τ)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, restrictSeriesHom_th_atEveryPrime]
  ring

include hP hX hres hV hco hfac hx hQ in
theorem exists_hol_higgs_expTwistedCochain_atEveryPrime : ∃ N : Fin (M.d + 1) → Fin M.FreeModuleRank → PowerSeries z.G.CC, (∀ k r, Hol z.β ((es x • N k) r)) ∧
    hasHiggsComponents (fun δ : z.G.De => Q.map (restrictSeriesHomAtEveryPrime z) *ᵥ expTwistedCochainAtEveryPrime z cc x δ.1) N := by
  classical
  have hβ := beta_eq_sum_single₂_atEveryPrime z
  have cc1 : cc 1 = 1 := by
    have h0 := hco 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h0
    exact mul_eq_left.mp h0.symm
  choose w hw1 hw2 using fun r => W71.higgsComponentsHolomorphic_holds p _ M.h z.G z.β x (fun δ => M.ab (cc δ.1))
    (fun δ => restrictSeriesHomAtEveryPrime z ((Q *ᵥ M.D (liftToMarkedAtEveryPrime X (cc δ.1))) r)) {x0} hβ (beta_mem_FF₂_atEveryPrime z) (basePoint_finsetAlgebraicOver_FF_atEveryPrime z hL)
    (fun δ h0 => sub_eq_neg_beta_ab_of_fixed_atEveryPrime z hL A hres hx δ (h0 x0 (Finset.mem_singleton_self _)))
    (fun δ τ h0 h1 => restrictSeriesHom_mulVec_D_mul_atEveryPrime hX z hL A hres hV hco hQ δ (h0 x0 (Finset.mem_singleton_self _))
      (isometricAutOfFixesAtEveryPrime z hL A τ (h1 x0 (Finset.mem_singleton_self _))) r)
    fun ρ Ξ ρ0 ρt ρω hΞ ε ε0 => by
      obtain ⟨k, hk⟩ := W71.w71_Cont p z.G.CC z.G.io M.h z.β z.G.io_norm hβ ρ Ξ ρ0 ρt ρω hΞ ε ε0
      obtain ⟨W, W1, W2⟩ := exists_isOpen_mulVec_D_mem_pow_atEveryPrime hP hX hQ k
      obtain ⟨T, hT, e⟩ := hfac W W1
      refine ⟨insert x0 T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ W71.Pn.isAlgebraicOverSubfield_generator_of_genOver hL)
        fun hs => ?_, fun δ hδ => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := hT s hs
        exact W71.Pn.isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, q0, fun n => A.H_le (q1 n), q2⟩
      · have h1 := QuotientGroup.eq.mp (e (isometricAutOfFixesAtEveryPrime z hL A δ (hδ x0 (Finset.mem_insert_self _ _))) 1
          fun s hs => hδ s (Finset.mem_insert_of_mem hs))
        rw [OneMemClass.coe_one, cc1, mul_one, inv_mem_iff] at h1
        simp only [restrictSeriesHom_apply_atEveryPrime]
        exact hk _ (W2 _ h1 r)
  refine ⟨fun k r => es (-x) * w r k, fun k r => ?_, hasHiggsComponents_of_coeff (by simpa only [mulVec_expTwistedCochain_apply_atEveryPrime] using hw2)⟩
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← expSeries_add₅, add_neg_cancel, expSeries_zero₅, one_mul]
  exact hw1 r k

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt

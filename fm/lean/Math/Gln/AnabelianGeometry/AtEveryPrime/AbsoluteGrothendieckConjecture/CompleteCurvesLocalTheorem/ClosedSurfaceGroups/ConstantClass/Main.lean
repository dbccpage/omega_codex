import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.ConstantClass.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WeightZeroCycleConstantClassAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) S lam,
    ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam → ∀ (H : Subgroup (padicInertiaSubgroup p)) (q : ℕ)
      (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (a : Fin q → Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) → TwV p act c U H W a →
    Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) S = Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) (Set.range W) →
    (∀ i, dZ p δ (W i) = 0) → ∀ m0 : Fin R → padicIntMvPowerSeries p (d + 1 + e),
    LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) (Fin.cons m0 W : Fin (q + 1) → Fin R → padicIntMvPowerSeries p (d + 1 + e)) →
    dZ p δ m0 = 0 → IsWeightZeroModTwistedValues p T W m0 →
    ∀ (G : GaussField₂ p (d + 1)) (β : (Fin (d + 1 + e) → ℤ_[p]) → G.CC), β = beta p G.io G.θ c → Function.Injective β →
    ∀ T' : Matrix (Fin R) (Fin R) (PowerSeries G.CC), ClosedSurfaceClasses.Grd (p := p) G.FF β (T.map (onS G.io β))
      (fun r => es (β (δ r)) - 1) (Submodule.span (PowerSeries G.CC) (Set.range fun i r => onZ G.io β (W i r))) T' →
    (∀ x, KK β T' δ x ≠ ⊥ → G.IsContinuousHomOnOpenSubgroup (G.PP β x) ∧
      ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF L x0 F ∧
        ∀ σ : G.De, (∀ a ∈ L, σ.1 a = a) → Eqv β x (σ.1 x)) →
    ∃ x, ∃ v ∈ KK β T' δ x, G.hy (G.PP β x) = 0 ∧
      ∀ (g : PowerSeries G.CC) (f : Fin q → PowerSeries G.CC),
        g • v = ∑ i, f i • (fun r => onZ G.io β (W i r)) → g = 0

set_option maxHeartbeats 400000 in
theorem weightZeroCycleConstantClass_of_eigensections₂_atEveryPrime (h1 : SurfaceGroupEigensections p) (h2 : MinorLogDerivIndependent p) (hTJ : ClosedSurfaceClasses.UnconditionalSenOperator.SenOperatorOnJetEigenvectorsAtEveryPrime p) (hEi : ClosedSurfaceClasses.UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) : WeightZeroCycleConstantClassAtEveryPrime p := by
  intro hp3 d e R act c up U T δ S lam hB H q W a hHo hact hW hSW hWd m0 hli hd0 hw0 G β hβ hinj T' hT' hcl
  have hEx := W71.w71_Ex_atEveryPrime p
  have hSh := torsionTranslationRingHom_main p
  have hε := hEx.1
  obtain ⟨g1, g2, g3, -, -, xs, ws, -, hEB, -⟩ := hT'
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  have hB0 : ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T :=
    ⟨hHT, H0, H1, n1, c1, ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, trivial⟩, hSA⟩
  obtain ⟨t, u, hL⟩ := hSA.2.2.2.2.1
  obtain ⟨m, E, La, La', g, C, C', B', hEd, hF⟩ := exists_isFlatModWeightOne_atEveryPrime p hp3 d e R act c up U T δ S lam hB H q W a hHo hact hW
    hSW hWd m0 hli hd0 hw0 t u hL (isThetaEigenOneAtTorsion_of_twisted_atEveryPrime hSh hTJ hp3 hB H hHo hW hL)
  obtain ⟨⟨j, hj, hjC⟩, -, hlin, hO⟩ := W71.restrictionToSigmaRingHom_holds p d e c up G.CC G.io G.θ
  replace hlin := hlin hHT.2.2.1
  obtain ⟨ht, hu, hE⟩ := hO act t u hHT hL
  obtain ⟨y, hy⟩ := hW
  have hEig := fun i => hEi hp3 d e R act c up U T hB0 H (W i) 1 (y i) (a i) hHo
    (fun σ hσ => by rw [pow_one]; exact (hy i σ hσ).1) (fun σ hσ => (hy i σ hσ).2) G.CC G.io G.θ
  rw [← hβ] at hj ht hu hE hlin hEig
  have hjf : (onS G.io β : _ → PowerSeries G.CC) = j := funext fun f => (hj f).symm
  have hjZ : ∀ f, onZ G.io β f = j (iA p f) := fun f => (hj _).symm
  simp only [hjZ] at hEig g2 g3 ⊢
  rw [hjf] at ht hu hE hEig g2 g3
  obtain ⟨hF1, hF2, -, -, -, -, -, -, hth, hF9⟩ := W71.discFunctionProperties_holds₃ p G.CC G.io _ β G.io_norm hlin
  have hHol : ∀ f, ConvergesOnOpenPolydisc₂ p f → Hol β (j f) := fun f hf => hj f ▸ (hF9 f hf).1
  have hZ := (hSh (d + 1 + e)).1
  have hb0 : β 0 = 0 := by rw [hlin]; simp
  have hba : ∀ a b, β (a + b) = β a + β b := fun a b => by
    rw [hlin (a + b), hlin a, hlin b]
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hbm : ∀ a, β a ∈ G.FF := fun a => by
    rw [hβ]
    exact sum_mem fun j _ => mul_mem (sz_theta_mem G j) (gaussField_io_mem G _)
  have hadd : ∀ f g, Hol β f → Hol β g → Hol β (f + g) := fun f g a b r hr => (hF1 r hr f g (a r hr) (b r hr)).1
  have hmul : ∀ f g, Hol β f → Hol β g → Hol β (f * g) :=
    fun f g a b r hr => (hF1 r hr f g (a r hr) (b r hr)).2.1
  have hCd : ∀ l r r', ConvergesOnOpenPolydisc₂ p (C l r r') := fun l r r' => ((divisionLeadingForm_holds₂_atEveryPrime p hp3 _).1 _ (hF.2.2.1 l r r')).1
  have hCk : ∀ l r r', Hol β (((PowerSeries.C (G.θ l) : PowerSeries G.CC) • (C l).map j) r r') :=
    fun l r r' => hmul _ _ (sz_hol_C _ hb0 _) (hHol _ (hCd l r r'))
  obtain ⟨ζ, hζ, hgen⟩ := Res.transportGenerationReduction_holds_atEveryPrime p hEx hSh _ g hF.2.1.1
  obtain ⟨n0, l, hl⟩ := sz_chr_ex hε ζ hζ
  have he : ∀ n, G.io (eps p n) ^ p ^ n = 1 := fun n => by rw [← map_pow, isCompatibleRootsOfUnity_pow_eq_one hε, map_one]
  have hT : ∀ n l', Tors β (sz_chr n _ (he n) l') ∧ ∀ a, sz_chr (p := p) n _ (he n) l' a ^ p ^ n = 1 := by
    intro n l'
    have : ∀ a, sz_chr (p := p) n _ (he n) l' a ^ p ^ n = 1 := fun a => by
      rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]
    refine ⟨⟨⟨n, this⟩, fun a ha => ?_⟩, this⟩
    rw [hinj (ha.trans hb0.symm), AddChar.map_zero_eq_one]
  have hval : ∀ i, ∀ᶠ n in atTop, val β (sz_chr n _ (he n) (sz_l p l n0 i n)) (j (iA p g)) ≠ 0 := by
    intro i
    filter_upwards [hgen i, eventually_ge_atTop n0] with n hn hn0
    have htor : IsPrimePowerTorsionPoint p (Function.update ζ i (ζ i * eps p n)) := ⟨n, fun i' => by
      rw [hl i n hn0, ← pow_mul, mul_comm, pow_mul, isCompatibleRootsOfUnity_pow_eq_one hε, one_pow]⟩
    rw [hj, (hF9 _ (hZ g)).2 _ (Function.update ζ i (ζ i * eps p n)) (hT n _).1 (fun i' => by
      rw [sz_chr_single, hl i n hn0, map_pow]), (((hSh _).2.2.2.2.2 _ htor).1 _ (hZ g)).2]
    exact (map_ne_zero _).2 hn
  have hg : j (iA p g) ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (hval ⟨0, by omega⟩).exists
    apply hn
    rw [h0, ← map_zero (PowerSeries.C (R := G.CC)), (hF2 _ (hT n _).1).2.2.2.1]
  have hΓ : ∀ r r', Hol β ((∑ l, (PowerSeries.C (G.θ l) : PowerSeries G.CC) • (C l).map j) r r') := by
    intro r r'
    rw [Matrix.sum_apply]
    exact Finset.sum_induction _ (Hol β) hadd (by simpa using sz_hol_C β hb0 0) fun l _ => hCk l r r'
  have hes : ∀ a, es (β a) = j (iA p (th p a)) := fun a => by rw [← hth, hjZ]
  have hcol : ∀ w : Fin R → padicIntMvPowerSeries p (d + 1 + e), dZ p δ w = 0 →
      (fun r => j (iA p (w r))) ⬝ᵥ (fun r => es (β (δ r)) - 1) = 0 := by
    intro w hw
    have := congrArg (fun f => j (iA p f)) hw
    simpa only [dZ, iA, map_sum, map_mul, map_sub, map_one, map_zero, hes, dotProduct] using this
  have hSub0 := flat_connection_on_subspace hF β G.θ j ht hu hE hg (fun f => hHol _ (hZ f)) hΓ fun i =>
    ⟨_, fun r => hHol _ (hZ _), fun r => by have := hEig i r; rwa [Nat.cast_one] at this⟩
  have hSub := eigensection_subconnection_of_mem_span hSub0 g2 fun k => g3 _ ((dotProduct_comm _ _).trans (hcol _ (hEd k)))
  obtain ⟨x, v, hv0, hv⟩ := h1 _ _ _ _ _ G β _ xs ws _ _ _ _ _ _ hlin hEB hF.1 hSub
  have hdv : dd β δ v = 0 := by
    apply mul_left_cancel₀ hg
    have e1 : Matrix.vecMul (fun r => es (β (δ r)) - 1) ((E.map (iA p)).map j) = 0 :=
      funext fun k => (dotProduct_comm _ _).trans (hcol _ (hEd k))
    have e2 : Matrix.vecMul (fun r => es (β (δ r)) - 1) (((Matrix.of W).transpose.map (iA p)).map j) = 0 :=
      funext fun k => (dotProduct_comm _ _).trans (hcol _ (hWd k))
    have e3 := congrArg ((fun r => es (β (δ r)) - 1) ⬝ᵥ ·) hv.2
    simp only [dotProduct_add, Matrix.dotProduct_mulVec _ ((E.map (iA p)).map j), e1, e2, zero_dotProduct,
      Matrix.dotProduct_mulVec _ (((Matrix.of W).transpose.map (iA p)).map j), add_zero, dotProduct_smul] at e3
    rw [mul_zero, ← e3, dotProduct_comm]
    rfl
  have hmem : v ∈ KK β T' δ x := Submodule.subset_span ⟨hv.1, hdv⟩
  refine ⟨x, v, hmem, ?_, fun g' f hf => ?_⟩
  swap
  · have e1 : (((Matrix.of W).transpose.map (iA p)).map j).mulVec f = ∑ i, f i • fun r => j (iA p (W i r)) := by
      funext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have e2 := congrArg ((La.map (iA p)).map j).mulVec hf
    rw [← e1, Matrix.mulVec_mulVec, hSub.1.2.2.1, Matrix.zero_mulVec, Matrix.mulVec_smul] at e2
    exact (smul_eq_zero.1 e2).resolve_right hv0
  obtain ⟨hx, L, x0, F, hLF, hLx⟩ := hcl x fun h0 => hv0 (by
    rw [h0, Submodule.mem_bot] at hmem
    rw [hmem, Matrix.mulVec_zero])
  have hle := gaussField_le_of_genOver G hLF
  have hEq : ∀ σ : isometricAutFixing L, Eqv β x (σ.1 x) := fun σ => hLx (sz_j G hle σ) σ.2.2
  obtain ⟨⟨D, hD⟩, hη⟩ := (W71.etaExistsUnique_holds₂ p _ (d + 1 + e) G).2.2 L x0 F hLF
  have hH := hom_PP_of_eqv G β hinj hba hbm x hx hle hEq
  have hDE := (Der.transportDerivationReduction_holds p (W71.discFunctionProperties_holds₃ p) (W71.functionsDirectSumDecomposition_holds p) (W71.restrictionToSigmaRingHom_holds p) (W71.etaBoundByIndex_holds p) (W71.etaExistsUnique_holds₂ p) GaussFieldAbelConverse.integralGeneratorDifferentBound_holds
    _ _ G β L x0 F hLF D hD hlin hbm).1
  have hco : ∀ f n, PowerSeries.coeff n (j f) ∈ G.FF := fun f n => hj f ▸ (hDE f c hHT.2.2.1 hβ).1 n
  obtain ⟨μ, hμ, h3⟩ := h2 _ _ _ _ _ G β _ xs ws _ _ _ _ _ _ hlin hbm hEB hSub g1
    (fun _ _ _ => hco _ _) (fun _ _ _ => hco _ _) (fun _ _ _ => hco _ _) (fun _ _ _ => hco _ _) (fun r r' n => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, PowerSeries.coeff_C_mul]
      exact sum_mem fun l _ => mul_mem (sz_theta_mem _ _) (hco _ _)) (hco _) L x0 F hLF D x hD hEq ⟨v, hv0, hv⟩
  funext i k
  have hDk : ∀ f, CoefficientwiseDerivation₂ (D k) (j f) = PowerSeries.C (G.θ k) * PowerSeries.X * j (auxiliaryDerivationDatum p (c k) f) := fun f => by
    rw [hj, hj]; exact (hDE f c hHT.2.2.1 hβ).2 k
  obtain ⟨γ, hγ⟩ := h3 k _ (hCk k) ⟨PowerSeries.C (G.θ k) * j (auxiliaryDerivationDatum p (c k) (iA p g)), hmul _ _ (sz_hol_C _ hb0 _)
      (hHol _ (Hd_dth hSh _ _ (hZ g))), by rw [hDk]; ring⟩
    (senDerivation_commutes_with_restriction hF.2.2.2.2 G.θ j ht hE (D k) k hDk (fun f => coefficientwiseDerivation_sum_C_mul (G.ext hLF) hD k (fun l => j (f l))
      (fun l n => hle (hco _ n)) fun l => hle (sz_theta_mem _ l)) _ _ rfl rfl)
  have hε' : isCompatibleRootsOfUnity p fun n => G.io (eps p n) := GaussFieldAbelConverse.HiggsFieldBound.et_eps_map G.io hε
  have h0 := sz_fin GaussFieldAbelConverse.etaFormProperties_holds₂ (G.ext hLF) hε' hD _ hH μ hμ k i l n0 γ (by
    filter_upwards [hval i] with n hn
    obtain ⟨a, ha, haL, hσ, hda⟩ := hγ _ n (hT n _).1 (hT n _).2 hn
    refine ⟨a, ha, haL, fun σ => ?_, hda⟩
    rw [hσ σ _ (apply_eq_add_beta_PP₂ G β x (sz_j G hle σ) (hEq σ)), sz_chr_pow])
  have h4 := (hη (sz_j G hle) (G.PP β x) (fun _ => rfl) hH).2 D hD i k
  exact (mul_eq_zero.1 (h4.trans h0)).resolve_right (gaussField_variable_ne_zero (G.ext hLF) k)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.S0

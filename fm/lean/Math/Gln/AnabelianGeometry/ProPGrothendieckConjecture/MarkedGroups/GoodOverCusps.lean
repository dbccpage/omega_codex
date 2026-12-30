import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main
import Gln.ForMathlib.Compatibility.MemLp

open AbsoluteGrothendieck

namespace ProPGrothendieck.D.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]

export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 (Rad Good)

def IsFreeMarkedGroup (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop :=
  (p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧ isJointlyContinuousAction p H0 F ρ ∧ 2 ≤ g) ∧
    (∀ (V : Subgroup F) (R : ℕ) (b : Fin R → V), IsOpen (V : Set F) → IsFreeProPBasis p V R b → 2 ≤ R) ∧ α = β ∧ Rad x = ⊥

structure Ctx where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  g : ℕ
  n : ℕ
  α : Fin g → F
  β : Fin g → F
  x : Fin n → F
  hyp : IsFreeMarkedGroup p H0 F ρ α β x
  good : Good p ρ (Rad x)

attribute [instance] Ctx.iG Ctx.iT Ctx.iTG Ctx.iC Ctx.iH Ctx.iD

variable {p}

def IsMod (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (ab : X.F → Fin (d + 1 + e) → ℤ_[p])
    (D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  IsOpen (V : Set X.F) ∧ IsFreeProPBasis p V R b ∧
  ∃ (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    Pair p X.ρ V act ab ∧ IsFoxDerivationMatrix (R := R) (m := 0) p X.ρ V V act ab b Fin.elim0 D U ∧ Bare p d e R act c up U T

structure Mod (X : Ctx p) where
  V : Subgroup X.F
  d : ℕ
  e : ℕ
  R : ℕ
  b : Fin R → V
  ab : X.F → Fin (d + 1 + e) → ℤ_[p]
  D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))
  ex : IsMod X V d e R b ab D T
  cap : Rad X.x ≤ V ∧ ∀ y ∈ Rad X.x, ab y = 0

namespace Mod
variable {X : Ctx p} (M : Mod X)
abbrev h : ℕ := M.d + 1 + M.e
abbrev B : Type := Fin M.h → ℤ_[p]
def IsFull : Prop :=
  ∀ v : M.V, M.ab (v : X.F) = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, (∀ y : M.V, (y : X.F) ∈ Rad X.x → φ y = 0) → φ v = 0
def IsModPowerKernel (k : ℕ) (W : Subgroup X.F) : Prop := ∀ v, v ∈ W ↔ v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i
def Perfect : Prop := ∀ v ∈ M.V, v ∈ Cusp X.x → M.ab v = 0 → v = 1
def FormHasWeight₃ (k : ℤ) (c : Fin M.h → ℂ_[p]) : Prop := (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V k
end Mod

structure Pt {X : Ctx p} (M : Mod X) where
  c : Fin (M.d + 1) → Fin M.h → ℂ_[p]
  c_wt : ∀ j, M.FormHasWeight₃ 1 (c j)
  c_ind : LinearIndependent ℂ_[p] c
  G : GaussField₂ p (M.d + 1)

namespace Pt
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def β (a : M.B) : z.G.CC := ∑ j, z.G.θ j * z.G.io (form (z.c j) a)
def T : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC) := M.T.map (onS z.G.io z.β)
def K (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) := KK z.β z.T (fun r => M.ab (M.b r)) x
def m (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.K x)
def RepresentsClass₄ (x : z.G.CC) : Prop := 0 < z.m x
def Reps (XX : Finset z.G.CC) : Prop :=
  (∀ x ∈ XX, z.RepresentsClass₄ x) ∧ (∀ x ∈ XX, ∀ x' ∈ XX, Eqv z.β x x' → x = x') ∧ ∀ x, z.RepresentsClass₄ x → ∃ x0 ∈ XX, Eqv z.β x0 x
def P (x : z.G.CC) : z.G.De → M.B := z.G.PP z.β x
def eta (x : z.G.CC) : Fin M.h → Fin (M.d + 1) → z.G.CC := z.G.hy (z.P x)
def E (x : z.G.CC) (j k : Fin (M.d + 1)) : z.G.CC := z.G.frm (z.c j) fun i => z.eta x i k
def Level : Prop := ∀ x, z.RepresentsClass₄ x → z.eta x ≠ 0
def Grp (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ U ≤ X.H0 ∧ actionPreservesSubgroup p X.ρ U M.V ∧
    ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ v ∈ M.V, ∀ j, form (z.c j) (M.ab (X.ρ u v)) =
      chi p ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)
end Pt
end
end ProPGrothendieck.D.L0


namespace ProPGrothendieck.D.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspGoodExamplesExist : Prop :=
  isCompatibleRootsOfUnity p (eps p) ∧ (∀ g : ℕ, Nonempty (GaussField₂ p g)) ∧
  True ∧
  ∀ X : Ctx p, True ∧
    (∀ (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
      (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
      (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
      Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) →
      Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T) ∧
    ∀ M : Mod X, 2 ≤ M.R ∧ Nonempty (Pt M) ∧ True ∧
      True ∧
      ∀ z : Pt M, (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₃ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
        ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
          (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
          Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
          Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

open Classical in
def ClassesOfPoint : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β (fun r => M.ab (M.b r)) w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.RepresentsClass₄ x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₃ 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def SectionGivesBlock₃ : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.RepresentsClass₄ x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

end
end ProPGrothendieck.D.L0


namespace ProPGrothendieck.D.L0
export _root_.AbsoluteGrothendieck.L0 (BaseChangeStatement Bare BaseStatement FreeModuleSplittingOnSigma SplittingOnTorsionTranslates Conv Eig EigBasis EmbeddingStatement Eqv EtaBoundByIndex FunAuxiliaryStatement)
export _root_.AbsoluteGrothendieck.L0 (GaussField₂ Hol IsHolomorphicOverRadius EtaEmbeddingNaturality EtaExistsUnique IndependenceStatement IsEig ThetaEigenvalueOnJets KK LeafExists RestrictionToSigmaRingHom Rat)
export _root_.AbsoluteGrothendieck.L0 (Rep TwistedActionsDiscIdentity SecAuxiliaryStatement Spec SplittingProperty Split ThetaConnection Tors ClassesEqOnTorsionTranslates OldEtaComponentsExtensionBound beta polynomialInSecondVariables)
export _root_.AbsoluteGrothendieck.L0 (chi dZ dd eps es expSeries_add₅ expSeries_zero₅ form groupInversionSubst linProd onS onZ)
export _root_.AbsoluteGrothendieck.L0 (shift toV val)
end ProPGrothendieck.D.L0
namespace ProPGrothendieck.D.L0.GF
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (C' C'_alg CC De HoldsOnOpenGaussSubgroup FF FF_eq IsContinuousHomOnOpenSubgroup IsEtaFormOf IsIsometricAutomorphismOver PP dense)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (ext frm gauss hy io io_norm memIffMemRangeEmbedding kum mk norm_p rt zp)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (zp_cont θ κ)
end ProPGrothendieck.D.L0.GF
namespace ProPGrothendieck.D.W71
export _root_.AbsoluteGrothendieck.W71 (Act_Cut ArithmeticFormsExistDense EquivariantMapCommutesTheta EulerEigenvalueOnFunctionJets HiggsComponentsHolomorphic ThetaEigenvaluePureWeightOnSigma restrictionEquivariance_holds denseArithmeticFormsExist_holds leafBaseOverGaussField_holds₂ freeModuleSplittingOnSigma_holds w71_Cont equivariantMapCommutesWithTheta_holds)
export _root_.AbsoluteGrothendieck.W71 (gaussFieldIsometricEmbeddings_holds₂ functionJetsEigenvalue_holds etaBoundByIndex_holds discFunctionProperties_holds₃ higgsComponentsHolomorphic_holds etaExistsUnique_holds₂ etaEmbeddingNaturality_holds functionsDirectSumDecomposition_holds thetaEigenvalueOnJets_holds pureWeightJetsOnSigma_holds leafExists_holds₂ restrictionToSigmaRingHom_holds)
export _root_.AbsoluteGrothendieck.W71 (splittingProperty_holds)
end ProPGrothendieck.D.W71
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasTwo
export _root_.AbsoluteGrothendieck.W71.GaussFieldBase (base_all)
end ProPGrothendieck.D.W71.MarkedGroupLemmasTwo
namespace ProPGrothendieck.D.W71.Ch
export _root_.AbsoluteGrothendieck.W71.Ch (rescaleMapHom semilinearMap_es holomorphicClosureProperties maximalIdealPowSmallOnSigma hasHiggsComponents HS_eqv HS_lin hasHiggsComponents_of_coeff HS_uniq cyclotomicNearOneSubgroup isOpen_cyclotomicNearOneSubgroup beta_PP_eq_sub)
export _root_.AbsoluteGrothendieck.W71.Ch (PP_mul_eq_add thetaOperator_smul₂ classStabilizer₂ map_substAction_eq_inertiaAction_map smul_chi_eq_chi chi_map_mul norm_chi_eq_one chi_map_one finrank_kernel_eq_card_filter_eqv dZ_foxDerivative_eq_th_sub_one dd_series_smul pow_dvd_apply_of_norm_le)
export _root_.AbsoluteGrothendieck.W71.Ch (exponentEqv_refl exponentEqv_symm exponentEqv_trans eigensection_constantCoeff_es eigensection_derivative_es euler_sum_beta_single_mul_hy_eq_zero gaussField_eventually_forall_finset gaussField_eventually_and gaussField_eventually_mono eventually_norm_map_sub_lt form_eq_sum_form_single norm_le_norm_sum_gaussVariable_mul)
export _root_.AbsoluteGrothendieck.W71.Ch (gHom_PP_of_stabiliser higgsComponentsHolomorphic_of_eta hom_comp_fixingAutInclusion eq_of_beta_eq pointMap_io_mem_FF rankOneBaseCp_iota_eq_zc fixingAutInclusion₂ isKummerData_ext baseField_le_of_genOver pointMap_padicInt_linear continuous_and_exists_norm_lower_bound mapSeriesCoeffs)
export _root_.AbsoluteGrothendieck.W71.Ch (fieldExtension_map_es mem_KK_iff_isEig_and_dd_eq_zero norm_map_sub_self_le_of_fixed norm_chi_mul_map_sub_lt adapted_basis_auxiliary_lemma onS_fix onZ_const open_D ov_one_of_mem_De ov_inv_of_ov finrank_eig_eq_finrank_kernel_add_ite exists_rep_toV_eq_act)
export _root_.AbsoluteGrothendieck.W71.Ch (exists_finset_eqv_representatives₂ exists_pos_eqv_of_norm_sub_lt₂ toV_inj eigensectionClass_trans theta_mem_baseField gaussField_theta_ne_zero₂)
end ProPGrothendieck.D.W71.Ch
namespace ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
export _root_.AbsoluteGrothendieck.W71.Ch.holomorphicClosureProperties (add mk neg zero)
end ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
namespace ProPGrothendieck.D.W71.Ch.three_le_prime_of_ctx₅
end ProPGrothendieck.D.W71.Ch.three_le_prime_of_ctx₅
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasFour
export _root_.AbsoluteGrothendieck.W71.Du (moduleFormMatrix dotProduct_formMatrix_mulVec_eq_bf eulerOperator_add₃ derivation_dotProduct eulerOperator_comm_invA eulerOperator_mul₃ derivationAddHom₂ actV_eq_map_mulVec powerSeriesAction_map_zc action_comm_inversion bf_eq_dotProduct_moduleFormMatrix isLocallyConstant_mk_maximalIdeal_pow)
export _root_.AbsoluteGrothendieck.W71.Du (derivation_defect_eq_dotProduct_mulVec koszul_form_equivariant_baseChange inversionRingHom inversionHom_apply_eq_invA inversion_map_zc integralInversionRingHom continuous_integralInversion integralInversion_involutive integralInversion_th horizontal_of_equivariant_form continuous_of_isLocallyConstant_mk_pow split_exact_identities_of_unimodular_ker)
export _root_.AbsoluteGrothendieck.W71.Du (baseChange_surjective_and_ker_eq_line ringHom_map_dotProduct_comp ringHom_comp_mulVec map_relG ringHom_comp_vecMul pres_of_markSys push_alg substAction_comm_integralInversion groupElementUnit mvPowerSeries_map_coefficients_injective)
end ProPGrothendieck.D.W71.MarkedGroupLemmasFour
namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
export _root_.AbsoluteGrothendieck.W71.Ex (exists_independent_homs_zmod isPGroup_multiplicative_zmod₄ rel_eq_one_of_prod_eq_one two_le_rank_of_independent_homs functionalCoords apply_toV_eq_form weight_form_coeff_relation senOperator_matrix_eq chi_eq_rankOneBaseCp_iota apply_eq_linearForm_single linearForm_equivariant_of_integral linearForm_toV_eq_form)
export _root_.AbsoluteGrothendieck.W71.Ex (coeffs_eq_zero_of_sum_forms_eq_zero eq_zero_of_linearForm_eq_zero restrictToOpenSubgroup isFoxDerivationMatrix_restrictToOpenSubgroup restrictToOpenSubgroup_gal restrictToOpenSubgroup_mem restrictToOpenSubgroup_pair linearForm_sum_smul form_mem_weight_one_of_equivariant)
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
namespace ProPGrothendieck.D.W71.Fn
export _root_.AbsoluteGrothendieck.W71.Fn (fn_ind)
end ProPGrothendieck.D.W71.Fn
namespace ProPGrothendieck.D.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL hr hΞ hβ mk)
end ProPGrothendieck.D.W71.Fn.fn_Set
namespace ProPGrothendieck.D.W71.Gf
export _root_.AbsoluteGrothendieck.W71.GaussFieldEmbeddings (isCompatibleRootsOfUnity_eps nonempty_gaussField etaBoundByIndex_of_finite_extensions etaExistsUnique_holds)
end ProPGrothendieck.D.W71.Gf
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasSix
export _root_.AbsoluteGrothendieck.W71.GaussFamilies (exists_dense_arithmetic_forms gh_emb etaEmbeddingNaturality_of_etaExistsUnique)
end ProPGrothendieck.D.W71.MarkedGroupLemmasSix
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasSeven
export _root_.AbsoluteGrothendieck.W71.Js (pure_weight_jets_on_sigma_of_axFixedFields)
end ProPGrothendieck.D.W71.MarkedGroupLemmasSeven
namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
export _root_.AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary solution_io_mem_FF isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer)
export _root_.AbsoluteGrothendieck.W71.Pn (theta_apply_mem_gaussField_FF)
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasEight
export _root_.AbsoluteGrothendieck.W71.Sn (equivariant_map_commutes_with_theta function_jets_eigenvalue_of_pure_weight restrictionToSigmaHom restrictionToSigmaHom_apply thetaEigenvalueOnJets_at_one restrictionToSigmaRingHom_of_jets)
end ProPGrothendieck.D.W71.MarkedGroupLemmasEight
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasEight.MarkedGroupLemmasNine
end ProPGrothendieck.D.W71.MarkedGroupLemmasEight.MarkedGroupLemmasNine
namespace ProPGrothendieck.D.W71.MarkedGroupLemmasTen
export _root_.AbsoluteGrothendieck.W71.Ti (freeModuleSplittingOnSigma_of_leafExists)
end ProPGrothendieck.D.W71.MarkedGroupLemmasTen
namespace ProPGrothendieck.D.W72
export _root_.AbsoluteGrothendieck.W72 (SplittingComparisonReduction DirectSumReduction GenerationReduction EigensectionIsoReduction MultiplicationMatrixReduction TorsionTranslationReduction Bd Cmp_Cut Cong Core_Cut Dir_Cut Gen_Cut)
export _root_.AbsoluteGrothendieck.W72 (IsSublatticeBasisIso Iso_Cut KernelEigensectionsVanishingAtTorsion KernelEigensectionsVanishingAtZero Lin Mult_Cut IsNearModLattice Rank_Cut Sys Tate Tau_Cut ev0)
export _root_.AbsoluteGrothendieck.W72 (splitting_comparison_near_points eigensection_iso_of_directSum)
end ProPGrothendieck.D.W72
namespace ProPGrothendieck.D.W72.Cmp
export _root_.AbsoluteGrothendieck.W72.SplittingComparison (cmp_main)
end ProPGrothendieck.D.W72.Cmp
namespace ProPGrothendieck.D.W72.Core
export _root_.AbsoluteGrothendieck.W72.Core (core_main rank_main)
end ProPGrothendieck.D.W72.Core
namespace ProPGrothendieck.D.W72.Eta
export _root_.AbsoluteGrothendieck.W72.Eta (gaussField_map_mem_subfield et_ev_and et_fix et_form_add et_form_le et_form_sub et_idx gaussField_constant_mem_subfield et_level norm_padicInt_embedding_eq et_θ_mem et_θ_norm)
end ProPGrothendieck.D.W72.Eta
namespace ProPGrothendieck.D.W72.Fox
export _root_.AbsoluteGrothendieck.W72.Fox (theta_intertwining_of_matrix linearMap_pi_eq_sum_single hol_mono_of_range_subset lin_comp_linearMap_eq_sum itw_refl_of_le crossedMap_eq_sum_of_basis onS_iota restriction_pushforward_eq foxMatrix_intertwines_padicComplex isHom_map_pow_eq_nsmul)
end ProPGrothendieck.D.W72.Fox
namespace ProPGrothendieck.D.W72.Iso
export _root_.AbsoluteGrothendieck.W72.Iso (dir_main iso_main)
end ProPGrothendieck.D.W72.Iso
namespace ProPGrothendieck.D.W72.Mult
export _root_.AbsoluteGrothendieck.W72.Mult (gen_main mult_main)
end ProPGrothendieck.D.W72.Mult
namespace ProPGrothendieck.D.W72.Sex.actionClosedPredicate
export _root_.AbsoluteGrothendieck.W72.Sex.actionClosedPredicate (P act add mk neg sub zero)
end ProPGrothendieck.D.W72.Sex.actionClosedPredicate
namespace ProPGrothendieck.D.W72.Step
export _root_.AbsoluteGrothendieck.W72.Step (st_card st_dim map_restriction_eq st_notin st_rank_map st_rk_ge st_rk_le st_sup)
end ProPGrothendieck.D.W72.Step
namespace ProPGrothendieck.D.W72.Tau
export _root_.AbsoluteGrothendieck.W72.TorsionTranslation (tau_main)
end ProPGrothendieck.D.W72.Tau
namespace ProPGrothendieck.D.W72.MarkedGroupLemmasEleven
export _root_.AbsoluteGrothendieck.W72.Th (th_J th_J_eq th_J_phi th_bas th_exp th_form_smul th_onto th_split_congr)
end ProPGrothendieck.D.W72.MarkedGroupLemmasEleven
namespace ProPGrothendieck.D.W72.U
export _root_.AbsoluteGrothendieck.W72.U (lin_comp_ringHom₂ lin_beta_comp_embedding lin_map_neg eigenvalue_count_torsionTranslate exists_gaussField_embedding_of_injection continuous_of_lin eventually_near_iff_eqv latticeCosetSetoid exists_perm_of_fibre_card_eq split_perm_twist_exp)
end ProPGrothendieck.D.W72.U
namespace ProPGrothendieck.D.W72.U.u_main
end ProPGrothendieck.D.W72.U.u_main
namespace ProPGrothendieck.D.ConstantClassPlane
export _root_.AbsoluteGrothendieck.ConstantClassPlane (IteratedPowerSeries ex g1 g2)
end ProPGrothendieck.D.ConstantClassPlane
namespace ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
export _root_.AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice.NormedLatticeData (mk smul)
end ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
namespace ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
export _root_.AbsoluteGrothendieck.ConstantClassPlane.Line.multUltrametricNorm (add mk mul one pos zero)
end ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (A De F K Norm a2 act ga hFun iA io io_norm)
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (mk norm_p r Γ β γ ρ χ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PlaneClassData (D1 KernelZeroConstantTerm T U d jets m mk w0 x δ κ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
namespace ProPGrothendieck.D.TransportRankOne
export _root_.AbsoluteGrothendieck.TransportRankOne (CoefficientwiseDerivation₂ GenericOrGeneratorStatement EigenvalueShiftOperators ConvergesOnOpenPolydisc₂ EigensectionsInKernelDelta HasGrowthOrderLeOne TorsionTranslationRingHom IsPrimePowerTorsionPoint evZ iA latticeMapMatrix₂ res)
export _root_.AbsoluteGrothendieck.TransportRankOne (torsionTranslationRingHom_main)
end ProPGrothendieck.D.TransportRankOne
namespace ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
export _root_.AbsoluteGrothendieck.TransportRankOne.Cof.cf_H (ext ext_iff mk x y z)
end ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
namespace ProPGrothendieck.D.TransportRankOne.Res
export _root_.AbsoluteGrothendieck.TransportRankOne.Res (torsionTranslationRingHom_holds)
end ProPGrothendieck.D.TransportRankOne.Res
namespace ProPGrothendieck.D.TransportRankOne.S0
export _root_.AbsoluteGrothendieck.TransportRankOne.S0 (gaussField_le_of_genOver gaussField_io_mem sz_j sz_theta_mem)
end ProPGrothendieck.D.TransportRankOne.S0
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace (eigensection_SG1)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.holomorphicClosureProperties₂ (C X add es mk mono mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.torsionValueProperties (C X add mk mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
namespace ProPGrothendieck.D.TransportRankOne.Te
export _root_.AbsoluteGrothendieck.TransportRankOne.Te (fixes_subfield_of_fixes_generator)
end ProPGrothendieck.D.TransportRankOne.Te
namespace ProPGrothendieck.D.TransportRankOne.Tra
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (mapRescaleRingHom rescaleMap_es rescaleMap_subst isCj_kappa ab_conj_eq_of_isHom fin_castAdd_zero_eq₂ dZ_add_smul₂ dZ_single_one dZ_sum_smul rank_comparison_final_step galoisData_comp_inertiaConj isLocallyConstant_toZModPow_of_isHom₂)
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (hasSubst_es_sub_one₂ iA_eq_mvPowerSeries_map rankOneBaseCp_iota_eq₂ continuous_padicInt_linearEquiv omv_eq_sum_smul_col onS_pshC onS_th_sub_one psh_eq psh_lc psh_single psh_th rowCombinationLinearMap)
export _root_.AbsoluteGrothendieck.TransportRankOne.Tra (vM_qM_padicInt_cast eq_sum_smul_pi_single inertiaConjEquiv κ_coe isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv)
end ProPGrothendieck.D.TransportRankOne.Tra
namespace ProPGrothendieck.D.PointsSpecialisationsForms
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (CuspClassDecomposition ChowFormExistence IsGenericHyperplaneSection DerivationAgreementNormBound DerivationBoundAlgebraicExt AbelRelationFormalPart IsEulerPrimitiveFamily HolomorphicTorsionValues GenusZeroWeightNorm ImplicitDifferentialTrdegOne GaussFieldCocycleHypotheses IsChowForm)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (LinearProductSpecializes CurveSpecialisationProperties Shape SenTraceEqDetWeight auxiliaryForm chowFormExistence_holds derivationAgreementNormBound_holds implicitDifferentialTrdegOne₂ gaussFieldCocycleHypotheses_holds linearProductSpecializes_holds curveSpecialisationProperties_holds₂ senTraceEqDetWeight₂)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (etaComponentsExtensionBound_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasEighteen
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm (pointLinearForm chowFormExistence_of_specialisation curveSpecialisationProperties_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasEighteen
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasNineteen
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant (senTraceEqDetWeight_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasNineteen
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwenty
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant (derivationUniqueness_holds)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwenty
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyOne
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Dx (eqv_symm_of_linear eqv_trans_of_linear gaussField_ev_forall_fintype gaussField_ev_fixes_of_genOver)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyOne
namespace ProPGrothendieck.D.PointsSpecialisationsForms.InG
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (ax1 d det eta ev ext gr h1c int kerDeriv kex kum)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (ll mk nat pc pu res supp sw wc)
end ProPGrothendieck.D.PointsSpecialisationsForms.InG
namespace ProPGrothendieck.D.PointsSpecialisationsForms.Pl
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Pl (gaussAut_apply_inv_apply implicitDifferentialTrdegOne_holds gaussAut_inv_apply_apply linearProductSpecializes_holds₂)
end ProPGrothendieck.D.PointsSpecialisationsForms.Pl
namespace ProPGrothendieck.D.PointsSpecialisationsForms.X2
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.X2 (x2_L0 norm_derivation_le_simple_extension x2_hom x2_root_ext x2_roots_pow)
end ProPGrothendieck.D.PointsSpecialisationsForms.X2
namespace ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyThree
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.Xr (simpleExtensionDerivationBound map_mem_FF_of_isometric kummerFieldDerivationBound singleFieldEtaBound natDegree_le_card_orbit gaussField_ev_comap relIndex_le_card_of_coset_injective exists_finset_orbit_card_le_relIndex norm_gaussField_theta)
end ProPGrothendieck.D.PointsSpecialisationsForms.MarkedGroupLemmasTwentyThree


section

namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup ProPGrothendieck.D.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModule₃ : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) → Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T, IsMod X V d e R b ab D T
def Rk_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), 2 ≤ M.R
def Dim_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.FormHasWeight₃ 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight₃ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0
def Ad_Cut : Prop := Dim_Cut p → ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₃ 1 c → c ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
      Bare p M.d M.e M.R act c up U M.T ∧ (∀ j a, c j (toV p a) = form (z.c j) a) ∧ z.Grp act.G

theorem ex_of (h1 : CleanPairModule₃ p) (h3 : Rk_Cut p) (h4 : Dim_Cut p)
    (h5 : Ad_Cut p) (he : isCompatibleRootsOfUnity p (eps p))
    (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : CuspGoodExamplesExist p := by
  refine ⟨he, hG, trivial, fun X => ⟨trivial, h1 X, fun M => ⟨h3 X M, ?_, trivial, trivial, h5 h4 X M⟩⟩⟩
  obtain ⟨c, hc1, hc2, -⟩ := h4 X M
  exact ⟨⟨c, hc1, hc2, (hG _).some⟩⟩
end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TwistedCoboundarySolution : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∃ x : z.G.CC, ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))

def EigensectionInKernel₂ : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∀ x : z.G.CC, (∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) → z.RepresentsClass₄ x

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end



section
namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup ProPGrothendieck.D.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cleanPairModule_holds₂ : CleanPairModule₃ p := by
  intro X V d e R b act ab c up hV hb hR hR0 hP hHT
  have hBas : Bas p V V b (Fin.elim0 : Fin 0 → X.F) :=
    ⟨le_rfl, hb, fun k => k.elim0, fun y hy hy' => absurd hy hy'⟩
  obtain ⟨D, U, hF, hG⟩ := X.good V V hV hR R 0 b Fin.elim0 hBas (d + 1 + e) act ab hP hR0 hP.2.1
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨H1, T0, n1, c', hSen⟩ := O.galoisDataGivesSenOperator_powerSeries p hp3 d e act c up hHT R act.G U hG
  exact ⟨D, T0, hV, hb, act, c, up, U, hP, hF, hHT, act.G, H1, n1, c', hG, hSen⟩

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section
namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights ProPGrothendieck.D.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem marked_group_rank_statement : Rk_Cut p := by
  intro X M
  exact X.hyp.2.1 M.V M.R M.b M.ex.1 M.ex.2.1

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {V : Subgroup X.F} {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {ab : X.F → Fin (d + 1 + e) → ℤ_[p]}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem form_functionalCoords_mem_hw (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up) (j : Fin (d + 1)) :
    (fun v : V => form (functionalCoords c j) (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  have hfe : ∀ a, form (functionalCoords c j) a = c j (toV p a) := fun a =>
    (apply_toV_eq_form (c j) (hHT.2.2.1 j) a).symm
  have hab : ∀ i, Continuous fun v : V => ab v i := fun i =>
    (hP.2.2.1 i).1.comp_continuous continuous_subtype_val fun v => v.2
  rw [HomsOfWeight₂, Set.mem_setOf_eq]
  refine ⟨act.G, act.G_open, hP.1, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · simp_rw [hfe]
    exact (hHT.2.2.1 j).comp (continuous_pi fun i => continuous_subtype_val.comp (hab i))
  · simp only [hfe]
    rw [← map_add]
    congr 1
    funext i
    have h := (hP.2.2.1 i).2 u u.2 v v.2
    simp only at h
    simp [toV, h]
  · simp only [hfe]
    have ht : toV p (ab (X.ρ σ (u : X.F))) = act (σ : padicInertiaSubgroup p) (toV p (ab u)) :=
      funext fun i => hP.2.2.2.2 σ hσ u u.2 i
    rw [ht, hHT.2.2.2.2.2.1 _ hσ j, zpow_one]

theorem mem_span_functionalCoords_of_mem_hw (hp2 : p ≠ 2) (hP : Pair p X.ρ V act ab) (hHT : openActionHodgeTateData p d e act c up)
    (c' : Fin (d + 1 + e) → ℂ_[p]) (hc' : (fun v : V => form c' (ab v)) ∈ HomsOfWeight₂ p X.ρ V 1) :
    c' ∈ Submodule.span ℂ_[p] (Set.range (functionalCoords c)) := by
  rw [HomsOfWeight₂, Set.mem_setOf_eq] at hc'
  obtain ⟨H, hHo, hH0, -, hE⟩ := hc'
  let Φ : padicRationalSpace p (d + 1 + e) →+ ℂ_[p] :=
    AddMonoidHom.mk' (fun a => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i)
      (fun a b => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
  have hΦc : Continuous Φ := by
    show Continuous fun a : padicRationalSpace p (d + 1 + e) => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * c' i
    exact continuous_finsetSum _ fun i _ =>
      (AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp (continuous_apply i)).mul continuous_const
  have hΦe : ∀ i, Φ (Pi.single i 1) = c' i := fun i => by simp [Φ, Pi.single_apply]
  have hΦf : ∀ b, Φ (toV p b) = form c' b := fun b => rfl
  set μ := (linearFormMatrixInv c up).mulVec (fun i => Φ (Pi.single i 1)) with hμ
  have hG : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter act.G_open
  have hup : ∀ l, μ (Fin.natAdd (d + 1) l) = 0 := fun l =>
    AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp2 _ 1 _ hG one_ne_zero fun σ hσ => by
      have hσ' := Subgroup.mem_inf.mp hσ
      have hw : ∀ b, Φ (act σ (toV p b)) = cyclotomicCharPow p σ 1 * σ • Φ (toV p b) := by
        intro b
        obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
        have hm : X.ρ ⟨σ, hH0 hσ'.1⟩ v ∈ V := (hP.2.1 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v).2 hv
        have ht : toV p (ab (X.ρ ⟨σ, hH0 hσ'.1⟩ v)) = act σ (toV p (ab v)) :=
          funext fun i => hP.2.2.2.2 ⟨σ, hH0 hσ'.1⟩ hσ'.2 v hv i
        rw [← ht, hΦf, hΦf]
        exact hE ⟨σ, hH0 hσ'.1⟩ hσ'.1 ⟨v, hv⟩ hm
      have h := weight_form_coeff_relation hHT Φ hΦc σ hσ'.2 _ hw (Fin.natAdd (d + 1) l)
      rw [← hμ, cyclotomicEigenvalue, Fin.append_right, mul_one] at h
      exact h.symm
  have hc : c' = ∑ j, μ (Fin.castAdd e j) • functionalCoords c j := by
    funext i
    rw [← hΦe i, ps_expand hHT Φ hΦc, ← hμ, Fin.sum_univ_add]
    simp only [hup, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, appendedLinearForms, Fin.append_left, functionalCoords]
  rw [hc]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction ProPGrothendieck.D.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem weight_one_mem_span_and_form_separates (hD : Dim_Cut p) {X : Ctx p} {M : Mod X} (z : Pt M) :
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight₃ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∀ b : M.B, (∀ j, form (z.c j) b = 0) → b = 0 := by
  obtain ⟨c, _, hc2, hc3, hc4⟩ := hD X M
  have hle : Submodule.span ℂ_[p] (Set.range z.c) ≤ Submodule.span ℂ_[p] (Set.range c) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc3 _ (z.c_wt j))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card z.c_ind, finrank_span_eq_card hc2])
  refine ⟨fun c' hc' => by rw [heq]; exact hc3 c' hc', fun b hb => hc4 b fun k => ?_⟩
  have hk : c k ∈ Submodule.span ℂ_[p] (Set.range z.c) := by
    rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hk
  rw [← hμ, ← linearForm_toV_eq_form, linearForm_sum_smul]
  simp only [linearForm_toV_eq_form, hb, mul_zero, Finset.sum_const_zero]

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup ProPGrothendieck.D.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem marked_group_dimension_statement : Dim_Cut p := by
  intro X M
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hHT := hB.1
  refine ⟨functionalCoords c, fun j => form_functionalCoords_mem_hw hP hHT j, ?_, fun c' hc' => mem_span_functionalCoords_of_mem_hw X.hyp.1.1 hP hHT c' hc', ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hz : ∀ a, ∑ j, g j * c j a + ∑ l, (0 : Fin M.e → ℂ_[p]) l * up l a = 0 := by
      intro a
      have h1 := congrArg (fun w => ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * w i) hg
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum] at h1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      calc ∑ j, g j * c j a
          = ∑ j, ∑ i, algebraMap ℚ_[p] ℂ_[p] (a i) * (g j * functionalCoords c j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hHT.2.2.1 j) a, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [functionalCoords]
            ring
        _ = 0 := by rw [Finset.sum_comm]; exact h1
    have h := (hHT.2.2.2.2.2.2.2 g 0 hz).1
    exact fun j => congrFun h j
  · intro a ha
    have h0 := hHT.2.2.2.2.1 (toV p a) fun j => by
      rw [apply_toV_eq_form (c j) (hHT.2.2.1 j)]
      exact ha j
    funext i
    have h1 := congrFun h0 i
    simp only [toV, Pi.zero_apply] at h1
    rw [Pi.zero_apply]
    exact PadicInt.coe_eq_zero.mp h1

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction ProPGrothendieck.D.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem adjoint_statement_of_sen_commutes₂ (hE : AbsoluteGrothendieck.SenSplittingMarkedGroup.SenCommutesTwistedEquivariantMap p) : Ad_Cut p := by
  intro hD X M z
  obtain ⟨hsp, hinj⟩ := weight_one_mem_span_and_form_separates hD z
  refine ⟨hsp, ?_⟩
  obtain ⟨-, -, act0, c0, up0, U0, hP, hF, hHT, H0, H1, n1, c1, hGal, hSen⟩ := M.ex
  have hw : ∀ j, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V H 1 (fun v : M.V => form (z.c j) (M.ab v)) := fun j => z.c_wt j
  choose Hj hHjo _ hHjE using hw
  set G' : Subgroup (padicInertiaSubgroup p) := act0.G ⊓ ⨅ j, Hj j with hG'
  have hG'o : IsOpen (G' : Set (padicInertiaSubgroup p)) := by
    rw [hG', Subgroup.coe_inf, Subgroup.coe_iInf]
    exact act0.G_open.inter (isOpen_iInter_of_finite hHjo)
  have hG'le : G' ≤ act0.G := inf_le_left
  have hG'j : ∀ σ ∈ G', ∀ j, σ ∈ Hj j := fun σ hσ j => (Subgroup.mem_iInf.mp hσ.2) j
  set act := restrictToOpenSubgroup act0 G' hG'o hG'le with hact
  set c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]) := fun j => ht_C (z.c j) with hc
  have hP' : Pair p X.ρ M.V act M.ab := restrictToOpenSubgroup_pair hP
  have hA : isJointlyContinuousAction p X.H0 X.F X.ρ := X.hyp.1.2.2.2.2.1
  have hHT' : openActionHodgeTateData p M.d M.e act c up0 := by
    refine ⟨fun σ a ha i => ht_int hP' σ a ha i, fun a => ht_cont hP' hA a,
      fun j => ht_C_cont _, hHT.2.2.2.1, fun a ha => eq_zero_of_linearForm_eq_zero z.c hinj a ha,
      fun σ hσ j a => ?_, fun σ hσ l a => ?_, fun lc lu hl => ?_⟩
    · have hσ' : σ ∈ G' := hσ
      rw [restrictToOpenSubgroup_mem hσ']
      refine linearForm_equivariant_of_integral (z.c j) (act0 σ) σ _ (fun b => ?_) a
      obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 b
      have hσ0 : σ ∈ X.H0 := hP.1 (hG'le hσ')
      have hm : X.ρ ⟨σ, hσ0⟩ v ∈ M.V := (hP.2.1 ⟨σ, hσ0⟩ (hG'le hσ') v).2 hv
      have ht : toV p (M.ab (X.ρ ⟨σ, hσ0⟩ v)) = act0 σ (toV p (M.ab v)) :=
        funext fun i => hP.2.2.2.2 ⟨σ, hσ0⟩ (hG'le hσ') v hv i
      rw [← ht, linearForm_toV_eq_form, linearForm_toV_eq_form]
      have h2 := (hHjE j).2 ⟨σ, hσ0⟩ (hG'j σ hσ' j) ⟨v, hv⟩ hm
      rw [zpow_one] at h2
      exact h2
    · have hσ' : σ ∈ G' := hσ
      rw [restrictToOpenSubgroup_mem hσ']
      exact hHT.2.2.2.2.2.2.1 σ (hG'le hσ') l a
    · exact coeffs_eq_zero_of_sum_forms_eq_zero hHT z.c z.c_ind (fun k => hsp _ (form_mem_weight_one_of_equivariant hP (c0 k) (hHT.2.2.1 k)
        fun σ hσ a => hHT.2.2.2.2.2.1 σ hσ k a)) lc lu hl
  have hGal' : galoisOpenActionCocycleData p M.h M.R act (H0 ⊓ G') U0 := restrictToOpenSubgroup_gal hGal
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : p ≠ 2 := X.hyp.1.1
    omega
  obtain ⟨H1', T', n1', c1', hSen'⟩ :=
    O.galoisDataGivesSenOperator_powerSeries p hp3 M.d M.e act c up0 hHT' M.R (H0 ⊓ G') U0 hGal'
  have hT : T' = M.T := senOperator_matrix_eq hE hp3 hHT hHT' G' hG'o
    (fun τ hτ => ⟨hG'le hτ, hτ, restrictToOpenSubgroup_mem hτ⟩) hSen hSen'
  rw [hT] at hSen'
  refine ⟨act, c, up0, U0, hP', isFoxDerivationMatrix_restrictToOpenSubgroup hF, ⟨hHT', H0 ⊓ G', H1', n1', c1', hGal', hSen'⟩,
    fun j a => linearForm_toV_eq_form _ _, hG'o, hG'le.trans hP.1, fun σ hσ u => hP.2.1 σ (hG'le hσ) u,
    fun u hu v hv j => ?_⟩
  have hm : X.ρ u v ∈ M.V := (hP.2.1 u (hG'le hu) v).2 hv
  have h2 := (hHjE j).2 u (hG'j _ hu j) ⟨v, hv⟩ hm
  rw [zpow_one] at h2
  rw [chi_eq_rankOneBaseCp_iota]
  exact h2

end
end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end

section
namespace ProPGrothendieck.D.W71.GoodOverCuspsExamples
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup ProPGrothendieck.D.L0
variable (p : ℕ) [Fact p.Prime]

theorem ex_main (he : isCompatibleRootsOfUnity p (eps p)) (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : CuspGoodExamplesExist p :=
  ex_of p (@cleanPairModule_holds₂ p _) (@marked_group_rank_statement p _) (@marked_group_dimension_statement p _) (@adjoint_statement_of_sen_commutes₂ p _ (senCommutesTwistedEquivariantMap_holds p)) he hG

end ProPGrothendieck.D.W71.GoodOverCuspsExamples
end


section

namespace ProPGrothendieck.D.W71.Ch
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : Mod X}

theorem beta_eq_sum_single₄ (z : Pt M) (a : M.B) : z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1) := by
  simp only [Pt.β, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_eq_sum_form_single, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring

theorem point_beta_mem_baseField₂ (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  z.G.FF.sum_mem fun j _ => z.G.FF.mul_mem (theta_mem_baseField z.G j) (pointMap_io_mem_FF z.G _)

end
end ProPGrothendieck.D.W71.Ch
end

section

namespace ProPGrothendieck.D.W71.Ch
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X}

theorem three_le_prime_of_ctx₅ (X : Ctx p) : 3 ≤ p := by
  have h1 := X.hyp.1.1
  have h2 := (Fact.out : p.Prime).two_le
  omega

theorem chi_mul_apply_beta_ab₃ (z : Pt M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {σ : RingAut z.G.CC} (u : X.H0)
    (hu : (u : padicInertiaSubgroup p) ∈ U) (h : z.G.IsIsometricAutomorphismOver σ (u : padicInertiaSubgroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (u : padicInertiaSubgroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
  simp only [Pt.β, map_sum, map_mul, h.2.1, h.2.2, hU.2.2.2 u hu v hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

open Classical in
theorem finrank_eig_le_finrank_eig_twist₂ (hEx : CuspGoodExamplesExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigma p) (hS : SplittingProperty p)
    (hD : EquivariantMapCommutesTheta p) (hA : Act_Cut p) (z : Pt M) :
    holomorphicClosureProperties z.β ∧ (∀ a, z.β a = 0 → a = 0) ∧
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β (fun r => M.ab (M.b r)) (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β (fun r => M.ab (M.b r)) (w i) = 0) ∧
    (∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab v)) - 1) ∧
    ∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      Module.finrank z.G.CC (Eig z.β z.T y) ≤ Module.finrank z.G.CC (Eig z.β z.T (z.G.io (chi p u) * σ y)) := by
  have hp := three_le_prime_of_ctx₅ X
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hcz]
  have hβ := beta_eq_sum_single₄ z
  have hF' := hF z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨hops, -, -, -, -, -, hL3, -, hth, hon⟩ := hF'
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a ha => by
    have h1 : toV p a = 0 := hB.1.2.2.2.2.1 _ fun j => by
      have h2 := norm_le_norm_sum_gaussVariable_mul z.G (fun j => form (z.c j) a) j
      rw [show ∑ l, z.G.θ l * z.G.io (form (z.c l) a) = 0 from ha, norm_zero] at h2
      rw [hcz]
      exact norm_le_zero_iff.mp h2
    funext i
    exact Subtype.ext (congrFun h1 i)
  obtain ⟨⟨j, hj, -⟩, -, -, hE⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj hE
  obtain ⟨H0, H1, n1, c', hGal, hSen⟩ := hB.2
  obtain ⟨t, u0, hL⟩ := hSen.2.2.2.2.1
  have hE' := (hE act t u0 hB.1 hL).2.2
  let jz : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ z.G.io z.β f := fun f => hj _
  have hdZ := dZ_foxDerivative_eq_th_sub_one M.ex.2.1 hP.2.2.1 hX.1 hX.2.1 hX.2.2.2.1
  have hdd : ∀ m, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (m r)) =
      jz (dZ p (fun r => M.ab (M.b r)) m) := fun m => by
    simp only [dd, dZ, map_sum jz, map_mul jz, map_sub jz, map_one jz]
    simp only [hjz, hth]
  have hv : ∀ v ∈ M.V, dd z.β (fun r => M.ab (M.b r)) (fun r => onZ z.G.io z.β (M.D v r)) =
      es (z.β (M.ab v)) - 1 := fun v hv => by
    rw [hdd, hdZ ⟨v, hv⟩, map_sub, map_one, hjz, hth]
  have hH0 := hD hp M.d M.e M.R act c up U M.T hB act.G (fun r => th p (M.ab (M.b r)) - 1) act.G_open
    (fun σ hσ r => by
      have h1 := hX.2.2.2.2 ⟨σ, hP.1 hσ⟩ hσ (M.b r) (M.b r).2
      have h2 : M.D (M.b r) = Pi.single r 1 := hX.2.1 r
      rw [h2, OpenGroupFoxCalculus.omv_single_eq_column] at h1
      have h3 := hdZ ⟨_, (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ _).mpr (M.b r).2⟩
      have h4 : M.D (X.ρ ⟨σ, hP.1 hσ⟩ (M.b r)) = fun i => U σ i r := h1
      rw [h4, OpenGroupFoxCalculus.binomialMonomial_action_eq_openActionSubst hP ⟨σ, hP.1 hσ⟩ hσ (M.b r).2] at h3
      refine h3.trans ?_
      rw [eq_sub_of_add_eq (OpenGroupFoxCalculus.openActionSubst_add act σ (th p (M.ab (M.b r)) - 1) 1).symm, sub_add_cancel,
        OpenGroupFoxCalculus.openActionSubst_map_one]) t u0 hL
  have hH : ∀ v, dd z.β (fun r => M.ab (M.b r)) (ThetaConnection z.T v) =
      PowerSeries.X * derivative (R := z.G.CC) (dd z.β (fun r => M.ab (M.b r)) v) := fun v => by
    have h1 : ∀ r, PowerSeries.X * derivative (R := z.G.CC) (es (z.β (M.ab (M.b r))) - 1) =
        ∑ l, z.T l r * (es (z.β (M.ab (M.b l))) - 1) := fun r => by
      have h2 := congrArg j (hH0 r)
      have h3 : ∀ l, j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (M.ab (M.b l)) - 1)) = es (z.β (M.ab (M.b l))) - 1 :=
        fun l => by rw [← hth, ← hjz, ← map_one jz, ← map_sub]; rfl
      rw [hj, hE', ← hj, h3, map_sum] at h2
      simp only [map_mul, h3] at h2
      simp only [hj] at h2
      exact h2
    simp only [dd, ThetaConnection, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add, add_mul,
      Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (add_comm _ _).trans ?_
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_left_comm, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  have hδ : ∃ r, z.β (M.ab (M.b r)) ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨v, hv1, hv2⟩ := hP.2.2.2.1 (fun _ => 1)
    have h1 := hv v hv1
    simp only [dd, hn, expSeries_zero₅, sub_self, mul_zero, Finset.sum_const_zero] at h1
    have h2 := eigensection_derivative_es (z.β (M.ab v))
    rw [sub_eq_zero.mp h1.symm] at h2
    have h3 := congrFun (hi (M.ab v) (by simpa using h2.symm)) ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
    rw [hv2] at h3
    exact one_ne_zero h3
  obtain ⟨x, w, hE0⟩ := h0 hp M.d M.e M.R act c up U M.T hB (M.d + 1) z.G (Function.Embedding.refl _)
  have hE1 : EigBasis p z.β z.T x w := by
    have e : beta p z.G.io (fun j => z.G.θ (Function.Embedding.refl _ j)) c = z.β := eβ
    rwa [e] at hE0
  obtain ⟨x', w', i0, hs, e0, e1, e2⟩ := adapted_basis_auxiliary_lemma hc hL3 hH hδ hE1.1
  have hle : H1 ≤ act.G := hSen.2.1.trans hGal.1.2
  refine ⟨hc, hi, ⟨x', w', i0, hS z.G.CC z.G.io M.h M.R _ _ _ _ z.G.io_norm hβ hs, e0, e1, e2⟩, hv, H1,
    ⟨hSen.1, hle.trans hG.2.1, fun σ hσ => hG.2.2.1 σ (hle hσ), fun σ hσ => hG.2.2.2 σ (hle hσ)⟩,
    fun σ u hu hσ y => ?_⟩
  have := (hE1.2.2.2.2 y).2.2.1
  have := (hE1.2.2.2.2 (z.G.io (chi p u) * σ y)).2.2.1
  refine eigensectionClass_trans σ hσ.1 (by rw [z.G.io_norm, norm_chi_eq_one]) (fun a => ?_) hc (U := jz.mapMatrix (U u))
    (V := jz.mapMatrix ((U u⁻¹).map (openActionSubst p act u))) ?_ (fun i k => ?_) ?_ y
  · obtain ⟨v, hv1, rfl⟩ := hP.2.2.2.1 a
    exact ⟨_, chi_mul_apply_beta_ab₃ z hG ⟨u, hP.1 (hle hu)⟩ (hle hu) hσ hv1⟩
  · rw [← map_mul, ← hGal.2.2.1 u (hSen.2.1 hu) u⁻¹ (H0.inv_mem (hSen.2.1 hu)), mul_inv_cancel, hGal.2.1, map_one]
  · show Hol z.β (jz (U u i k))
    rw [hjz]
    refine (hon (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (U u i k)) fun r hr => ?_).1
    rw [← rankOneBaseCp_iota_eq_zc]
    exact AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.map_padicInt_mem_tateAlgebra (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr).1 hr.2.1 _
  · have h1 := congrArg j.mapMatrix ((hSen.2.2.2.2.2 t u0 hL).1 u hu)
    have hA' := hA M.d M.e act c up hB.1 z.G.CC z.G.io z.G.θ σ u (hle hu) hσ.2.1 hσ.2.2
    rw [eβ] at hA'
    rw [map_mul, map_add, map_mul] at h1
    have e1 : j.mapMatrix (cocycleOverPadicComplex p U u) = jz.mapMatrix (U u) := by
      rw [cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc]
      rfl
    have e2 : j.mapMatrix M.T = z.T := Matrix.ext fun i k => hj _
    have e3 : j.mapMatrix (M.T.map (semilinearSeriesAction₂ p act u)) = z.T.map (rescaleMapHom σ (z.G.io (chi p u))) :=
      Matrix.ext fun i k => (hj _).trans (hA' _).symm
    have e4 : j.mapMatrix ((cocycleOverPadicComplex p U u).map (senDerivation₂ p M.d M.e c t)) =
        (jz.mapMatrix (U u)).map fun f => PowerSeries.X * derivative (R := z.G.CC) f := by
      rw [← e1]
      exact Matrix.ext fun i k => (hj _).trans ((hE' _).trans (by rw [← hj]; rfl))
    rwa [e1, e2, e3, e4] at h1

end
end ProPGrothendieck.D.W71.Ch
end

section

namespace ProPGrothendieck.D.W71.Ch
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : Mod X}

theorem exists_arith_torsor_cocycle₂ (hEx : CuspGoodExamplesExist p) (hAr : ArithmeticFormsExistDense p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) (z : Pt M)
    (hc : holomorphicClosureProperties z.β) (hi : ∀ a, z.β a = 0 → a = 0) {c0 : ℝ} (c00 : 0 < c0) (hl : ∀ a, c0 * ‖a‖ ≤ ‖z.β a‖)
    (y : z.G.CC) (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) {ε : ℝ} (ε0 : 0 < ε)
    (hy : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U0 → z.G.IsIsometricAutomorphismOver σ u → ‖z.G.io (chi p u) * σ y - y‖ < ε →
      Eqv z.β y (z.G.io (chi p u) * σ y)) :
    ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
      (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL)) (res : isometricAutFixing A.H →* A.U) (ρ : GaussFieldAbelConverse.Rep A.U M.h) (P : isometricAutFixing A.H → M.B),
      A.io = z.G.io ∧ A.U ≤ U0 ∧ A.U ≤ X.H0 ∧ GaussFieldAbelConverse.IsRes A res ∧ (∀ a, Continuous fun u : A.U => ρ u a) ∧ GaussFieldAbelConverse.Clean ρ ∧
      GaussFieldAbelConverse.Coc A res ρ P ∧ (∀ τ : isometricAutFixing L, P (GaussFieldAbelConverse.inc A τ) = z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)) ∧
      (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) ∧
      ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V, X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := by
  obtain ⟨-, act, c, up, U, hP, -, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨L, x0, F, hL, A, hio, hU, hn⟩ := hAr _ z.G (U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity))
    ((hU0.inter act.G_open).inter (isOpen_cyclotomicNearOneSubgroup _ _)) {y} ε ε0
  obtain ⟨ya, hya, hyd⟩ := hn y (Finset.mem_singleton_self y)
  obtain ⟨⟨res, hres⟩, -, -, hden, hrs⟩ := hR p z.G.CC (z.G.ext hL) A
  obtain ⟨-, hker, -, -, hcont, -⟩ := hrs res hres
  have hm : ∀ u : A.U, (u : padicInertiaSubgroup p) ∈ U0 ⊓ act.G ⊓ cyclotomicNearOneSubgroup (ε / (‖y‖ + 1)) (by positivity) := fun u => hU ▸ u.2
  obtain ⟨ρ, hρ⟩ := exists_rep_toV_eq_act act hB.1.1 A.U fun u hu => (hm ⟨u, hu⟩).1.2
  have hov : ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := fun σ =>
    ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
  have hab : ∀ (u : A.U) (u' : X.H0), (u' : padicInertiaSubgroup p) = u → ∀ v ∈ M.V,
      X.ρ u' v ∈ M.V ∧ ρ u (M.ab v) = M.ab (X.ρ u' v) := fun u u' e v hv =>
    ⟨(hP.2.1 u' (e ▸ (hm u).1.2) v).mpr hv, toV_inj (by
      rw [hρ, ← e]
      exact funext fun i => (hP.2.2.2.2 u' (e ▸ (hm u).1.2) v hv i).symm)⟩
  have hβ : ∀ (σ : isometricAutFixing A.H) a, z.β (ρ (res σ) a) = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 (z.β a) := by
    intro σ a
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    rw [(hab (res σ) ⟨_, hP.1 (hm _).1.2⟩ rfl v hv).2]
    exact (chi_mul_apply_beta_ab₃ z hG ⟨_, hP.1 (hm _).1.2⟩ (hm _).1.2 (hov σ) hv).symm
  have hE : ∀ σ : isometricAutFixing A.H, ∃ a, z.β a = z.G.io (chi p (res σ : padicInertiaSubgroup p)) * σ.1 y - y := fun σ => by
    obtain ⟨a, ha⟩ := hy σ.1 _ (hm _).1.1 (hov σ) (norm_chi_mul_map_sub_lt σ.2.1 (σ.2.2 ya hya) ε0 hyd (hm _).2)
    exact ⟨a, by rw [ha]; ring⟩
  choose P hPP using hE
  have hcoc : ∀ σ τ : isometricAutFixing A.H, P (σ * τ) = P σ + ρ (res σ) (P τ) := fun σ τ => eq_of_beta_eq hc hi (by
    rw [hc.add, hβ, hPP, hPP, hPP, map_mul res, map_sub, map_mul σ.1, (hov σ).2.1, smul_chi_eq_chi]
    simp only [Subgroup.coe_mul, chi_map_mul, map_mul]
    change _ * σ.1 (τ.1 y) - y = _
    ring)
  have hinc : ∀ τ : isometricAutFixing L, z.β (P (GaussFieldAbelConverse.inc A τ)) = τ.1 y - y := fun τ => by
    rw [hPP, (hker (GaussFieldAbelConverse.inc A τ)).mpr τ.2.2]
    simp only [OneMemClass.coe_one, chi_map_one, map_one, one_mul]
    rfl
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => ⟨_, by rw [hinc τ]; ring⟩
  refine ⟨L, x0, F, hL, A, res, ρ, P, hio, fun u hu => (hm ⟨u, hu⟩).1.1, fun u hu => hP.1 (hm ⟨u, hu⟩).1.2, hres,
    fun a => ?_, fun V hV a ha => ?_, ⟨hcoc, fun i k => ?_⟩,
    fun τ => eq_of_beta_eq hc hi ((hinc τ).trans (beta_PP_eq_sub (σ := fixingAutInclusion₂ (baseField_le_of_genOver hL) τ) (hEq τ)).symm), hEq, hab⟩
  · refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    have h1 := (continuous_apply i).comp ((hB.1.2.1 (toV p a)).comp (continuous_subtype_val (p := (· ∈ A.U))))
    exact h1.congr fun u => (congrFun (hρ u a) i).symm
  · refine hi a (((hX1 p z.G.CC (z.G.ext hL) A res (three_le_prime_of_ctx₅ X) hres).2.2 V hV).1 1 _ one_ne_zero fun σ hσ => ?_)
    have h1 := hβ σ a
    rw [ha _ hσ] at h1
    rw [zpow_one]
    exact h1.symm
  · have p0 : (0 : ℝ) < c0 * (p : ℝ) ^ (-(k : ℤ)) :=
      mul_pos c00 (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp (hden ▸ Set.mem_univ y) _ p0
    obtain ⟨T, hT, e⟩ := hcont _ (isOpen_cyclotomicNearOneSubgroup (c0 * (p : ℝ) ^ (-(k : ℤ)) / (‖y‖ + 1)) (by positivity))
    classical
    refine ⟨insert a T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ ha) (hT s), fun σ τ hστ => ?_⟩
    have h0 : ∀ s ∈ insert a T, (σ⁻¹ * τ).1 s = s := fun s hs => by
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs, RingEquiv.symm_apply_apply]
    have h1 := norm_chi_mul_map_sub_lt (σ⁻¹ * τ).2.1 (h0 a (Finset.mem_insert_self _ _)) p0 (by rwa [← dist_eq_norm])
      (e _ fun s hs => h0 s (Finset.mem_insert_of_mem hs))
    rw [← hPP] at h1
    have h2 := pow_dvd_apply_of_norm_le (le_of_mul_le_mul_left ((hl _).trans h1.le) c00)
    choose t ht using h2
    have h3 := hcoc σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, show P (σ⁻¹ * τ) = (p : ℤ_[p]) ^ k • t from funext ht, map_smul] at h3
    have h5 : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton_self _
    simp only [h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, h5, zero_mul, add_zero]

end
end ProPGrothendieck.D.W71.Ch
end


section

namespace ProPGrothendieck.D.W71.Ch
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem classesOfPoint_of_descent₃ (hEx : CuspGoodExamplesExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigma p) (hS : SplittingProperty p)
    (hD : EquivariantMapCommutesTheta p) (hA : Act_Cut p) (hAr : ArithmeticFormsExistDense p) (hH : EtaExistsUnique p) (hFl : EtaBoundByIndex p) (hR : GaussFieldAbelConverse.RestrictionStatement)
    (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) (hEt : GaussFieldAbelConverse.EtaFormProperties) (hDe : GaussFieldAbelConverse.DescentTheorem) (hK : GaussFieldAbelConverse.EigenvectorSumsEqKernel) : ClassesOfPoint p := by
  intro X M z
  classical
  obtain ⟨hc, hi, ⟨x, w, i0, hE, e0, e1, e2⟩, hv, U, hU, hle⟩ := finrank_eig_le_finrank_eig_twist₂ hEx hF hO h0 hS hD hA z
  obtain ⟨hcont, c0, c00, hl⟩ := continuous_and_exists_norm_lower_bound z.G.io_norm (beta_eq_sum_single₄ z) hi
  have hrk : ∀ y, Module.finrank z.G.CC (Eig z.β z.T y) = z.m y + if Eqv z.β 0 y then 1 else 0 :=
    finrank_eig_eq_finrank_kernel_add_ite hc hE e0 e1 e2
  have hct : ∀ y, z.m y = ((Finset.univ.erase i0).filter fun i => Eqv z.β (x i) y).card := finrank_kernel_eq_card_filter_eqv hc hE e0 e1 e2
  have hcl : ∀ y, z.RepresentsClass₄ y ↔ ∃ i ∈ Finset.univ.erase i0, Eqv z.β (x i) y := fun y => by
    rw [Pt.RepresentsClass₄, hct, Finset.card_pos, Finset.filter_nonempty_iff]
  have hmE : ∀ y y', Eqv z.β y y' → z.m y' = z.m y := fun y y' e => by
    rw [hct, hct]
    exact congrArg _ (Finset.filter_congr fun i _ =>
      ⟨fun h1 => exponentEqv_trans hc h1 (exponentEqv_symm hc e), fun h1 => exponentEqv_trans hc h1 e⟩)
  obtain ⟨-, act, -, -, -, hP, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have hz : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y, Eqv z.β 0 y →
      Eqv z.β 0 (z.G.io (chi p u) * σ y) := by
    rintro σ u hu hσ y ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    exact ⟨M.ab (X.ρ ⟨u, hU.2.1 hu⟩ v), by
      rw [zero_add, zero_add]; exact chi_mul_apply_beta_ab₃ z hU ⟨u, hU.2.1 hu⟩ hu hσ hv⟩
  have hm : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      z.m (z.G.io (chi p u) * σ y) = z.m y := fun σ u hu hσ y => by
    have hb : z.G.io (chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ⁻¹ (z.G.io (chi p u) * σ y) = y := by
      rw [map_mul, (ov_inv_of_ov hσ).2.1, smul_chi_eq_chi, ← mul_assoc, ← map_mul, ← chi_map_mul, Subgroup.coe_inv,
        inv_mul_cancel, chi_map_one, map_one, one_mul]
      exact σ.symm_apply_apply y
    have h1 := hle σ u hu hσ y
    have h2 := hle σ⁻¹ u⁻¹ (U.inv_mem hu) (ov_inv_of_ov hσ) (z.G.io (chi p u) * σ y)
    have h3 := hz σ⁻¹ u⁻¹ (U.inv_mem hu) (ov_inv_of_ov hσ) (z.G.io (chi p u) * σ y)
    rw [hb] at h2 h3
    have h4 := le_antisymm h1 h2
    rw [hrk, hrk, propext ⟨h3, hz σ u hu hσ y⟩] at h4
    exact (Nat.add_right_cancel h4).symm
  have hδ : ∀ (δ : z.G.De) y, z.m (δ.1 y) = z.m y := fun δ y => by
    simpa [chi_map_one] using hm δ.1 1 U.one_mem (ov_one_of_mem_De z.G δ) y
  obtain ⟨ε, ε0, hε⟩ := exists_pos_eqv_of_norm_sub_lt₂ hcont x
  have hnear : ∀ y y', z.RepresentsClass₄ y → z.RepresentsClass₄ y' → ‖y' - y‖ < ε → Eqv z.β y y' := fun y y' h1 h2 h3 => by
    obtain ⟨i, -, a, rfl⟩ := (hcl y).mp h1
    obtain ⟨j, -, b, rfl⟩ := (hcl y').mp h2
    have h4 := hε i j (a + -b) (by rw [hc.add, hc.neg]; convert h3 using 2; ring)
    exact exponentEqv_trans hc (exponentEqv_symm hc ⟨a, rfl⟩) (exponentEqv_trans hc h4 ⟨b, rfl⟩)
  refine ⟨⟨x, w, i0, hE, e0, e1, e2⟩, ⟨c0, c00, hl⟩, beta_eq_sum_single₄ z, ?_, fun XX hXX => ?_, hv, fun y => ⟨?_,
    mem_KK_iff_isEig_and_dd_eq_zero hc _ _ y, hrk y, fun y' e => ⟨hmE y y' e, ?_⟩, fun δ => hδ δ y⟩, ⟨U, hU, hm⟩, fun y hy => ?_⟩
  · obtain ⟨XX, h1, h2, h3⟩ := exists_finset_eqv_representatives₂ hc x (Finset.univ.erase i0)
    refine ⟨XX, fun y hy => (hcl y).mpr (h1 y hy), h2, fun y hy => ?_⟩
    obtain ⟨i, hi, e⟩ := (hcl y).mp hy
    obtain ⟨y0, h4, h5⟩ := h3 i hi
    exact ⟨y0, h4, exponentEqv_trans hc h5 e⟩
  · simp only [hct, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 1) fun i hi => ?_]
    · have := Fin.pos i0
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    · obtain ⟨y0, h1, h2⟩ := hXX.2.2 (x i) ((hcl _).mpr ⟨i, hi, exponentEqv_refl hc _⟩)
      rw [Finset.sum_eq_single_of_mem y0 h1 fun y hy hne =>
        if_neg fun h3 => hne (hXX.2.1 y0 h1 y hy (exponentEqv_trans hc h2 h3)).symm, if_pos (exponentEqv_symm hc h2)]
  · have := (hE.2.2.2.2 y).2.2.1
    exact Submodule.finiteDimensional_of_le (S₂ := Eig z.β z.T y) (Submodule.span_mono fun _ hv => hv.1)
  · obtain ⟨a, rfl⟩ := e
    refine congrArg z.G.hy (funext fun σ => congrArg Classical.epsilon (funext fun b => ?_))
    rw [map_add, σ.2.2 _ (point_beta_mem_baseField₂ z a), add_sub_add_right_eq_sub]
  have hW : z.G.HoldsOnOpenGaussSubgroup (· ∈ classStabilizer₂ hc (point_beta_mem_baseField₂ z) y) := gaussField_eventually_mono (eventually_norm_map_sub_lt y ε0) fun σ hσ =>
    hnear y _ hy (by rw [Pt.RepresentsClass₄, hδ]; exact hy) hσ
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P y) := gHom_PP_of_stabiliser hc (point_beta_mem_baseField₂ z) hi c00 hl hW
  have har := fun (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) => exists_arith_torsor_cocycle₂ hEx hAr hR hX1 z hc hi c00 hl y (U ⊓ U0)
    (hU.1.inter hU0) ε0 fun σ u hu hσ h1 => hnear y _ hy (by rw [Pt.RepresentsClass₄, hm σ u hu.1 hσ]; exact hy) h1
  have hbr : ∀ {L x0 F} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F), (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) →
      (∀ i, GaussFieldAbelConverse.Hom L fun σ => z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) i) ∧ ∃ D, isLogDerivations (z.G.ext hL) D ∧ ∀ i k,
        z.eta y i k * z.G.θ k = GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D
          (fun σ => z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) i) k := fun hL h1 => by
    have h2 := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG fun σ τ => PP_mul_eq_add hc (point_beta_mem_baseField₂ z) hi (h1 σ) (h1 τ)
    obtain ⟨⟨D, hD⟩, h3⟩ := (hH _ M.h z.G).2.2 _ _ _ hL
    exact ⟨h2, D, hD, (h3 _ _ (fun _ => rfl) h2).2 D hD⟩
  refine ⟨hG, fun k => ?_, fun c hc0 k => ?_, fun h1 σ hσ => ?_, ?_⟩
  · rw [← euler_sum_beta_single_mul_hy_eq_zero hH (beta_eq_sum_single₄ z) (point_beta_mem_baseField₂ z) hW hG k]
    simp only [Pt.E, GF.frm, Pt.β, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [form, Pi.single_apply, apply_ite, mul_assoc, Pt.eta, Pt.P]
  · obtain ⟨H, h1, -, -, h2⟩ := hc0
    obtain ⟨L, x0, F, hL, A, res, ρ, P, hio, hAU, hA0, hres, -, -, hco, hPP, hEq, hab⟩ := har H h1
    obtain ⟨-, D, hD, h3⟩ := hbr hL hEq
    have h4 := (hDe p z.G.CC (z.G.ext hL) A res _ D M.h ρ P (three_le_prime_of_ctx₅ X) hres (isKummerData_ext hEx.1 hL).1 hD hco).2.2.2
      0 c zero_ne_one (fun u a => by
        obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
        obtain ⟨h5, h6⟩ := hab u ⟨u, hA0 u.2⟩ rfl v hv
        have h7 := h2 ⟨u, hA0 u.2⟩ (hAU u.2).2 ⟨v, hv⟩ h5
        rw [h6, ← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
        exact h7) k
    refine (mul_eq_zero.mp ?_).resolve_right (gaussField_theta_ne_zero₂ (G := z.G) k)
    refine Eq.trans ?_ h4
    unfold GaussFieldAbelConverse.weightedEtaCoeff
    rw [GF.frm, Finset.sum_mul, hio]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, h3]
    congr 2
    exact funext fun τ => (congrFun (hPP τ) i).symm
  · obtain ⟨L, x0, F, hL, A, res, ρ, P, -, -, -, hres, hρ, hcn, hco, hPP, hEq, -⟩ := har ⊤ isOpen_univ
    obtain ⟨-, D, hD, h3⟩ := hbr hL hEq
    have h4 := (hK p z.G.CC (z.G.ext hL) A res _ D M.h ρ P (three_le_prime_of_ctx₅ X) hres (isKummerData_ext hEx.1 hL).1 hD hρ hcn hco).1
      fun i k => by
        have h5 := h3 i k
        have h6 : z.eta y i k = 0 := congrFun (congrFun h1 i) k
        refine Eq.trans ?_ (h5.symm.trans (by rw [h6, zero_mul]))
        congr 1
        exact funext fun τ => congrFun (hPP τ) i
    let W' : Subgroup z.G.De := (MulAction.stabilizer (RingAut z.G.CC) x0).comap (isometricAutFixing z.G.FF).subtype
    have h5 := (hFl.1 _ z.G W' ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸
      ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun τ hτ => hτ x0 (Finset.mem_singleton_self _)⟩).1
    obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h5 σ
    have h6 : ∀ a ∈ L, (σ ^ n).1 a = a := fun a ha => by
      rw [hL.2.2.2.2] at ha
      exact RingHom.eqOn_field_closure (f := ((σ ^ n).1 : z.G.CC →+* z.G.CC)) (g := RingHom.id _)
        (fun b hb => hb.elim ((σ ^ n).2.2 b) fun e => e ▸ hn) ha
    have h7 : z.P y (σ ^ n) = 0 := (hPP ⟨(σ ^ n).1, (σ ^ n).2.1, h6⟩).symm.trans (h4 _)
    have h8 : ∀ m : ℕ, z.P y (σ ^ m) = m • z.P y σ := fun m => by
      induction m with
      | zero => exact eq_of_beta_eq hc hi (by
          rw [zero_smul, hc.zero, pow_zero, Pt.P, beta_PP_eq_sub (classStabilizer₂ hc (point_beta_mem_baseField₂ z) y).one_mem]
          exact sub_self y)
      | succ m ih =>
        rw [pow_succ, succ_nsmul, ← ih]
        exact PP_mul_eq_add hc (point_beta_mem_baseField₂ z) hi ((classStabilizer₂ hc (point_beta_mem_baseField₂ z) y).pow_mem hσ m) hσ
    have h9 := beta_PP_eq_sub hσ
    rw [show z.G.PP z.β y σ = 0 from (smul_eq_zero.mp ((h8 n).symm.trans h7)).resolve_left n0.ne', hc.zero] at h9
    exact sub_eq_zero.mp h9.symm
  · obtain ⟨-, L, x0, F, hL, hdeg, hfix⟩ := hFl.1 _ z.G _ hW
    have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => (hfix (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)).mp τ.2.2
    obtain ⟨h2, D, hD, h3⟩ := hbr hL hEq
    refine ⟨L, x0, F, hL, ?_, hfix, fun i k => ?_⟩
    · choose f hf1 hf2 using fun σ : z.G.De => (hcl (σ.1 y)).mp (by rw [Pt.RepresentsClass₄, hδ]; exact hy)
      have h4 : Function.Injective fun q : z.G.De ⧸ classStabilizer₂ hc (point_beta_mem_baseField₂ z) y =>
          (⟨f q.out, hf1 _⟩ : ↥(Finset.univ.erase i0)) := fun q q' e => by
        have h5 : f q.out = f q'.out := congrArg Subtype.val e
        obtain ⟨a, ha⟩ := exponentEqv_trans hc (exponentEqv_symm hc (hf2 q.out)) (h5 ▸ hf2 q'.out)
        rw [← q.out_eq, ← q'.out_eq]
        refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨a, q.out.1.injective ?_⟩)
        change q.out.1 (q.out.1.symm (q'.out.1 y)) = _
        rw [RingEquiv.apply_symm_apply, ha, map_add, q.out.2.2 _ (point_beta_mem_baseField₂ z a)]
      have h6 := Nat.card_le_card_of_injective _ h4
      have := Fin.pos i0
      rw [Nat.card_eq_fintype_card (α := ↥(Finset.univ.erase i0)), Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin] at h6
      rw [hdeg, Subgroup.index]
      omega
    · have h4 := ((hEt p z.G.CC (z.G.ext hL) _ _ _ D (isKummerData_ext hEx.1 hL) hD).1 _ (h2 i)).2.2.1 k
      have h4' : z.eta y i k * z.G.θ k ∈ L := (h3 i k).symm ▸ h4
      have h5 := L.div_mem h4' (baseField_le_of_genOver hL (theta_mem_baseField z.G k))
      rwa [mul_div_cancel_right₀ _ (gaussField_theta_ne_zero₂ k)] at h5

end
end ProPGrothendieck.D.W71.Ch
end


section

namespace ProPGrothendieck.D.W71.Ch
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eigensectionInKernel_of_higgs (hEx : CuspGoodExamplesExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (hC : ClassesOfPoint p) (hA : Act_Cut p)
    (hH : EtaExistsUnique p) (hR : GaussFieldAbelConverse.RestrictionStatement) (hHH : HiggsComponentsHolomorphic p) (hJ : ThetaEigenvaluePureWeightOnSigma p) (hK : maximalIdealPowSmallOnSigma p) :
    GoodOverCuspsPoints.EigensectionInKernel₂ p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hco hfac hne _ x hx
  classical
  obtain ⟨-, act, c, up, U, hP, hX, hB, hcz, hG⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  obtain ⟨-, ⟨c0, c00, hl⟩, hβ, -, -, hdd, hK1, -⟩ := hC X M z
  have eβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hcz]
  obtain ⟨hops, -, -, -, -, -, -, -, hth, -⟩ := hF z.G.CC z.G.io M.h z.β z.G.io_norm hβ
  obtain ⟨l0, l1, l2, l3⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties z.β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hi : ∀ a, z.β a = 0 → a = 0 := fun a ha => norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right (by simpa [ha] using hl a) c00)
  obtain ⟨⟨j, hj, -⟩, -⟩ := hO M.d M.e c up z.G.CC z.G.io z.G.θ
  rw [eβ] at hj
  let jz : padicIntMvPowerSeries p M.h →+* PowerSeries z.G.CC := j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))
  have hjz : ∀ f, jz f = onZ z.G.io z.β f := fun f => hj _
  have hfix : ∀ (δ : z.G.De) f, mapSeriesCoeffs δ (jz f) = jz f := fun δ f => by
    rw [hjz]
    exact onS_fix (point_beta_mem_baseField₂ z) δ _
  obtain ⟨-, hker, -⟩ := (hR p z.G.CC (z.G.ext hL) A).2.2.2.2 res hres
  let i : (δ : z.G.De) → δ.1 x0 = x0 → isometricAutFixing A.H := fun δ h0 =>
    ⟨δ.1, δ.2.1, fun a ha => GoodOverCuspsPoints.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0 a (A.H_le ha)⟩
  have i1 : ∀ δ h0, res (i δ h0) = 1 := fun δ h0 => (hker _).mpr (GoodOverCuspsPoints.ringAut_fixes_of_genOver hL δ.1 δ.2.2 h0)
  have hT0 : finsetAlgebraicOver z.G.FF {x0} := fun s hs => Finset.mem_singleton.mp hs ▸ GoodOverCuspsPoints.isAlgebraicOverSubfield_generator_of_genOver hL
  have cc1 : cc 1 = 1 := by
    have h0 := hco 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h0
    exact mul_eq_left.mp h0.symm
  have D1 : M.D 1 = 0 := by
    have h0 := hX.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at h0
    exact add_eq_left.mp h0.symm
  let b : RingAut z.G.CC → Fin M.R → PowerSeries z.G.CC := fun σ r => jz (M.D (cc σ) r)
  have hx1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0), δ.1 x - x = -z.β (M.ab (cc δ.1)) := fun δ h0 => by
    simpa [i1, chi_map_one] using hx (i δ h0)
  have hb1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r,
      b (δ.1 * τ.1) r = b δ.1 r + es (z.β (M.ab (cc δ.1))) * mapSeriesCoeffs δ (b τ.1 r) := fun δ h0 τ r => by
    have h1 : cc (δ.1 * τ.1) = cc δ.1 * cc τ.1 := by
      simpa using hco (i δ h0) τ 1 (by rw [i1 δ h0]; rfl)
    simp only [b, h1, hfix]
    rw [hX.1 _ (hV (i δ h0)) _ (hV τ), Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hjz (th p _), hth]
  choose w hw1 hw2 using fun r => hHH _ M.h z.G z.β x (fun δ => M.ab (cc δ.1)) (fun δ => b δ.1 r) {x0} hβ
    (point_beta_mem_baseField₂ z) hT0 (fun δ h0 => hx1 δ (h0 x0 (Finset.mem_singleton_self _)))
    (fun δ τ h0 h1 => hb1 δ (h0 x0 (Finset.mem_singleton_self _)) (i τ (h1 x0 (Finset.mem_singleton_self _))) r)
    fun ρ Ξ ρ0 ρt ρω hΞ ε ε0 => by
      obtain ⟨k, hk⟩ := hK z.G.CC z.G.io M.h z.β z.G.io_norm hβ ρ Ξ ρ0 ρt ρω hΞ ε ε0
      obtain ⟨W, W1, W2⟩ := open_D M.ex.1 hX.1 D1 k (hX.2.2.2.1 k)
      obtain ⟨T, hT, e⟩ := hfac W W1
      refine ⟨insert x0 T, fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ GoodOverCuspsPoints.isAlgebraicOverSubfield_generator_of_genOver hL) fun hs => ?_,
        fun δ hδ => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := hT s hs
        exact GoodOverCuspsPoints.isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, q0, fun n => A.H_le (q1 n), q2⟩
      · have h1 := QuotientGroup.eq.mp (e (i δ (hδ x0 (Finset.mem_insert_self _ _))) 1
          fun s hs => hδ s (Finset.mem_insert_of_mem hs))
        rw [OneMemClass.coe_one, cc1, mul_one, inv_mem_iff] at h1
        simp only [b, hjz]
        exact hk _ (W2 _ h1 r)
  let B : RingAut z.G.CC → Fin M.R → PowerSeries z.G.CC := fun σ r => es (-x) * b σ r
  let N : Fin (M.d + 1) → Fin M.R → PowerSeries z.G.CC := fun k r => es (-x) * w r k
  have hS : hasHiggsComponents (fun δ : z.G.De => B δ.1) N := hasHiggsComponents_of_coeff hw2
  have hB1 : ∀ (δ : z.G.De) (h0 : δ.1 x0 = x0) (τ : isometricAutFixing A.H) r, B (δ.1 * τ.1) r = B δ.1 r + mapSeriesCoeffs δ (B τ.1 r) :=
    fun δ h0 τ r => by
    simp only [B, hb1 δ h0, map_mul, fieldExtension_map_es, mul_add, ← mul_assoc, ← expSeries_add₅]
    congr 3
    rw [RingHom.coe_coe, map_neg]
    linear_combination hx1 δ h0
  have hTh : ∀ k r, ThetaConnection z.T (N k) r = N k r := fun k r => by
    have h1 := hJ (three_le_prime_of_ctx₅ X) M.d M.e M.R act c up U M.T hB z.G L x0 F hL A res hio hres act.G (N k) 1 act.G_open
      (fun σ hσ r => ?_) r
    · rw [eβ] at h1
      rw [Int.cast_one, one_mul] at h1
      exact h1
    have hov : z.G.IsIsometricAutomorphismOver σ.1 (res σ : padicInertiaSubgroup p) := ⟨σ.2.1, fun a => by have := hres σ a; rwa [hio] at this,
      fun k => σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_H0_le A (GaussFieldAbelConverse.GaloisRestriction.re_y_H0 A k))⟩
    have hact := hA M.d M.e act c up hB.1 z.G.CC z.G.io z.G.θ σ.1 _ hσ hov.2.1 hov.2.2
    rw [eβ] at hact ⊢
    have hB2 : ∀ (τ : isometricAutFixing A.H) r, B (σ.1 * τ.1) r = B σ.1 r + (jz.mapMatrix (U (res σ)) *ᵥ
        fun l => rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (B τ.1 l)) r := fun τ r => by
      have h2 : cc (σ.1 * τ.1) = _ := hco σ τ ⟨_, hP.1 hσ⟩ rfl
      have h3 : M.D (X.ρ ⟨_, hP.1 hσ⟩ (cc τ.1)) = auxiliaryActionDatum p act U (res σ) (M.D (cc τ.1)) :=
        hX.2.2.2.2 ⟨_, hP.1 hσ⟩ hσ _ (hV τ)
      have h4 : ∀ f, rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (jz f) = jz (openActionSubst p act (res σ) f) := fun f => by
        rw [hjz, hjz, onZ, onZ, map_substAction_eq_inertiaAction_map]
        exact hact _
      have h5 : rescaleMapHom σ.1 (z.G.io (chi p (res σ : padicInertiaSubgroup p))) (es (-x)) = es (-x) * es (z.β (M.ab (cc σ.1))) := by
        rw [semilinearMap_es, ← expSeries_add₅, RingHom.coe_coe, map_neg]
        congr 1
        linear_combination -hx σ
      simp only [B, b, h2]
      rw [hX.1 _ (hV σ) _ ((hP.2.1 ⟨_, hP.1 hσ⟩ hσ _).mpr (hV τ)), h3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_add, map_mul, hjz (th p _), hth, mul_add]
      congr 1
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, h4, h5, Finset.mul_sum, RingHom.mapMatrix_apply,
        Matrix.map_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h6 := congrFun (HS_eqv hEx.1 hH hS hov (jz.mapMatrix (U (res σ))) (fun δ _ _ => hfix δ _) (B σ.1)
      ⟨{x0}, hT0, fun δ hδ δ' e r => by
        have h0 := hδ x0 (Finset.mem_singleton_self _)
        have s0 : σ.1 x0 = x0 := σ.2.2 _ (GaussFieldAbelConverse.GaloisRestriction.re_x_H A)
        have h0' : δ'.1 x0 = x0 := by simpa [s0, h0] using e x0
        have h7 := hB1 δ' h0' σ r
        rw [show δ'.1 * σ.1 = σ.1 * (i δ h0).1 from RingEquiv.ext e, hB2] at h7
        linear_combination -h7⟩ k) r
    rw [zpow_one]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h6
    rw [← hjz]
    rfl
  let Φ : Matrix (Fin 1) (Fin M.R) (PowerSeries z.G.CC) := fun _ r => es (z.β (M.ab (M.b r))) - 1
  have hΦ : ∀ v, (Φ *ᵥ v) 0 = dd z.β (fun r => M.ab (M.b r)) v := fun v =>
    show ∑ r, Φ 0 r * v r = _ from Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hd : ∀ k, dd z.β (fun r => M.ab (M.b r)) (N k) = 0 := fun k => by
    have h1 := HS_lin hS Φ fun δ _ r => by
      simp only [Φ, map_sub, map_one, fieldExtension_map_es]
      exact congrArg (fun t => es t - 1) (δ.2.2 _ (point_beta_mem_baseField₂ z _))
    have h2 : hasHiggsComponents (fun δ : z.G.De => Φ *ᵥ B δ.1) fun _ => 0 := ⟨fun _ => es (-x), fun n => ⟨{x0}, hT0,
      fun δ hδ r => ⟨fun _ => by simp, by
        have h0 := hδ x0 (Finset.mem_singleton_self _)
        have h3 : (Φ *ᵥ B δ.1) r = mapSeriesCoeffs δ (es (-x)) - es (-x) := by
          rw [Subsingleton.elim r 0, hΦ, show B δ.1 = es (-x) • b δ.1 from rfl, dd_series_smul]
          simp only [b, hjz]
          rw [hdd _ (hV (i δ h0)), fieldExtension_map_es, mul_sub, ← expSeries_add₅, mul_one, RingHom.coe_coe, map_neg]
          congr 2
          linear_combination hx1 δ h0
        simp [h3]⟩⟩⟩
    rw [← hΦ]
    exact congrFun (congrFun (HS_uniq hH h1 h2) k) 0
  have ee : es x * es (-x) = 1 := by rw [← expSeries_add₅, add_neg_cancel, expSeries_zero₅]
  have hw : ∀ k, (fun r => w r k) = es x • N k := fun k => funext fun r => by
    simp only [N, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ee, one_mul]
  by_contra hn
  have := (hK1 x).1
  have h0 : z.K x = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
  have hz : ∀ k r, w r k = 0 := fun k r => by
    have h1 : (fun r => w r k) ∈ z.K x := ((hK1 x).2.1 _).mpr ⟨⟨fun r => hw1 r k, fun r => by
      rw [hw, thetaOperator_smul₂, hTh, eigensection_derivative_es, Pi.smul_apply, smul_eq_mul]
      ring⟩, by rw [hw, dd_series_smul, hd, mul_zero]⟩
    rw [h0] at h1
    exact congrFun h1 r
  choose u hu using fun r => hw2 r 0
  have hG0 : z.G.IsEtaFormOf (fun δ => M.ab (cc δ.1)) 0 := by
    refine ⟨fun i => ∑ r, z.G.zp (M.ab (M.b r) i) * u r, gaussField_eventually_mono (gaussField_eventually_and (gaussField_eventually_forall_finset Finset.univ fun r _ => hu r)
      ⟨{x0}, hT0, fun δ hδ => hδ x0 (Finset.mem_singleton_self _)⟩) fun δ hδ => ⟨by simp, fun l => ?_⟩⟩
    have h1 : ∀ r, z.G.zp (MvPowerSeries.constantCoeff (M.D (cc δ.1) r)) = δ.1 (u r) - u r := fun r => by
      have h2 := (hδ.1 r (Finset.mem_univ r)).2
      simp only [hz, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, sub_zero, coeff_zero_eq_constantCoeff,
        map_mul, eigensection_constantCoeff_es, one_mul, b, hjz, onZ_const] at h2
      exact h2
    have h3 : M.ab (cc δ.1) = ∑ r, MvPowerSeries.constantCoeff (M.D (cc δ.1) r) • M.ab (M.b r) := by
      refine eq_of_beta_eq hc hi ?_
      have h4 := congrArg (fun f => constantCoeff (derivative (R := z.G.CC) f)) (hdd _ (hV (i δ hδ.2)))
      simp only [dd, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, map_sub, eigensection_derivative_es, eigensection_constantCoeff_es,
        map_one, sub_self, zero_mul, add_zero, Derivation.map_one_eq_zero, sub_zero, constantCoeff_C, mul_one,
        onZ_const] at h4
      rw [← h4, ← AddMonoidHom.mk'_apply z.β l1, map_sum]
      exact Finset.sum_congr rfl fun r _ => (l3 _ _).symm
    have h5 : ∀ a, δ.1 (z.G.zp a) = z.G.zp a := fun a => δ.2.2 _ (pointMap_io_mem_FF z.G _)
    beta_reduce
    rw [h3]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h1, h5, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  exact hne ((hH _ M.h z.G).1 _ _ _ (Classical.epsilon_spec (p := z.G.IsEtaFormOf fun δ => M.ab (cc δ.1)) ⟨0, hG0⟩) hG0)

end
end ProPGrothendieck.D.W71.Ch
end


section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def abKernelModPow₂ {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  mul_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨M.V.mul_mem hv hw, fun i => ?_⟩
    rw [hadd v hv w hw]; exact dvd_add (hv' i) (hw' i)
  one_mem' := by
    refine ⟨M.V.one_mem, fun i => ?_⟩
    have h := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h
    have : M.ab 1 i = 0 := by linear_combination -h
    rw [this]; exact dvd_zero _
  inv_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨M.V.inv_mem hv, fun i => ?_⟩
    have h1 := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h1
    have h := congrFun (hadd v hv v⁻¹ (M.V.inv_mem hv)) i
    rw [mul_inv_cancel, Pi.add_apply] at h
    have : M.ab v⁻¹ i = -M.ab v i := by linear_combination -h - h1
    rw [this]; exact dvd_neg.mpr (hv' i)

theorem isOpen_abKernelModPow₂ {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (hVo : IsOpen (M.V : Set X.F)) (hc : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F)) (k : ℕ) :
    IsOpen ((abKernelModPow₂ M hadd k : Subgroup X.F) : Set X.F) := by
  have : ((abKernelModPow₂ M hadd k : Subgroup X.F) : Set X.F) =
      ⋂ i, ((M.V : Set X.F) ∩ (fun y => M.ab y i) ⁻¹' {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a}) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hv'⟩ i; exact ⟨hv, hv' i⟩
    · intro h
      exact ⟨(h ⟨0, by omega⟩).1, fun i => (h i).2⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hc i).isOpen_inter_preimage hVo (isOpen_setOf_pow_dvd₃ k)

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gHom_ab_of_factorsThroughFiniteQuotient (hR : GaussFieldAbelConverse.RestrictionStatement) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) :
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  have hcont : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F) := fun i => (hP.2.2.1 i).1
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  have hcc1 : cc 1 = 1 := by
    have h := hcoc 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h
    exact mul_eq_left.mp h.symm
  refine ⟨{x0}, fun s hs => ?_, fun σ τ hσ hτ => ?_, fun k => ?_⟩
  · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
  · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_singleton_self _)
    have hτx : τ.1 x0 = x0 := hτ x0 (Finset.mem_singleton_self _)
    have h := hcoc ⟨σ.1, hlift σ hσx⟩ ⟨τ.1, hlift τ hτx⟩ 1 (by rw [hres1 σ hσx]; simp)
    have e : (σ * τ).1 = ((⟨σ.1, hlift σ hσx⟩ : isometricAutFixing A.H) * ⟨τ.1, hlift τ hτx⟩).1 := rfl
    show M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1)
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV ⟨σ.1, hlift σ hσx⟩) _ (hV ⟨τ.1, hlift τ hτx⟩)
  · obtain ⟨T', hT'alg, hT'⟩ := hfac (abKernelModPow₂ M hadd k) (isOpen_abKernelModPow₂ M hadd hVo hcont k)
    refine ⟨insert x0 T', fun s hs => ?_, fun σ hσ => ?_⟩
    · rcases Finset.mem_insert.mp hs with hs | hs
      · subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
      · obtain ⟨q, hq0, hq, hqs⟩ := hT'alg s hs
        exact isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, hq0, fun n => A.H_le (hq n), hqs⟩
    · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_insert_self _ _)
      have h := hT' ⟨σ.1, hlift σ hσx⟩ 1 fun s hs => by
        rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
      simp only [OneMemClass.coe_one, hcc1] at h
      have hm : cc σ.1 ∈ abKernelModPow₂ M hadd k := by
        have h2 := QuotientGroup.eq.mp h
        rw [mul_one] at h2
        exact (Subgroup.inv_mem_iff _).mp h2
      exact hm.2

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eta_of_twisted_coboundary_solution₃ (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (X : Ctx p) (M : Mod X) (z : Pt M)
    (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC)
    (hx : ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) :
    z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) := by
  classical
  have hG := gHom_ab_of_factorsThroughFiniteQuotient hR X M z L x0 F hL A res cc hres hV hcoc hfac
  obtain ⟨-, hβc, hβl, -⟩ := hCL1 X M z
  obtain ⟨-, hlin2, hneg, -⟩ := ProPGrothendieck.D.W71.Ch.pointMap_padicInt_linear hβl
  obtain ⟨cβ, hcβ, hcβ'⟩ := hβc
  have hinj : ∀ a a' : M.B, z.β a = z.β a' → a = a' := by
    intro a a' h
    have h1 : z.β (a - a') = 0 := by rw [sub_eq_add_neg, hlin2, hneg, h, add_neg_cancel]
    have h2 := hcβ' (a - a')
    rw [h1, norm_zero] at h2
    have h3 : ‖a - a'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨-, -, -, hπc, -⟩ := hH κ hG
  obtain ⟨hGπ, hπ⟩ := hπc M.h (-LinearMap.id)
  obtain ⟨-, hgerm, -⟩ := hH _ hGπ
  have hEv : z.G.HoldsOnOpenGaussSubgroup (fun δ => z.P x δ = (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (κ σ)) δ) := by
    refine ⟨{x0}, fun s hs => ?_, fun δ hδ => ?_⟩
    · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
    · have hδx : δ.1 x0 = x0 := hδ x0 (Finset.mem_singleton_self _)
      have h := hx ⟨δ.1, hlift δ hδx⟩
      rw [hres1 δ hδx] at h
      simp only [OneMemClass.coe_one, chi, map_one, Units.val_one, one_mul] at h
      have hex : ∃ a, z.β a = δ.1 x - x := ⟨-κ δ, by rw [hneg, ← h]⟩
      have hs := Classical.epsilon_spec hex
      apply hinj
      change z.β (z.G.PP z.β x δ) = _
      rw [show z.G.PP z.β x δ = Classical.epsilon fun a => z.β a = δ.1 x - x from rfl, hs]
      simp only [LinearMap.neg_apply, LinearMap.id_apply]
      rw [hneg, ← h]
  obtain ⟨-, hhy⟩ := hgerm (z.P x) hEv
  unfold Pt.eta
  rw [hhy]
  funext i k
  rw [hπ i k]
  simp [Pi.single_apply]

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_mem_baseField {X : Ctx p} {M : Mod X} (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (theta_apply_mem_gaussField_FF z.G j) (solution_io_mem_FF z.G _)

theorem beta_eq_coboundary {X : Ctx p} {M : Mod X} (z : Pt M) (κ : z.G.De → M.B) (u : Fin M.h → z.G.CC)
    (σ : z.G.De)
    (hE : ∀ i, z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = σ.1 (u i) - u i)
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy κ i k) = 0) :
    z.β (κ σ) = σ.1 (∑ j, z.G.θ j * z.G.frm (z.c j) u) - ∑ j, z.G.θ j * z.G.frm (z.c j) u := by
  have hfix : ∀ a ∈ z.G.FF, σ.1 a = a := σ.2.2
  simp only [map_sum, map_mul, GF.frm, hfix _ (theta_apply_mem_gaussField_FF z.G _), hfix _ (solution_io_mem_FF z.G _)]
  have e1 : ∀ i, σ.1 (u i) = z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i :=
    fun i => by rw [hE i]; ring
  simp only [e1]
  have key : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) *
      ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = 0 := by
    have : ∀ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) =
        ∑ k, z.G.θ k * z.G.zp (z.G.κ k σ) * (z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.hy κ i k) := by
      intro j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have := h0 k
    simp only [GF.frm] at this
    rw [this, mul_zero]
  have hβ : z.β (κ σ) = ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) := by
    unfold Pt.β form
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  rw [hβ]
  have hR : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * (z.G.zp (κ σ i) -
        ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * u i =
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hR, key, sub_zero]

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end


section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_add₈ {X : Ctx p} {M : Mod X} (z : Pt M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  unfold Pt.β form
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem baseField_le_of_genOver₂ {X : Ctx p} {M : Mod X} {z : Pt M} {L : Subfield z.G.CC} {x0 : z.G.CC}
    {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) : z.G.FF ≤ L :=
  fun _ ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)

theorem exists_sub_eq_neg_beta (hHy : EtaExistsUnique p) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) :
    ∃ x2 : z.G.CC, ∀ σ : isometricAutFixing L, σ.1 x2 - x2 = - z.β (M.ab (cc σ.1)) := by
  classical
  have hG := gHom_ab_of_factorsThroughFiniteQuotient GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hcoc hfac
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨⟨u, T0, hT0, hT0'⟩, -⟩ := hH κ hG
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  obtain ⟨-, -, -, -, hRr⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hFL := baseField_le_of_genOver₂ hL
  let jL : isometricAutFixing L → z.G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFL ha)⟩
  let jH : isometricAutFixing L → isometricAutFixing A.H := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (A.H_le ha)⟩
  have hres1 : ∀ σ : isometricAutFixing L, res (jH σ) = 1 := fun σ => (hone _).2 fun a ha => σ.2.2 a ha
  have hkadd : ∀ σ τ : isometricAutFixing L, M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1) := by
    intro σ τ
    have h := hcoc (jH σ) (jH τ) 1 (by rw [hres1 σ]; simp)
    have e : (σ * τ).1 = (jH σ * jH τ).1 := rfl
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV (jH σ)) _ (hV (jH τ))
  set y : z.G.CC := ∑ j, z.G.θ j * z.G.frm (z.c j) u with hy
  set φ : isometricAutFixing L → z.G.CC := fun σ => σ.1 (-y) - (-y) + z.β (M.ab (cc σ.1)) with hφ
  have hfixL : ∀ (σ : isometricAutFixing L) (a : M.B), σ.1 (z.β a) = z.β a := fun σ a => σ.2.2 _ (hFL (beta_mem_baseField z a))
  have hcocφ : ∀ σ τ : isometricAutFixing L, φ (σ * τ) = φ σ + ((isometricAutFixing L).subtype σ) (φ τ) := by
    intro σ τ
    simp only [hφ, Subgroup.coe_subtype, map_add, map_sub, hfixL, hkadd, point_beta_add₈]
    change σ.1 (τ.1 (-y)) - -y + (z.β (M.ab (cc σ.1)) + z.β (M.ab (cc τ.1))) = _
    ring
  have hT0L : finsetAlgebraicOver L T0 := fun s hs => by
    obtain ⟨q, hq0, hq, hqs⟩ := hT0 s hs
    exact ⟨q, hq0, fun n => hFL (hq n), hqs⟩
  obtain ⟨N, hNn, hNf, hNfix⟩ := exists_normal_finite_index_fixing_finset L T0 hT0L
  have hvan : ∀ n ∈ N, φ n = 0 := by
    intro n hn
    obtain ⟨-, hE⟩ := hT0' (jL n) (hNfix n hn)
    have hb := beta_eq_coboundary z κ u (jL n) hE h0
    simp only [hφ]
    change n.1 (-y) - -y + z.β (κ (jL n)) = 0
    rw [hb, map_neg]
    ring
  obtain ⟨y2, hy2⟩ := coboundary_of_vanishes_on_finite_index_normal (isometricAutFixing L).subtype N φ hcocφ hvan
  refine ⟨-y - y2, fun σ => ?_⟩
  have := hy2 σ
  simp only [hφ, Subgroup.coe_subtype] at this
  rw [map_sub]
  linear_combination this

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_norm_beta_lt_of_pow_dvd₃ {X : Ctx p} {M : Mod X} (z : Pt M) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a : M.B, (∀ i, (p : ℤ_[p]) ^ k ∣ a i) → ‖z.β a‖ < ε := by
  have hc : Continuous z.β := by
    unfold Pt.β form
    simp only [map_sum, map_mul]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (z.G.zp_cont.comp (continuous_apply i)).mul continuous_const)
  have h0 : z.β 0 = 0 := by simp [Pt.β, form]
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨k, fun a ha => ?_⟩
  have h1 : ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (ha i))
  have := h a (by rw [dist_zero_right]; exact h1.trans_lt hk)
  rwa [h0, dist_zero_right] at this

theorem exists_norm_twisted_sub_add_beta_lt (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC) (ε : ℝ) (hε : 0 < ε) :
    ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧ ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧
      ‖z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1))‖ < ε := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  have hcc1 : cc 1 = 1 := by
    have h := hcoc 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h
    exact mul_eq_left.mp h.symm
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨-, -, -, hden, -⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hden ▸ Set.mem_univ x) _ h4
  rw [dist_eq_norm] at hd
  obtain ⟨k, hk⟩ := exists_norm_beta_lt_of_pow_dvd₃ z h4
  obtain ⟨T, hT, hT'⟩ := hfac (abKernelModPow₂ M hadd k) (isOpen_abKernelModPow₂ M hadd hVo (fun i => (hP.2.2.1 i).1) k)
  obtain ⟨O, hO, hO1, hOv⟩ := exists_open_nhds_subset_image_fixer z.G hL A res hres (insert a T) fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ha
    · exact hT s hs
  have hχ : Continuous fun v : padicInertiaSubgroup p => z.G.io (chi p (v : padicAbsGaloisGroup p)) :=
    z.G.zp_cont.comp (padicCyclotomicChar_cont.comp continuous_subtype_val)
  refine ⟨O ∩ {v | ‖(z.G.io (chi p (v : padicAbsGaloisGroup p)) - 1) * a‖ < ε / 4},
    hO.inter (isOpen_lt ((hχ.sub continuous_const).mul continuous_const).norm continuous_const),
    ⟨hO1, by change ‖_‖ < _; rw [io_chi_one, sub_self, zero_mul, norm_zero]; exact h4⟩, ?_⟩
  rintro v ⟨hv, hv2⟩
  obtain ⟨σ, rfl, hσ⟩ := hOv v hv
  refine ⟨σ, rfl, ?_⟩
  have h := hT' σ 1 fun s hs => by rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
  simp only [OneMemClass.coe_one, hcc1] at h
  have h2 := QuotientGroup.eq.mp h
  rw [mul_one] at h2
  have h3 := hk _ ((Subgroup.inv_mem_iff _).mp h2).2
  set χ := z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
  have e : χ * σ.1 x - x + z.β (M.ab (cc σ.1)) =
      χ * σ.1 (x - a) - (x - a) + (χ - 1) * a + z.β (M.ab (cc σ.1)) := by
    rw [map_sub, hσ a (Finset.mem_insert_self _ _)]; ring
  have h5 : ‖χ * σ.1 (x - a)‖ ≤ ‖x - a‖ := by
    rw [norm_mul, σ.2.1]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_io_chi_le_one z.G _)
  have h6 : ‖(χ - 1) * a‖ < ε / 4 := hv2
  rw [e]
  have n1 := norm_add_le (χ * σ.1 (x - a) - (x - a) + (χ - 1) * a) (z.β (M.ab (cc σ.1)))
  have n2 := norm_add_le (χ * σ.1 (x - a) - (x - a)) ((χ - 1) * a)
  have n3 := norm_sub_le (χ * σ.1 (x - a)) (x - a)
  linarith

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end


section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_statement_of_restriction (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (hX : TwistedCoboundarySolution p)
    (hCl : EigensectionInKernel₂ p) : SectionGivesBlock₃ p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac
  refine ⟨gHom_ab_of_factorsThroughFiniteQuotient hR X M z L x0 F hL A res cc hres hV hcoc hfac, fun hne hzero => ?_⟩
  obtain ⟨x, hx⟩ := hX X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hzero
  exact ⟨x, hCl X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hne hzero x hx,
    eta_of_twisted_coboundary_solution₃ hR hHy hCL1 X M z L x0 F hL A res cc hres hV hcoc hfac x hx, hx⟩

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end

section

namespace ProPGrothendieck.D.W71.GoodOverCuspsPoints
open ProPGrothendieck.D.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistedCoboundarySolution_of_etaExistsUnique (hHy : EtaExistsUnique p) : TwistedCoboundarySolution p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac h0
  obtain ⟨x, hx⟩ := exists_sub_eq_neg_beta hHy X M z L x0 F hL A res cc hres hV hcoc hfac h0
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  obtain ⟨-, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hall res hres).2.1
  have hσio : ∀ (σ : isometricAutFixing A.H) (a : ℂ_[p]),
      σ.1 (z.G.io a) = z.G.io (((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := fun σ a => hio ▸ hres σ a
  have hσθ : ∀ (σ : isometricAutFixing A.H) (j : Fin (M.d + 1)), σ.1 (z.G.θ j) = z.G.θ j := by
    intro σ j
    refine σ.2.2 _ ?_
    rw [A.H_eq]
    refine Subfield.subset_closure (Or.inl ?_)
    rw [A.H0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  have hσχ : ∀ (σ : isometricAutFixing A.H) (u : padicAbsGaloisGroup p), σ.1 (z.G.io (chi p u)) = z.G.io (chi p u) := by
    intro σ u
    rw [hσio]
    exact congrArg z.G.io (padicAbsGalois_smul_algebraMap _ _)
  have hχ : ∀ σ τ : isometricAutFixing A.H, z.G.io (chi p ((res (σ * τ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * z.G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    intro σ τ
    simp only [chi, map_mul, Subgroup.coe_mul, Units.val_mul]
  have hβ : ∀ σ τ : isometricAutFixing A.H, z.β (M.ab (cc (σ * τ).1)) = z.β (M.ab (cc σ.1)) +
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 (z.β (M.ab (cc τ.1))) := by
    intro σ τ
    let u : X.H0 := ⟨res σ, hU.2.1 (res σ).2⟩
    have hu : X.ρ u (cc τ.1) ∈ M.V := (hU.2.2.1 u (res σ).2 _).2 (hV τ)
    rw [hcoc σ τ u rfl, show M.ab (cc σ.1 * X.ρ u (cc τ.1)) = M.ab (cc σ.1) + M.ab (X.ρ u (cc τ.1)) from
      funext fun i => (hP.2.2.1 i).2 _ (hV σ) _ hu, point_beta_add₈]
    congr 1
    unfold Pt.β
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU.2.2.2 u (res σ).2 _ (hV τ) j, map_mul, map_mul, hσθ, hσio]
    ring
  obtain ⟨y, hy⟩ := weight_one_cocycle_is_coboundary (ProPGrothendieck.D.W71.Ch.three_le_prime_of_ctx₅ X) z.G hL A res hres
    (fun σ => z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1)))
    (fun σ τ => by
      rw [hχ, hβ, map_add, map_sub, map_mul, hσχ, show (σ * τ).1 x = σ.1 (τ.1 x) from rfl]
      ring)
    (fun σ hσ => by
      have h := hx ⟨σ.1, σ.2.1, (hone σ).1 hσ⟩
      rw [hσ, OneMemClass.coe_one, io_chi_one, one_mul]
      linear_combination h)
    (exists_norm_twisted_sub_add_beta_lt X M z L x0 F hL A res cc hres hcoc hfac x)
  refine ⟨x - y, fun σ => ?_⟩
  rw [map_sub]
  linear_combination hy σ

theorem point_statement_of_eta_classes (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (hCl : EigensectionInKernel₂ p) : SectionGivesBlock₃ p :=
  point_statement_of_restriction GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ hHy hCL1 (twistedCoboundarySolution_of_etaExistsUnique hHy) hCl

end
end ProPGrothendieck.D.W71.GoodOverCuspsPoints
end


section

namespace ProPGrothendieck.D.W71
open ProPGrothendieck.D.L0
variable (p : ℕ) [Fact p.Prime]

theorem w71_Ex : CuspGoodExamplesExist p := GoodOverCuspsExamples.ex_main p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end ProPGrothendieck.D.W71
end

section

namespace ProPGrothendieck.D.W71
open ProPGrothendieck.D.L0
variable (p : ℕ) [Fact p.Prime]

theorem classesOfPoint_holds₃ : ClassesOfPoint p :=
  Ch.classesOfPoint_of_descent₃ (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (freeModuleSplittingOnSigma_holds p) (splittingProperty_holds p) (equivariantMapCommutesWithTheta_holds p) (restrictionEquivariance_holds p) (denseArithmeticFormsExist_holds p) (etaExistsUnique_holds₂ p)
    (etaBoundByIndex_holds p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ GaussFieldAbelConverse.etaFormProperties_holds₂ GaussFieldAbelConverse.descentTheorem_holds₄ GaussFieldAbelConverse.eigenvectorSumsEqKernel_holds₂
theorem w71_Pt : SectionGivesBlock₃ p :=
  GoodOverCuspsPoints.point_statement_of_eta_classes (etaExistsUnique_holds₂ p) (classesOfPoint_holds₃ p) (Ch.eigensectionInKernel_of_higgs (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₃ p) (restrictionEquivariance_holds p)
    (etaExistsUnique_holds₂ p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (higgsComponentsHolomorphic_holds p) (pureWeightJetsOnSigma_holds p) (w71_Cont p))

end ProPGrothendieck.D.W71
end

section

namespace ProPGrothendieck.D.W71
open ProPGrothendieck.D.L0
variable (p : ℕ) [Fact p.Prime]


end ProPGrothendieck.D.W71
end

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ArithmeticSymmetries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserSymmetry
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_twistedConj_eq_zero_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConj₃AtEveryPrime A σ v w ∈ M.V)
    {w : X.F} (hw : w ∈ M.V) (h0 : M.ab w = 0) : M.ab (twistedConj₃AtEveryPrime A σ v w) = 0 :=
  (hF ⟨_, (hN w).1 hw⟩).2 fun φ hφ => (smul_eq_zero_iff_eq ((σ : padicAbsGaloisGroup p)⁻¹)).1
    ((hF ⟨w, hw⟩).1 h0 _ (twistedConj_mem_weight_one_homs_atEveryPrime X M act hP A σ v hN φ hφ))

theorem ab_twistedConj_congr_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConj₃AtEveryPrime A σ v w ∈ M.V)
    {w w' : X.F} (hw : w ∈ M.V) (hw' : w' ∈ M.V) (he : M.ab w = M.ab w') :
    M.ab (twistedConj₃AtEveryPrime A σ v w) = M.ab (twistedConj₃AtEveryPrime A σ v w') := by
  have hm : w'⁻¹ * w ∈ M.V := M.V.mul_mem (M.V.inv_mem hw') hw
  have h0 : M.ab (w'⁻¹ * w) = 0 := by
    rw [pair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw') hw, pair_ab_inv_atEveryPrime p M act hP hw', he, neg_add_cancel]
  calc M.ab (twistedConj₃AtEveryPrime A σ v w) = M.ab (twistedConj₃AtEveryPrime A σ v (w' * (w'⁻¹ * w))) := by rw [mul_inv_cancel_left]
    _ = M.ab (twistedConj₃AtEveryPrime A σ v w') + M.ab (twistedConj₃AtEveryPrime A σ v (w'⁻¹ * w)) := by
      rw [twistedConj_mul₂_atEveryPrime, pair_ab_mul_atEveryPrime p M act hP ((hN _).1 hw') ((hN _).1 hm)]
    _ = M.ab (twistedConj₃AtEveryPrime A σ v w') := by rw [ab_twistedConj_eq_zero_atEveryPrime X M act hP hF A σ v hN hm h0, add_zero]

theorem exists_linearMap_ab_twistedConj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConj₃AtEveryPrime A σ v w ∈ M.V) :
    ∃ f : M.B →ₗ[ℤ_[p]] M.B, ∀ w ∈ M.V, f (M.ab w) = M.ab (twistedConj₃AtEveryPrime A σ v w) := by
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  choose wa hwa hwa' using hs
  let f : M.B → M.B := fun a => M.ab (twistedConj₃AtEveryPrime A σ v (wa a))
  have hf : ∀ w ∈ M.V, f (M.ab w) = M.ab (twistedConj₃AtEveryPrime A σ v w) := fun w hw =>
    ab_twistedConj_congr_atEveryPrime X M act hP hF A σ v hN (hwa _) hw (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M.ab (wa a * wa b) = a + b := by
      rw [pair_ab_mul_atEveryPrime p M act hP (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M.ab (wa a * wa b)) := by rw [hab]
      _ = M.ab (twistedConj₃AtEveryPrime A σ v (wa a * wa b)) := hf _ (M.V.mul_mem (hwa a) (hwa b))
      _ = M.ab (twistedConj₃AtEveryPrime A σ v (wa a) * twistedConj₃AtEveryPrime A σ v (wa b)) := by rw [twistedConj_mul₂_atEveryPrime]
      _ = f a + f b := pair_ab_mul_atEveryPrime p M act hP ((hN _).1 (hwa a)) ((hN _).1 (hwa b))
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen M.V M.ex.1).isCompact
  have hg : Continuous fun w : M.V => M.ab w :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1
  have hq : IsQuotientMap (fun w : M.V => M.ab w) :=
    IsClosedMap.isQuotientMap hg.isClosedMap hg (fun a => ⟨⟨wa a, hwa a⟩, hwa' a⟩)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ (fun w : M.V => M.ab w) = fun w : M.V => M.ab (twistedConj₃AtEveryPrime A σ v w) :=
      funext fun w => hf w w.2
    rw [e]
    exact hg.comp (Continuous.subtype_mk ((continuous_twistedConj₂_atEveryPrime A σ v).comp continuous_subtype_val)
      fun w => (hN w).1 w.2)
  have hsmul : ∀ (c : ℤ_[p]) (a : M.B), f (c • a) = c • f a := by
    intro c a
    have hz : ∀ n : ℤ, f ((n : ℤ_[p]) • a) = (n : ℤ_[p]) • f a := by
      intro n
      have h1 := map_zsmul (AddMonoidHom.mk' f hadd) n a
      simp only [AddMonoidHom.mk'_apply] at h1
      simp only [Int.cast_smul_eq_zsmul]
      exact h1
    have h1 : Continuous fun c : ℤ_[p] => f (c • a) := hfc.comp (continuous_id.smul continuous_const)
    have h2 : Continuous fun c : ℤ_[p] => c • f a := continuous_id.smul continuous_const
    exact congrFun (PadicInt.denseRange_intCast.equalizer h1 h2 (funext hz)) c
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, hf⟩

theorem exists_sym_twistedConj_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (v : X.F) (σ : A.G1) (hF : M.IsFull)
    (hN : ∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) :
    ∃ y : SymAtEveryPrime M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹ := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hN1 : ∀ w, w ∈ M.V ↔ twistedConj₃AtEveryPrime A σ v w ∈ M.V := hN
  have hb1 : ∀ w, twistedConj₃AtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) (twistedConj₃AtEveryPrime A σ v w) = w := twistedConj_left_inv₂_atEveryPrime A σ v
  have hb2 : ∀ w, twistedConj₃AtEveryPrime A σ v (twistedConj₃AtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w) = w := twistedConj_right_inv₂_atEveryPrime A σ v
  have hN2 : ∀ w, w ∈ M.V ↔ twistedConj₃AtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w ∈ M.V := fun w => by
    rw [hN1 (twistedConj₃AtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) w), hb2]
  obtain ⟨f, hf⟩ := exists_linearMap_ab_twistedConj_atEveryPrime X M act hP hF A σ v hN1
  obtain ⟨g, hg⟩ := exists_linearMap_ab_twistedConj_atEveryPrime X M act hP hF A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹) hN2
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  have hfg : f.comp g = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hg w hw, hf _ ((hN2 w).1 hw), hb2, LinearMap.id_apply]
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hf w hw, hg _ ((hN1 w).1 hw), hb1, LinearMap.id_apply]
  refine ⟨⟨twistedConj₃AtEveryPrime A σ v, ⟨fun w hw => (hN1 w).1 hw, fun a _ b _ h => ?_,
      fun w hw => ⟨_, (hN2 w).1 hw, hb2 w⟩⟩,
    fun a _ b _ => twistedConj_mul₂_atEveryPrime A σ v a b, (continuous_twistedConj₂_atEveryPrime A σ v).continuousOn,
    σ, inertiaCoboundary₂AtEveryPrime p X (A.ρ1 σ⁻¹ v), ⟨coboundaryMemSubgroupAtEveryPrime p X M act hP (A.ρ1 σ⁻¹ v), isOpen_coboundaryMemSubgroup_atEveryPrime p X M act hP _,
      coboundaryMemSubgroup_le_atEveryPrime p X M act hP _, (continuousOn_inertiaCoboundary₂_atEveryPrime p X _).mono (coboundaryMemSubgroup_le_atEveryPrime p X M act hP _), fun τ hτ => ?_⟩,
    LinearEquiv.ofLinear f g hfg hgf, fun w hw => (hf w hw).symm⟩, rfl, fun w _ => rfl⟩
  · have h2 := congrArg (twistedConj₃AtEveryPrime A σ⁻¹ (A.ρ1 σ⁻¹ v⁻¹)) h
    rwa [hb1, hb1] at h2
  · obtain ⟨-, h0, hV⟩ := hτ
    rw [Subtype.coe_eta] at hV
    refine ⟨by rw [inertiaCoboundary_of_mem₂_atEveryPrime p X _ τ.2, Subtype.coe_eta]; exact hV,
      ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galoisConj_mem_inertia_atEveryPrime A σ τ⟩, rfl, fun w _ => rho_galoisConj_twistedConj_eq_atEveryPrime A σ v τ w⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem two_le_prime_pairSymmetries_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem exists_transport_of_lat_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hEm : EmbeddingStatement p) (hH1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime) (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X)
    (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (y : SymAtEveryPrime M M1) (N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p])
    (hL : y.Lat z z1 N) : ∃ t : TrAtEveryPrime z z1, t.y = y ∧ t.N = N := by
  obtain ⟨H, hHo, hHle, hHc, hH'⟩ := y.tw
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hw : ∀ j, ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V K 1 (fun w : M.V => form (z.c j) (M.ab w)) := fun j => z.c_wt j
  choose Kj hKo hKle hE using hw
  set W : Subgroup (padicInertiaSubgroup p) := H ⊓ act.G ⊓ ⨅ j, Kj j with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hHo.inter act.G_open).inter (isOpen_iInter_of_finite hKo)
  have hmem : ∀ {τ : padicInertiaSubgroup p}, τ ∈ W → τ ∈ H ∧ τ ∈ act.G ∧ ∀ j, τ ∈ Kj j := fun hτ =>
    ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).1, (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hτ).1).2,
      fun j => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hτ).2 j⟩
  have hab := hP.2.2.1
  have hcoc : ∀ j, ∃ a : ℂ_[p], ∀ τ ∈ W, form (z.c j) (M.ab (y.u τ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * τ • a - a := by
    intro j
    refine hH1 p W 1 (fun τ => form (z.c j) (M.ab (y.u τ))) (two_le_prime_pairSymmetries_atEveryPrime X) hWo one_ne_zero ?_ ?_
    · have hc1 : ContinuousOn (fun τ => M.ab (y.u τ)) W :=
        (continuousOn_pi.2 fun i => (hab i).1).comp (hHc.mono fun τ hτ => (hmem hτ).1)
          fun τ hτ => (hH' ⟨τ, hHle (hmem hτ).1⟩ (hmem hτ).1).1
      exact (continuous_form_right (z.c j)).comp_continuousOn hc1
    · intro τ hτ τ' hτ'
      obtain ⟨hτH, hτG, hτK⟩ := hmem hτ
      obtain ⟨hτH', hτG', -⟩ := hmem hτ'
      have h0 : τ ∈ X.H0 := hHle hτH
      have h0' : τ' ∈ X.H0 := hHle hτH'
      have e := ab_sym_cocycle_mul_atEveryPrime y act hP H hH' ⟨τ, h0⟩ ⟨τ', h0'⟩ hτH hτH' hτG hτG'
      have hu' : y.u τ' ∈ M.V := (hH' ⟨τ', h0'⟩ hτH').1
      have hρ : X.ρ ⟨τ, h0⟩ (y.u τ') ∈ M.V := (hP.2.1 ⟨τ, h0⟩ hτG _).2 hu'
      show form (z.c j) (M.ab (y.u (τ * τ'))) = _
      rw [show τ * τ' = ((⟨τ, h0⟩ * ⟨τ', h0'⟩ : X.H0) : padicInertiaSubgroup p) from rfl, e, form_map_add]
      have hE' := (hE j).2 ⟨τ, h0⟩ (hτK j) ⟨y.u τ', hu'⟩ hρ
      simp only at hE'
      rw [hE']
      rfl
  choose a ha using hcoc
  obtain ⟨N', hN'n, hNN', hN'N⟩ := hL.2.1
  obtain ⟨φ, hφn, hφio, hφθ, hφs⟩ := (hEm _ _ z.G z1.G y.σ N N' hL.1 hN'n hN'N).1
  refine ⟨⟨y, N, hL, RingEquiv.ofBijective φ ⟨φ.injective, hφs hNN'⟩, hφn, hφio, hφθ, a,
    ⟨W, hWo, fun τ hτ j => ?_⟩⟩, rfl, rfl⟩
  rw [ha j τ hτ, zpow_one]
  rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def isFormCoboundaryNearOneAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (b : ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H →
    v⁻¹ * X.ρ τ v ∈ M.V ∧ form c (M.ab (v⁻¹ * X.ρ τ v)) =
      chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • b - b

theorem isFormCoboundaryNearOne_of_transport_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M M1 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    (v : X.F) (hc : t.y.Conj v) (j : Fin (M.d + 1)) : isFormCoboundaryNearOneAtEveryPrime M v (z.c j) (t.a j) := by
  obtain ⟨Ha, hao, ha⟩ := t.ha
  obtain ⟨Hy, hyo, -, -, hy⟩ := t.y.tw
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  refine ⟨Ha ⊓ Hy ⊓ coboundaryMemSubgroupAtEveryPrime p X M act hP v, ?_, fun τ hτ => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hao.inter hyo).inter (isOpen_coboundaryMemSubgroup_atEveryPrime p X M act hP v)
  obtain ⟨⟨h1, h2⟩, hG, h0, hV0⟩ := hτ
  have hV : v⁻¹ * X.ρ τ v ∈ M.V := hV0
  obtain ⟨hu, τ1, hτ1, hr⟩ := hy τ h2
  have hk : τ1 = τ := Subtype.ext (Subtype.ext (by rw [hτ1, hc.1]; simp))
  have hK : ∀ x : X.F, X.ρ τ x ∈ M.V ↔ x ∈ M.V := hP.2.1 τ hG
  have hcomm : ∀ w ∈ M.V, (v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ * w = w * ((v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ) := by
    intro w hw
    obtain ⟨x, rfl⟩ := (X.ρ τ).surjective w
    have hx : x ∈ M.V := (hK x).1 hw
    have e := hr x hx
    rw [hk, hc.2 x hx, hc.2 _ (M.V.mul_mem (M.V.mul_mem hu hw) (M.V.inv_mem hu)), map_mul, map_mul,
      map_inv] at e
    calc (v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ * X.ρ τ x
        = (X.ρ τ v)⁻¹ * (v * (t.y.u τ * X.ρ τ x * (t.y.u τ)⁻¹) * v⁻¹) * v * t.y.u τ := by group
      _ = _ := by rw [← e]; group
  have h3 := ab_eq_zero_of_central₂_atEveryPrime M act hP (M.V.mul_mem (M.V.inv_mem hV) hu) hcomm
  rw [pair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hV) hu, pair_ab_inv_atEveryPrime p M act hP hV] at h3
  have h4 : M.ab (v⁻¹ * X.ρ τ v) = M.ab (t.y.u τ) := by linear_combination -h3
  exact ⟨hV, by rw [h4]; exact ha τ h1 j⟩

theorem isFormCoboundaryNearOne_of_pow_smul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (n : ℕ) (b : ℂ_[p])
    (h : isFormCoboundaryNearOneAtEveryPrime M v ((p : ℂ_[p]) ^ n • c) ((p : ℂ_[p]) ^ n * b)) : isFormCoboundaryNearOneAtEveryPrime M v c b := by
  obtain ⟨H, ho, hH⟩ := h
  refine ⟨H, ho, fun τ hτ => ⟨(hH τ hτ).1, ?_⟩⟩
  have e := (hH τ hτ).2
  rw [form_smul_left₃, galois_smul_prime_pow_mul] at e
  have hp : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp (by linear_combination e)

theorem isFormCoboundaryNearOne_mul_eq_add_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v w : X.F) (hw : w ∈ M.V) (c : Fin M.h → ℂ_[p])
    (hc : M.ClosedFormHasWeight 1 c) (b b' : ℂ_[p]) (h : isFormCoboundaryNearOneAtEveryPrime M v c b) (h' : isFormCoboundaryNearOneAtEveryPrime M (v * w) c b') :
    b' = b + form c (M.ab w) := by
  obtain ⟨H, ho, hH⟩ := h
  obtain ⟨H', ho', hH'⟩ := h'
  obtain ⟨K, hKo, hKle, -, hE⟩ := hc
  obtain ⟨-, -, act, c0, up, U, hP, -, -⟩ := M.ex
  have key := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (p := p) X.hyp.1.1 (H ⊓ H' ⊓ K ⊓ act.G) 1 (b' - b - form c (M.ab w))
    (by
      rw [Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf]
      exact ((ho.inter ho').inter hKo).inter act.G_open) one_ne_zero (fun τ hτ => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hτ
      have h0 : τ ∈ X.H0 := hKle h3
      obtain ⟨m1, e1⟩ := hH ⟨τ, h0⟩ h1
      obtain ⟨-, e2⟩ := hH' ⟨τ, h0⟩ h2
      have hρ : X.ρ ⟨τ, h0⟩ w ∈ M.V := (hP.2.1 ⟨τ, h0⟩ h4 w).2 hw
      have hch : cyclotomicCharPow p τ 1 = chi p (τ : padicAbsGaloisGroup p) := by
        unfold cyclotomicCharPow
        rw [zpow_one]; rfl
      have e3 : form c (M.ab (X.ρ ⟨τ, h0⟩ w)) =
          cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • form c (M.ab w) := hE ⟨τ, h0⟩ h3 ⟨w, hw⟩ hρ
      have e4 : (v * w)⁻¹ * X.ρ ⟨τ, h0⟩ (v * w) = w⁻¹ * (v⁻¹ * X.ρ ⟨τ, h0⟩ v) * X.ρ ⟨τ, h0⟩ w := by
        rw [map_mul]; group
      rw [e4, pair_ab_mul_atEveryPrime p M act hP (M.V.mul_mem (M.V.inv_mem hw) m1) hρ,
        pair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw) m1, pair_ab_inv_atEveryPrime p M act hP hw, form_map_add, form_map_add,
        form_map_neg, e1, e3, hch] at e2
      show cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • (b' - b - form c (M.ab w)) = _
      rw [hch, galois_smul_sub_cp, galois_smul_sub_cp]
      simp only at e2
      linear_combination -e2)
  linear_combination key

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair

end

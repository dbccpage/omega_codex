import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.JetFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals Matrix
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac TotalDegreeBelow co Dat)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData CuspQuotientBidegreeFunctionals)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} (M : OneCuspModulePairAtEveryPrime p c)

def wp_C_atEveryPrime (n : ℕ) : Subgroup c.F := (powDivisibleSubgroup p M.V M.ab M.pair.2.2.1 n).normalCore

theorem wp_C_le_atEveryPrime (n : ℕ) {v : c.F} (hv : v ∈ wp_C_atEveryPrime M n) : v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ M.ab v i :=
  Subgroup.normalCore_le _ hv

theorem wp_C_op_atEveryPrime (n : ℕ) : IsOpenNormalOverN (wp_C_atEveryPrime M n) := by
  have : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  exact ⟨Subgroup.normalCore_normal _, AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ _ (isOpen_divisibilitySubgroup p M.opn _ _ n),
    Subgroup.normal_le_normalCore.2 fun v hv => ⟨M.cap hv, fun i => by rw [M.abEqZeroOfMemRadical v hv]; exact dvd_zero _⟩⟩
variable {m : ℕ} (π : padicIntMvPowerSeries p (M.d + 1 + M.e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))

def wp_f_atEveryPrime : (Fin M.R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (c.F → ℂ_[p]) where
  toFun l := fun y => coordinateJetFunctional p π l (extendCrossedMap M.V M.V M.D y)
  map_add' l l' := by funext y; simp [coordinateJetFunctional, add_mul, Finset.sum_add_distrib]
  map_smul' a l := by funext y; simp [coordinateJetFunctional, Finset.mul_sum, mul_assoc]

theorem wp_f_V_atEveryPrime (l : Fin M.R × Fin m → ℂ_[p]) {y : c.F} (hy : y ∈ M.V) :
    wp_f_atEveryPrime M π l y = ∑ i, l i * complexPadicCoordinates p π (M.D y) i := by
  show coordinateJetFunctional p π l (extendCrossedMap M.V M.V M.D y) = _
  simp [coordinateJetFunctional, extendCrossedMap, hy]

theorem wp_f_mul_atEveryPrime (l : Fin M.R × Fin m → ℂ_[p]) {x : c.F} (hx : x ∈ M.V) (y : c.F) :
    wp_f_atEveryPrime M π l (x * y) - wp_f_atEveryPrime M π l x = coordinateJetFunctional p π l (th p (M.ab x) • extendCrossedMap M.V M.V M.D y) := by
  show coordinateJetFunctional p π l _ - coordinateJetFunctional p π l _ = _
  rw [extendCrossedMap_mul p le_rfl M.ab M.D M.isFoxDerivationMatrix₃.1 hx y, coordinateJetFunctional_add, add_sub_cancel_left]

theorem jetFunctional_mem_bidegreeFunctionals_atEveryPrime {n j : ℕ} (hπ : Coord p (M.d + 1 + M.e) n j π) (l : Fin M.R × Fin m → ℂ_[p]) :
    wp_f_atEveryPrime M π l ∈ CuspQuotientBidegreeFunctionals p c.ρ (wp_C_atEveryPrime M n) (TotalDegreeBelow j) := by
  have hab := M.pair.2.2.1
  have ho := wp_C_op_atEveryPrime M n
  have hCV : wp_C_atEveryPrime M n ≤ powDivisibleSubgroup p M.V M.ab hab n := Subgroup.normalCore_le _
  have hf := isJet_coordinateJetFunctional p le_rfl M.opn M.opn M.ab hab M.D M.isFoxDerivationMatrix₃.1 M.isFoxDerivationMatrix₃.2.2.2.1 π hπ l
  refine (FirstOrderJetsCompleteCurves.CuspsJetsWeights.mem_polyDifference_iff_jet_functional_atEveryPrime (FirstOrderJetsCompleteCurves.U.frameExists_holds_atEveryPrime p) (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) ho.1 ho.2.1 ho.2.2 j _).2
    ⟨⟨hf.1, hf.2.1, fun u hu v hv w hw => hf.2.2.1 u (hCV hu) v (hCV hv) w (hCV hw), fun L hl h1 y => ?_⟩,
      fun r hr w hw y => ?_⟩
  · obtain ⟨l', h2, h4⟩ := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.exists_dif_eq_twistedDifference p (powDivisibleSubgroup p M.V M.ab hab n)
      (fun v => (((1 : powDivisibleSubgroup p M.V M.ab hab n →* ℂ_[p]ˣ) v : ℂ_[p]ˣ) : ℂ_[p])) _ hCV (fun v hv => by simp) L hl
    rw [h4]; exact hf.2.2.2 l' (h2.trans h1) y
  · have e : M.ab (w * r) = M.ab w := by
      funext i
      have := (hab i).2 w (hCV hw).1 r (M.cap hr)
      beta_reduce at this
      rw [this, M.abEqZeroOfMemRadical r hr]; simp
    rw [wp_f_mul_atEveryPrime M π l (M.V.mul_mem (hCV hw).1 (M.cap hr)), wp_f_mul_atEveryPrime M π l (hCV hw).1, e]

theorem wp_span_atEveryPrime {n j : ℕ} (hπ : Coord p (M.d + 1 + M.e) n j π) :
    Submodule.span ℂ_[p] (Set.range fun y : M.V => complexPadicCoordinates p π (M.D (y : c.F))) = ⊤ :=
  WeightLinearAlgebra.magnusImagesSpan_holds p B.H0 c.F c.ρ M.V M.V M.R 0 M.b Fin.elim0
    ⟨le_rfl, M.free, fun k => k.elim0, fun _ h h' => absurd h h'⟩ _ M.act M.ab M.pair M.D M.U M.isFoxDerivationMatrix₃ n j m π hπ

theorem wp_inj_atEveryPrime {n j : ℕ} (hπ : Coord p (M.d + 1 + M.e) n j π) (l : Fin M.R × Fin m → ℂ_[p])
    (h : ∀ y ∈ M.V, wp_f_atEveryPrime M π l y = 0) : l = 0 := by
  classical
  have h1 : ∀ x : Fin M.R × Fin m → ℂ_[p], l ⬝ᵥ x = 0 := fun x => by
    have hx : x ∈ Submodule.span ℂ_[p] (Set.range fun y : M.V => complexPadicCoordinates p π (M.D (y : c.F))) := by
      rw [wp_span_atEveryPrime M π hπ]; trivial
    induction hx using Submodule.span_induction with
    | mem _ hx => obtain ⟨y, rfl⟩ := hx; exact (wp_f_V_atEveryPrime M π l y.2).symm.trans (h y y.2)
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul a b _ hb => rw [dotProduct_smul, hb, smul_zero]
  funext i
  simpa using h1 (Pi.single i 1)

theorem wp_T_atEveryPrime {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hT : IsSen p (ac p c.ρ) T) {n j : ℕ}
    (hπ : Coord p (M.d + 1 + M.e) n j π) {H : Subgroup (padicInertiaSubgroup p)}
    {A : padicInertiaSubgroup p → Matrix (Fin M.R × Fin m) (Fin M.R × Fin m) ℤ_[p]} {Θ : Fin M.R × Fin m → Fin M.R × Fin m → ℂ_[p]}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hG : H ≤ M.act.G) (hA : isContinuousPadicRep p H A)
    (he : ∀ σ ∈ H, ∀ x : Fin M.R → padicIntMvPowerSeries p (M.d + 1 + M.e), pc p π (auxiliaryActionDatum p M.act M.U σ x) = A σ *ᵥ pc p π x)
    (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p A) Θ) (l : Fin M.R × Fin m → ℂ_[p]) {y : c.F} (hy : y ∈ M.V) :
    T (wp_f_atEveryPrime M π l) y = wp_f_atEveryPrime M π (l ᵥ* Matrix.of Θ) y := by
  have hp := c.hyp.1.1
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have ho := wp_C_op_atEveryPrime M n
  have ea : ∀ σ (hσ : σ ∈ H) (z : M.V), (acW p c.ρ M.V σ z : c.F) = c.ρ ⟨σ, M.pair.1 (hG hσ)⟩ z := fun σ hσ z => by
    rw [acW, dif_pos ⟨M.pair.1 (hG hσ), (M.pair.2.1 ⟨σ, M.pair.1 (hG hσ)⟩ (hG hσ) z).2 z.2⟩]
  obtain ⟨T', hT'⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p hp M.V (acW p c.ρ M.V)
  have hD : Dat p (acW p c.ρ M.V) H (fun z : M.V => pc p π (M.D z)) A := ⟨hH, hA, fun σ hσ z i => by
    have e1 : M.D (acW p c.ρ M.V σ z) = auxiliaryActionDatum p M.act M.U σ (M.D z) :=
      (congrArg M.D (ea σ hσ z)).trans (M.isFoxDerivationMatrix₃.2.2.2.2 ⟨σ, M.pair.1 (hG hσ)⟩ (hG hσ) z z.2)
    exact (congrArg (fun x => pc p π x i) e1).trans (congrFun (he σ hσ (M.D z)) i)⟩
  have n1 := (SenOperatorOnFunctions.FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p hp c.F M.V _ _ T T' Subtype.val H hH (fun σ hσ z => by
    rw [ea σ hσ, ac, dif_pos (M.pair.1 (hG hσ))]) hT hT' _
    ((FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p _ _ _ hC T hT _ ho.1 ho.2.1 (j + 1)).1 _
      ((FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p _ _ _ hC _ ho.1 ho.2.1).2.2.2.2.2.2.2.2.1 j (jetFunctional_mem_bidegreeFunctionals_atEveryPrime M π hπ l))).1).2
  rw [show wp_f_atEveryPrime M π l ∘ (Subtype.val : M.V → c.F) = co p l fun z : M.V => pc p π (M.D z) from
    funext fun z => wp_f_V_atEveryPrime M π l z.2, hT' _ H _ A Θ hD hΘ l] at n1
  rw [wp_f_V_atEveryPrime M π _ hy]
  exact (congrFun n1 ⟨y, hy⟩).symm

end

end AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights

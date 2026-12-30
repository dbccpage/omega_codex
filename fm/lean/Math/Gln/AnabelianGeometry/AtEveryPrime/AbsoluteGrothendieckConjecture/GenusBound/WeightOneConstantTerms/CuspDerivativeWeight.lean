import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.CuspDerivativeWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.W83.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MvPowerSeries Matrix Topology Filter Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def w1_eps_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (y : X.F) : Fin M.R → ℂ_[p] := fun r => GaussFieldAbelConverse.zc p (constantCoeff (M.D y r))

theorem w1_eps_mul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {u y : X.F} (hu : u ∈ M.V) (hy : y ∈ M.V) :
    w1_eps_atEveryPrime M (u * y) = w1_eps_atEveryPrime M u + w1_eps_atEveryPrime M y := by
  obtain ⟨-, -, act, c, up, U, -, ⟨hD1, -⟩, -⟩ := M.ex
  funext r
  have h1 := congrFun (hD1 u hu y hy) r
  show GaussFieldAbelConverse.zc p (constantCoeff (M.D (u * y) r)) =
    GaussFieldAbelConverse.zc p (constantCoeff (M.D u r)) + GaussFieldAbelConverse.zc p (constantCoeff (M.D y r))
  rw [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, OpenGroupFoxCalculus.constantCoeff_binomialMonomial, one_mul, map_add]

theorem w1_eps_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : w1_eps_atEveryPrime M 1 = 0 := by
  have h := w1_eps_mul_atEveryPrime M M.V.one_mem M.V.one_mem
  rw [mul_one] at h
  simpa using h

theorem w1_eps_cont_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {Z : Type} [TopologicalSpace Z] (f : Z → X.F) (hm : ∀ b, f b ∈ M.V)
    (hf : Continuous f) : Continuous fun b => w1_eps_atEveryPrime M (f b) := by
  obtain ⟨-, -, act, c, up, U, -, ⟨-, -, -, hD4, -⟩, -⟩ := M.ex
  have hs : Continuous fun b => (⟨f b, hm b⟩ : M.V) := hf.subtype_mk hm
  show Continuous fun b => fun r => GaussFieldAbelConverse.zc p (constantCoeff (M.D (f b) r))
  exact continuous_pi fun r => latticeFactorisation_continuous_zc.comp (continuous_constantCoeff_of_isLocallyConstant (fun b => M.D (f b) r) fun k =>
    (hD4 k r).comp_continuous hs)

theorem constant_term_padic_power_eq_smul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (E : Multiplicative ℤ_[p] →* X.F) (hE : Continuous E)
    (h1 : E (ofAdd 1) ∈ M.V) (a : ℤ_[p]) :
    w1_eps_atEveryPrime M (E (ofAdd a)) = GaussFieldAbelConverse.zc p a • w1_eps_atEveryPrime M (E (ofAdd 1)) := by
  have hVc : IsClosed (M.V : Set X.F) := M.V.isClosed_of_isOpen M.ex.1
  have hle : Cyc (E (ofAdd 1)) ≤ M.V :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr h1) hVc
  have hmem : ∀ b : ℤ_[p], E (ofAdd b) ∈ M.V := fun b => hle (CuspGroups₂.padicInt_hom_mem_cyc p E hE (ofAdd b))
  have hadd : ∀ b b' : ℤ_[p], w1_eps_atEveryPrime M (E (ofAdd (b + b'))) = w1_eps_atEveryPrime M (E (ofAdd b)) + w1_eps_atEveryPrime M (E (ofAdd b')) :=
    fun b b' => by rw [ofAdd_add, map_mul]; exact w1_eps_mul_atEveryPrime M (hmem b) (hmem b')
  let Φ : ℤ_[p] →+ (Fin M.R → ℂ_[p]) := AddMonoidHom.mk' (fun b => w1_eps_atEveryPrime M (E (ofAdd b))) hadd
  have hc : Continuous fun b : ℤ_[p] => E (ofAdd b) := hE.comp continuous_ofAdd
  have hΦ' : Continuous fun b : ℤ_[p] => w1_eps_atEveryPrime M (E (ofAdd b)) := w1_eps_cont_atEveryPrime M _ hmem hc
  have hg : Continuous fun b : ℤ_[p] => GaussFieldAbelConverse.zc p b • w1_eps_atEveryPrime M (E (ofAdd 1)) :=
    latticeFactorisation_continuous_zc.smul continuous_const
  have key := (PadicInt.denseRange_intCast (p := p)).equalizer hΦ' hg (funext fun n : ℤ => by
    show Φ (n : ℤ_[p]) = GaussFieldAbelConverse.zc p (n : ℤ_[p]) • w1_eps_atEveryPrime M (E (ofAdd 1))
    rw [map_intCast (GaussFieldAbelConverse.zc p) n, Int.cast_smul_eq_zsmul, ← zsmul_one (R := ℤ_[p]) n, map_zsmul]
    rfl)
  exact congrFun key a

end

end AbsoluteGrothendieck.W83.Du

import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
namespace TwistTransport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open RankinSelbergTheory.S1 (eX dX hasDerivAt_lieDerivative)
open AutomorphicRepComparison (Fa SubquotientReceivesModule StdAt tw)
open AutomorphicRepComparison.DeterminantTwist₂ (cx mulFn_absDetPow_apply mulFn_absDetPow_injective rt_mulFn_cx sm_cx_holds sm_mulFn_cx lie_of dX_mulFn_cx e0 flR flC)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem lieDeriv_mul_twist_leibniz {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : Matrix (Fin n) (Fin n) 𝕜} {Y : ArchimedeanMatrixAlgebra₂ K n}
    (hY : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) (x : ℝ) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    lieDerivativeAlong j X (mulFn (cx x) φ) = mulFn (cx x) (lieDerivativeAlong j X φ) + dX Y (cx x) 1 • mulFn (cx x) φ := by
  funext g
  rw [lie_of hY (sm_mulFn_cx x hs), dX_mulFn_cx x Y hs]
  show _ = cx x g * lieDerivativeAlong j X φ g + dX Y (cx x) 1 * (cx x g * φ g)
  rw [lie_of hY hs]

theorem dX_cx_eq_lD {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : Matrix (Fin n) (Fin n) 𝕜} {Y : ArchimedeanMatrixAlgebra₂ K n}
    (hY : ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) (x : ℝ) {c : GLFin n 𝕜 →* ℂ} (sc : SmoothG c)
    (hj : ∀ g, cx x (j g) = c g) : dX Y (cx x) 1 = AutomorphicRepresentationsGL.Loc.lD X c 1 := by
  have h1 := hasDerivAt_lieDerivative (sm_cx_holds (K := K) (n := n) x) Y 1 0
  rw [e0, mul_one] at h1
  have d := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG sc X 1
  refine h1.unique (d.congr_of_eventuallyEq (.of_forall fun s => ?_))
  show cx x (1 * ((eX Y s, 1) : GK K n)) = c (1 * matrixExpGL X s)
  rw [one_mul, one_mul, ← hY, hj]

theorem recv_mul {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n}
    (fl : ∀ X, ∃ Y : ArchimedeanMatrixAlgebra₂ K n, ∀ t, j (matrixExpGL X t) = ((eX Y t, 1) : GK K n)) (x : ℝ)
    {W V : Submodule ℂ (Fa K n)} (sV : ∀ φ ∈ V, RankinSelbergTheory.Sm φ)
    {P P' : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (c c' : GL (Fin n) 𝕜 →* ℂ) (hc : ∀ g, c g * c' g = 1)
    (sc : SmoothG c) (sc' : SmoothG c') (hj : ∀ g, cx x (j g) = c g)
    (sP : ∀ f ∈ P', SmoothG f) (hP : ∀ f ∈ P', (c' : _ → ℂ) * f ∈ P) (hP' : ∀ f ∈ P, (c : _ → ℂ) * f ∈ P')
    (h : SubquotientReceivesModule W V j (P : Set _)) : SubquotientReceivesModule (tw x W) (tw x V) j (P' : Set _) := by
  obtain ⟨T, ⟨f₀, hf₀, n₀⟩, hT⟩ := h
  have mem : ∀ {U : Submodule ℂ (Fa K n)} {ψ : Fa K n}, ψ ∈ U → mulFn (cx x) ψ ∈ tw x U :=
    fun h => Submodule.mem_map_of_mem h
  refine ⟨mulFn (cx x) ∘ₗ T ∘ₗ mulFn c', ⟨_, hP' f₀ hf₀, fun e => n₀ ?_⟩, fun f hf => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := e
    have e1 : (c' : _ → ℂ) * ((c : _ → ℂ) * f₀) = f₀ := funext fun y => by
      simp only [Pi.mul_apply]; linear_combination f₀ y * hc y
    have e2 : mulFn (cx x) w = mulFn (cx x) (T f₀) := by
      rw [← e1]; exact hw'
    rw [← mulFn_absDetPow_injective x e2]; exact hw
  have t := hT _ (hP f hf)
  refine ⟨mem t.1, fun k hk => ?_, fun X => ?_⟩
  · have e1 : (c' : _ → ℂ) * rt k f = c k • rt k ((c' : _ → ℂ) * f) := funext fun y => by
      simp only [rt, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      linear_combination (-c' y * f (y * k)) * hc k
    show mulFn (cx x) (T ((c' : _ → ℂ) * rt k f)) - rt (j k) (mulFn (cx x) (T ((c' : _ → ℂ) * f))) ∈ tw x W
    rw [e1, map_smul, map_smul, rt_mulFn_cx, hj, ← smul_sub, ← map_sub]
    exact Submodule.smul_mem _ _ (mem (t.2.1 k hk))
  · obtain ⟨Y, hY⟩ := fl X
    have d := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG sc X 1
    have d' := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG sc' X 1
    simp only [one_mul] at d d'
    have s : AutomorphicRepresentationsGL.Loc.lD X c 1 + AutomorphicRepresentationsGL.Loc.lD X c' 1 = 0 := by
      have := d.mul d'
      simp only [AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one, one_mul] at this
      exact this.unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq (.of_forall fun t => hc _))
    have e : AutomorphicRepresentationsGL.Loc.lD X ((c' : _ → ℂ) * f) = AutomorphicRepresentationsGL.Loc.lD X c' 1 • ((c' : _ → ℂ) * f) + (c' : _ → ℂ) * AutomorphicRepresentationsGL.Loc.lD X f :=
      funext fun y => AutomorphicRepresentationsGL.Loc.lD_eq_of_hasDerivAt (by
        simp only [Pi.mul_apply, map_mul]
        refine ((d'.const_mul (c' y)).mul (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (sP f hf) X y)).congr_deriv ?_
        simp [AutomorphicRepresentationsGL.Loc.expG_zero]; ring)
    have L := lieDeriv_mul_twist_leibniz hY x (sV _ t.1)
    rw [dX_cx_eq_lD hY x sc hj] at L
    have e2 : (c' : _ → ℂ) * lieDerivativeAlong (MonoidHom.id _) X f =
        lieDerivativeAlong (MonoidHom.id _) X ((c' : _ → ℂ) * f) - AutomorphicRepresentationsGL.Loc.lD X c' 1 • ((c' : _ → ℂ) * f) := by
      rw [show lieDerivativeAlong (MonoidHom.id _) X ((c' : _ → ℂ) * f) = _ from e]; abel
    have key : mulFn (cx x) (T ((c' : _ → ℂ) * lieDerivativeAlong (MonoidHom.id _) X f)) - lieDerivativeAlong j X (mulFn (cx x) (T ((c' : _ → ℂ) * f))) =
        mulFn (cx x) (T (lieDerivativeAlong (MonoidHom.id _) X ((c' : _ → ℂ) * f)) - lieDerivativeAlong j X (T ((c' : _ → ℂ) * f))) := by
      rw [e2, L, show AutomorphicRepresentationsGL.Loc.lD X c 1 = -AutomorphicRepresentationsGL.Loc.lD X c' 1 by linear_combination s]
      simp only [map_sub, map_smul, neg_smul]
      abel
    show mulFn (cx x) (T ((c' : _ → ℂ) * lieDerivativeAlong (MonoidHom.id _) X f)) - lieDerivativeAlong j X (mulFn (cx x) (T ((c' : _ → ℂ) * f))) ∈ tw x W
    rw [key]; exact mem (t.2.2 X)
end TwistTransport
end FontaineMazurTheory

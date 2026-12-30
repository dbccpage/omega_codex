import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.LastRowVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def Fr (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (x : Fin n → Ad k) : ℝ := if cut M x then F (pinf ∘ x) else 0

theorem Fr_nonneg (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hF : ∀ x, 0 ≤ F x) (x : Fin n → Ad k) : 0 ≤ Fr M F x := by
  unfold Fr; split_ifs
  · exact hF _
  · exact le_rfl

theorem Fx_ofReal_eq_Fr (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (x : Fin n → Ad k) :
    GeneralLinearForms.Proofs₂.ContinuationEqualRank.CutoffArchimedeanFunction M (fun y => (F y : ℂ)) x = (Fr M F x : ℂ) := by
  unfold GeneralLinearForms.Proofs₂.ContinuationEqualRank.CutoffArchimedeanFunction Fr; split_ifs <;> simp

theorem Fr_cont (hb : AdeleComponentProperties k) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (hF : Continuous F) : Continuous (Fr M F) := by
  have h := GeneralLinearForms.Proofs₂.ContinuationEqualRank.continuous_cutoffTensor hb M (fun y => (F y : ℂ)) (continuous_ofReal.comp hF)
  have e : Fr M F = fun x => (GeneralLinearForms.Proofs₂.ContinuationEqualRank.CutoffArchimedeanFunction M (fun y => (F y : ℂ)) x).re := by
    funext x; rw [Fx_ofReal_eq_Fr, ofReal_re]
  rw [e]; exact continuous_re.comp h

theorem wt_eq [AdeleTopologyProperties k] (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (x : Fin n → Ad k) : wt M F x = ENNReal.ofReal (Fr M F x) := by
  unfold wt Fr; split_ifs <;> simp

theorem vecMul_cont (A : Matrix (Fin n) (Fin n) (Ad k)) : Continuous fun y : Fin n → Ad k => y ᵥ* A := by
  refine continuous_pi fun j => ?_
  simp only [vecMul, dotProduct]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem Fr_fin (hb : AdeleComponentProperties k) (hbox : St_box) (hsa : St_sa) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (F : (Fin n → EE k) → ℝ)
    (hF : HasCompactSupport F) (g : G k n) : (Function.support fun ξ : Fin n → k => Fr M F (ra ξ ᵥ* g.val)).Finite := by
  have hK := GeneralLinearForms.Proofs₂.ContinuationEqualRank.hasCompactSupport_Fx hb hbox M hM (fun y => (F y : ℂ)) (hF.comp_left ofReal_zero)
  have hK' := hK.image (vecMul_cont (k := k) (n := n) g.inv)
  refine (Set.Finite.pi (t := fun i => {t : k | algebraMap k (Ad k) t ∈ (fun y : Fin n → Ad k => y i) ''
      ((fun y : Fin n → Ad k => y ᵥ* g.inv) '' tsupport (GeneralLinearForms.Proofs₂.ContinuationEqualRank.CutoffArchimedeanFunction M (fun y => (F y : ℂ))))})
    fun i => (hsa k).2.2.2.2.2 _ (hK'.image (continuous_apply i))).subset ?_
  intro ξ hξ
  refine Set.mem_univ_pi.2 fun i => ⟨ra ξ, ⟨ra ξ ᵥ* g.val, subset_tsupport _ ?_, ?_⟩, rfl⟩
  · rw [Function.mem_support, Fx_ofReal_eq_Fr]; exact ofReal_ne_zero.2 hξ
  · show (ra ξ ᵥ* g.val) ᵥ* g.inv = ra ξ
    rw [vecMul_vecMul, g.val_inv, vecMul_one]

theorem summable_Fr_vecMul (hb : AdeleComponentProperties k) (hbox : St_box) (hsa : St_sa) (M : (Ad k)ˣ) (hM : IsIntegralAdele₂ M.val) (F : (Fin n → EE k) → ℝ)
    (hF : HasCompactSupport F) (g : G k n) : Summable fun ξ : NonzeroVector k n => Fr M F (ra ξ.1 ᵥ* g.val) := by
  have hfin := (Fr_fin hb hbox hsa M hM F hF g).preimage (f := fun ξ : NonzeroVector k n => ξ.1) Subtype.val_injective.injOn
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun b hb => by
    simpa using hb

def SmulNormSq (φ : AdelicBoundedContinuous k n) : ℂ →L[ℂ] AdelicBoundedContinuous k n := (ContinuousLinearMap.id ℂ ℂ).smulRight (φ * star φ)

theorem Lp_apply (φ : AdelicBoundedContinuous k n) (z : ℂ) (g : G k n) : SmulNormSq φ z g = z * (φ g * conj (φ g)) := by
  simp [SmulNormSq]

theorem Lp_apply' (φ : AdelicBoundedContinuous k n) (z : ℂ) (g : G k n) : SmulNormSq φ z g = z * ((‖φ g‖ ^ 2 : ℝ) : ℂ) := by
  rw [Lp_apply, mul_conj']; push_cast; rfl

theorem per_Lp [AdeleTopologyProperties k] (φ : AdelicBoundedContinuous k n) (z : ℂ) : per 0 (SmulNormSq φ z) = z * per 0 fun g => φ g * conj (φ g) := by
  unfold per
  simp_rw [Lp_apply, mul_assoc]
  exact integral_const_mul _ _

def S (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (g : G k n) : ℝ := ∑' ξ : NonzeroVector k n, Fr M F (ra ξ.1 ᵥ* g.val)

theorem Gc_eq (φ : AdelicBoundedContinuous k n) (M : (Ad k)ˣ) (F : (Fin n → EE k) → ℝ) (σ : ℝ) (g : G k n) :
    (∑' ξ : NonzeroVector k n, if cut M (ra ξ.1 ᵥ* g.val) then SmulNormSq φ (F (pinf ∘ (ra ξ.1 ᵥ* g.val)) : ℂ) g else 0) * exp ((σ : ℂ) * lnd g) =
      ((S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g) : ℝ) : ℂ) := by
  have e : ∀ ξ : NonzeroVector k n, (if cut M (ra ξ.1 ᵥ* g.val) then SmulNormSq φ (F (pinf ∘ (ra ξ.1 ᵥ* g.val)) : ℂ) g else 0) =
      ((Fr M F (ra ξ.1 ᵥ* g.val) * ‖φ g‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ; unfold Fr; split_ifs
    · rw [Lp_apply']; push_cast; rfl
    · simp
  simp_rw [e]
  rw [← ofReal_tsum, tsum_mul_right]
  unfold S
  push_cast
  rfl

end GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant

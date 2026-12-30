import Gln.AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Averaging
import Gln.AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

open Five ThetaGeometricPoints AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}
variable {l : ℕ}

theorem hol_prod_and_tr_invariant {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair n'} {N : ℕ} (h : Iso Ω Ω' φ N)
    (hΩ : InSiegelHalfSpace₂ Ω) (hΩ' : InSiegelHalfSpace₂ Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (re a) = re (φ i a)) ∧
      ∀ F, Hol Ω' 1 F → Hol Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, tr 1 (re (φ i w)) F = F) →
        tr 1 (re w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_continuousLinearMap_extending_rat (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => denseRange_re.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_re_re]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨Hol.prod hΩ (l := fun _ => 1) (fun _ => hΩ')
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => denseRange_re.induction_on
      (p := fun x => per Ω' (T i x) = A i *ᵥ per Ω x) x
      (isClosed_eq (by unfold AnalyticThetaSeries.K.per cx; fun_prop) (by unfold AnalyticThetaSeries.K.per cx; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [AnalyticThetaSeries.K.tr, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ThetaUniformization.UniformizationLemmas

end

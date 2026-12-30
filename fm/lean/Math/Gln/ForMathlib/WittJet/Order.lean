import Gln.ForMathlib.WittJet.Normalised
import Gln.ForMathlib.WittJet.Pullback
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial
open WittVector (ofPadicInt)

attribute [local instance] gradedMonoid_weightLE

noncomputable section

namespace MvPolynomial

variable {ι κ R : Type*} [CommRing R] {w : κ → ℝ} (hw : 0 ≤ w) {c : ℝ}
include hw

theorem mem_weightGE_zero (f : MvPolynomial κ R) : f ∈ weightGE R w 0 :=
  mem_weightGE.2 fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ nsmul_nonneg (hw v) _

theorem aeval_sub_C_eval_mem_weightGE {x : ι → MvPolynomial κ R} {z : ι → R}
    (close : ∀ l, x l - C (z l) ∈ weightGE R w c) (f : MvPolynomial ι R) :
    aeval x f - C (eval z f) ∈ weightGE R w c := by
  induction f using induction_on with
  | C a => simp
  | add f g hf hg => simpa [add_sub_add_comm] using add_mem hf hg
  | mul_X f l hf =>
    have product : (aeval x f - C (eval z f)) * x l ∈ weightGE R w c := by
      simpa only [add_zero] using mul_mem_weightGE hf (mem_weightGE_zero hw (x l))
    simpa [sub_mul, smul_eq_C_mul, mul_sub] using
      add_mem product (Submodule.smul_mem _ (eval z f) (close l))

end MvPolynomial

namespace WittJet

variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {dep : ι → ℕ} {n : ℕ}
  (y : ι → WittVector p K) (w : WittIndex dep → ℝ) {θ θ' : ℝ}

def vanishingOrderGE (θ : ℝ) : Submodule K (JetRing K dep) :=
  (weightGE K w θ).comap (translate dep y).toLinearMap

instance : SetLike.GradedMonoid (vanishingOrderGE y w) where
  one_mem := by simpa [vanishingOrderGE] using (gradedMonoid_weightGE _).one_mem
  mul_mem θ θ' F G hF hG := by simpa [vanishingOrderGE] using mul_mem_weightGE hF hG

variable {y w}

theorem mem_vanishingOrderGE {F} :
    F ∈ vanishingOrderGE y w θ ↔ translate dep y F ∈ weightGE K w θ := Iff.rfl

theorem vanishingOrderGE_anti (h : θ ≤ θ') : vanishingOrderGE y w θ' ≤ vanishingOrderGE y w θ :=
  Submodule.comap_mono (weightGE_anti h)

theorem mem_vanishingOrderGE_zero (hw : 0 ≤ w) {F} : F ∈ vanishingOrderGE y w 0 :=
  mem_weightGE_zero hw _

theorem pullback_mem_vanishingOrderGE {Φ : κ → MvPolynomial ι (WittVector p K)}
    {a : κ → WittVector p K} {t : ι → ℝ} {t' : κ → ℝ}
    (close : ∀ c, aeval (fun l ↦ C (y l) + X l) (Φ c) - C (a c) ∈ weightGE _ t (t' c))
    {F : JetRing K fun _ ↦ n} (hF : F ∈ vanishingOrderGE a (coordWeight p _ t') θ) :
    pullback (fun _ ↦ n) _ Φ F ∈ vanishingOrderGE y (coordWeight p _ t) θ := by
  simpa [vanishingOrderGE, translate, pullback_pullback] using
    pullback_mem_weightGE (dep := fun _ ↦ n) close hF

variable (K dep) in
def padicEval [CharP K p] (z : ι → ℤ_[p]) : JetRing K dep →ₐ[K] K := eval K dep (ofPadicInt p K ∘ z)

end WittJet

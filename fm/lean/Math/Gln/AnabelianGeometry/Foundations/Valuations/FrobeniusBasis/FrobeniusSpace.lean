import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusVectorSpace

def FrV (K : Type) (_p : ℕ) : Type := K

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

instance : AddCommGroup (FrV K p) := inferInstanceAs (AddCommGroup K)

instance : Module K (FrV K p) :=
  letI : Module K (FrV K p) := inferInstanceAs (Module K K)
  Module.compHom (FrV K p) (frobenius K p)

def un (x : FrV K p) : K := x

def mk (p : ℕ) (x : K) : FrV K p := x

@[simp] theorem unwrap_mk (x : K) : un (mk p x) = x := rfl
@[simp] theorem mk_unwrap (x : FrV K p) : mk p (un x) = x := rfl
theorem unwrap_add (x y : FrV K p) : un (x + y) = un x + un y := rfl
theorem unwrap_zero : un (0 : FrV K p) = 0 := rfl
theorem unwrap_smul (a : K) (x : FrV K p) : un (a • x) = a ^ p * un x := by
  show frobenius K p a * un x = _
  rw [frobenius_def]

theorem unwrap_injective : Function.Injective (un (K := K) (p := p)) := fun _ _ h => h

theorem unwrap_sum {ι : Type} (s : Finset ι) (f : ι → FrV K p) : un (∑ i ∈ s, f i) = ∑ i ∈ s, un (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unwrap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, unwrap_add, ih]

def lin (e : Fin p → K) : (Fin p → K) →ₗ[K] FrV K p where
  toFun a := mk p (∑ i, a i ^ p * e i)
  map_add' a b := by
    apply unwrap_injective
    simp only [unwrap_add, unwrap_mk, Pi.add_apply, add_pow_char, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply unwrap_injective
    simp only [unwrap_smul, unwrap_mk, Pi.smul_apply, smul_eq_mul, mul_pow, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem un_lin_eq_sum_pow_mul (e : Fin p → K) (a : Fin p → K) : un (lin e a) = ∑ i, a i ^ p * e i := rfl

end FrobeniusVectorSpace
end G
end PadicSections

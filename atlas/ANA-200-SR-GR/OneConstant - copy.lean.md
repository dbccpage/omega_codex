import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic

/-!
# One constant ties comparison to response

A party has a commutative comparison product `cmp` and an antisymmetric response
bracket `rsp` that acts by Leibniz. Jacobi, associativity, complex numbers, states
and the constant itself are not assumed.

`one_constant`: if two responsive parties without square-zero comparisons have a
faithful joint party, there is exactly one `l` such that in BOTH parties the
order-dependence of comparing is `-l` times the double response.
-/

open TensorProduct

namespace OneConstant

structure Party (k A : Type*) [Field k] [AddCommGroup A] [Module k A] where
  cmp : A →ₗ[k] A →ₗ[k] A
  rsp : A →ₗ[k] A →ₗ[k] A
  cmp_comm : ∀ a b, cmp a b = cmp b a
  rsp_anti : ∀ a b, rsp a b = -rsp b a
  leibniz : ∀ a b c, rsp a (cmp b c) = cmp (rsp a b) c + cmp b (rsp a c)

variable {k A B C : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

namespace Party

/-- Order-dependence of comparing: compare with `a` then `c`, minus `c` then `a`. -/
def loop (P : Party k A) (c a x : A) : A := P.cmp c (P.cmp a x) - P.cmp a (P.cmp c x)

def NoSquareZero (P : Party k A) : Prop := ∀ a, P.cmp a a = 0 → a = 0
def Responsive (P : Party k A) : Prop := ∃ a b, P.rsp a b ≠ 0

/-- A responsive party without square-zero comparisons has a nonzero double response. -/
theorem exists_double (P : Party k A) (h2 : (2 : k) ≠ 0) (hs : P.NoSquareZero)
    (hr : P.Responsive) : ∃ c a x, P.rsp (P.rsp c a) x ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨y, z, hyz⟩ := hr
  have h' : ∀ x u v, P.rsp x (P.rsp u v) = 0 := fun x u v => by
    rw [P.rsp_anti, h, neg_zero]
  have e := h' y y (P.cmp z z)
  rw [P.leibniz, map_add, P.leibniz, P.leibniz, h' y y z] at e
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero] at e
  rw [← two_smul k] at e
  exact hyz (hs _ ((smul_eq_zero.mp e).resolve_left h2))

/-- Jacobi is a consequence, not a premise, once the constant is nonzero. -/
theorem jacobi_of_constant (P : Party k A) {l : k} (hl : l ≠ 0)
    (h : ∀ c a x, P.loop c a x = -l • P.rsp (P.rsp c a) x) (a b c : A) :
    P.rsp (P.rsp a b) c + P.rsp (P.rsp b c) a + P.rsp (P.rsp c a) b = 0 := by
  have e : P.loop a b c + P.loop b c a + P.loop c a b = 0 := by
    simp only [loop]
    rw [P.cmp_comm b a, P.cmp_comm c b, P.cmp_comm a c]
    abel
  rw [h, h, h, ← smul_add, ← smul_add] at e
  exact (smul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr hl)

end Party

/-- A faithful joint party. `unitA`, `unitB` are the trivial comparisons. Nothing is
assumed about the product or bracket of two genuinely joint comparisons. -/
structure Joint (P : Party k A) (Q : Party k B) (R : Party k C) where
  unitA : A
  unitB : B
  unitA_cmp : ∀ a, P.cmp a unitA = a
  unitB_cmp : ∀ b, Q.cmp b unitB = b
  j : A ⊗[k] B →ₗ[k] C
  faithful : Function.Injective j
  cmpA : ∀ a a' b, R.cmp (j (a ⊗ₜ unitB)) (j (a' ⊗ₜ b)) = j (P.cmp a a' ⊗ₜ b)
  cmpB : ∀ b a b', R.cmp (j (unitA ⊗ₜ b)) (j (a ⊗ₜ b')) = j (a ⊗ₜ Q.cmp b b')
  rspA : ∀ a a', R.rsp (j (a ⊗ₜ unitB)) (j (a' ⊗ₜ unitB)) = j (P.rsp a a' ⊗ₜ unitB)
  rspB : ∀ b b', R.rsp (j (unitA ⊗ₜ b)) (j (unitA ⊗ₜ b')) = j (unitA ⊗ₜ Q.rsp b b')
  indep : ∀ a b, R.rsp (j (a ⊗ₜ unitB)) (j (unitA ⊗ₜ b)) = 0

namespace Joint

variable {P : Party k A} {Q : Party k B} {R : Party k C} (J : Joint P Q R)
include J

theorem split (a : A) (b : B) :
    J.j (a ⊗ₜ b) = R.cmp (J.j (a ⊗ₜ J.unitB)) (J.j (J.unitA ⊗ₜ b)) := by
  rw [J.cmpA, J.unitA_cmp]

theorem rsp_local_left (c a : A) (d : B) :
    R.rsp (J.j (c ⊗ₜ d)) (J.j (a ⊗ₜ J.unitB)) = J.j (P.rsp c a ⊗ₜ d) := by
  rw [R.rsp_anti, J.split c d, R.leibniz, J.rspA, J.indep, map_zero, add_zero,
    J.cmpA, J.unitA_cmp, ← map_neg, ← neg_tmul, ← P.rsp_anti]

theorem rsp_local_right (c : A) (d b : B) :
    R.rsp (J.j (c ⊗ₜ d)) (J.j (J.unitA ⊗ₜ b)) = J.j (c ⊗ₜ Q.rsp d b) := by
  have h0 : R.rsp (J.j (J.unitA ⊗ₜ b)) (J.j (c ⊗ₜ J.unitB)) = 0 := by
    rw [R.rsp_anti, J.indep, neg_zero]
  rw [R.rsp_anti, J.split c d, R.leibniz, h0, map_zero, LinearMap.zero_apply, zero_add,
    J.rspB, J.cmpA, J.unitA_cmp, ← map_neg, ← tmul_neg, ← Q.rsp_anti]

/-- The bracket of joint comparisons is forced. -/
theorem rsp_joint (c a : A) (d b : B) :
    R.rsp (J.j (c ⊗ₜ d)) (J.j (a ⊗ₜ b))
      = J.j (P.rsp c a ⊗ₜ Q.cmp d b) + J.j (P.cmp c a ⊗ₜ Q.rsp d b) := by
  rw [J.split a b, R.leibniz, J.rsp_local_left, J.rsp_local_right, R.cmp_comm, J.cmpB,
    J.cmpA, Q.cmp_comm b d, P.cmp_comm a c]

/-- The joint product, computed from party A. -/
theorem forced_from_left (c a a' : A) (d b' : B) :
    R.cmp (J.j (P.rsp c a ⊗ₜ d)) (J.j (a' ⊗ₜ b'))
      = J.j (P.cmp (P.rsp c a) a' ⊗ₜ Q.cmp d b') + J.j (P.loop c a a' ⊗ₜ Q.rsp d b') := by
  have h := R.leibniz (J.j (c ⊗ₜ d)) (J.j (a ⊗ₜ J.unitB)) (J.j (a' ⊗ₜ b'))
  rw [J.cmpA, J.rsp_joint, J.rsp_local_left, J.rsp_joint, map_add, J.cmpA, J.cmpA,
    P.leibniz, add_tmul, map_add] at h
  rw [Party.loop, sub_tmul, map_sub]
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

/-- The same joint product, computed from party B. -/
theorem forced_from_right (x a' : A) (e b b' : B) :
    R.cmp (J.j (x ⊗ₜ Q.rsp e b)) (J.j (a' ⊗ₜ b'))
      = J.j (P.cmp x a' ⊗ₜ Q.cmp (Q.rsp e b) b') + J.j (P.rsp x a' ⊗ₜ Q.loop e b b') := by
  have h := R.leibniz (J.j (x ⊗ₜ e)) (J.j (J.unitA ⊗ₜ b)) (J.j (a' ⊗ₜ b'))
  rw [J.cmpB, J.rsp_joint, J.rsp_local_right, J.rsp_joint, map_add, J.cmpB, J.cmpB,
    Q.leibniz, tmul_add, map_add] at h
  rw [Party.loop, tmul_sub, map_sub]
  rw [← sub_eq_zero] at h ⊢
  rw [← neg_eq_zero, ← h]
  abel

/-- The exchange identity. -/
theorem exchange (c a a' : A) (e b b' : B) :
    P.loop c a a' ⊗ₜ[k] Q.rsp (Q.rsp e b) b' = P.rsp (P.rsp c a) a' ⊗ₜ[k] Q.loop e b b' := by
  have h := (J.forced_from_left c a a' (Q.rsp e b) b').symm.trans
    (J.forced_from_right (P.rsp c a) a' e b b')
  exact J.faithful (add_left_cancel h)

/-- A party with no response of its own is never moved by anything in the joint party. -/
theorem background_frozen (hP : ¬ P.Responsive) (a c : A) (d : B) :
    R.rsp (J.j (c ⊗ₜ d)) (J.j (a ⊗ₜ J.unitB)) = 0 := by
  have h : P.rsp c a = 0 := by
    by_contra h; exact hP ⟨c, a, h⟩
  rw [J.rsp_local_left, h, zero_tmul, map_zero]

end Joint

theorem exists_functional {V : Type*} [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) :
    ∃ f : Module.Dual k V, f v = 1 := by
  have : ∃ f : Module.Dual k V, f v ≠ 0 := by
    by_contra h; push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).mp h)
  obtain ⟨f, hf⟩ := this
  exact ⟨(f v)⁻¹ • f, by simp [hf]⟩

/-- **One constant.** -/
theorem one_constant (h2 : (2 : k) ≠ 0) {P : Party k A} {Q : Party k B} {R : Party k C}
    (J : Joint P Q R) (hPs : P.NoSquareZero) (hQs : Q.NoSquareZero)
    (hPr : P.Responsive) (hQr : Q.Responsive) :
    ∃! l : k, (∀ c a x, P.loop c a x = -l • P.rsp (P.rsp c a) x) ∧
      (∀ e b y, Q.loop e b y = -l • Q.rsp (Q.rsp e b) y) := by
  obtain ⟨c₀, a₀, x₀, hA⟩ := P.exists_double h2 hPs hPr
  obtain ⟨e₀, b₀, y₀, hB⟩ := Q.exists_double h2 hQs hQr
  obtain ⟨g, hg⟩ := exists_functional (k := k) hB
  obtain ⟨f, hf⟩ := exists_functional (k := k) hA
  have hP : ∀ c a x, P.loop c a x = g (Q.loop e₀ b₀ y₀) • P.rsp (P.rsp c a) x := by
    intro c a x
    have h := congrArg (fun t => TensorProduct.rid k A (LinearMap.lTensor A g t))
      (J.exchange c a x e₀ b₀ y₀)
    simpa [hg] using h
  have hQ : ∀ e b y, Q.loop e b y = g (Q.loop e₀ b₀ y₀) • Q.rsp (Q.rsp e b) y := by
    intro e b y
    have h := congrArg (fun t => TensorProduct.lid k B (LinearMap.rTensor B f t))
      (J.exchange c₀ a₀ x₀ e b y)
    simp only [hP c₀ a₀ x₀, LinearMap.rTensor_tmul, map_smul, TensorProduct.lid_tmul, hf,
      smul_eq_mul, mul_one, one_smul] at h
    exact h.symm
  refine ⟨-g (Q.loop e₀ b₀ y₀), ⟨fun c a x => by rw [neg_neg, hP], fun e b y => by
    rw [neg_neg, hQ]⟩, ?_⟩
  rintro l ⟨hl, -⟩
  have h := (hl c₀ a₀ x₀).symm.trans (hP c₀ a₀ x₀)
  have := congrArg f h
  simp only [map_smul, hf, smul_eq_mul, mul_one] at this
  rw [← this, neg_neg]

/-- Classical party (comparing is order-free) with a party whose comparing is not:
the classical party has no response, hence by `background_frozen` nothing moves it. -/
theorem classical_party_is_background (h2 : (2 : k) ≠ 0) {P : Party k A} {Q : Party k B}
    {R : Party k C} (J : Joint P Q R) (hPs : P.NoSquareZero) (hQs : Q.NoSquareZero)
    (hQr : Q.Responsive) (hP : ∀ c a x, P.loop c a x = 0) (hQ : ∃ e b y, Q.loop e b y ≠ 0) :
    ¬ P.Responsive := by
  intro hPr
  obtain ⟨l, ⟨hl, hl'⟩, -⟩ := one_constant h2 J hPs hQs hPr hQr
  obtain ⟨c, a, x, hne⟩ := P.exists_double h2 hPs hPr
  have h0 : -l • P.rsp (P.rsp c a) x = 0 := by rw [← hl, hP]
  have hl0 : -l = 0 := (smul_eq_zero.mp h0).resolve_right hne
  obtain ⟨e, b, y, hy⟩ := hQ
  exact hy (by rw [hl', hl0, zero_smul])

end OneConstant

#print axioms OneConstant.one_constant
#print axioms OneConstant.classical_party_is_background
#print axioms OneConstant.Joint.background_frozen
#print axioms OneConstant.Party.jacobi_of_constant

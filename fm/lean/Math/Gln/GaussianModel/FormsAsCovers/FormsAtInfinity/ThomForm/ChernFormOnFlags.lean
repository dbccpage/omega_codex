import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace FormsAsCovers.Infinity.Thom

open Finset Polynomial

def complete {R : Type*} [Ring R] (s t : R) : ℕ → R
  | 0 => 1
  | 1 => s
  | k + 2 => s * complete s t (k + 1) - t * complete s t k

theorem complete_eq_trace {R : Type*} [CommRing R] (a b c d : R) (m : ℕ) : complete (a + b) (a * b - c * d) m =
    ∑ k ∈ antidiagonal m, ((C c * X + C a) ^ k.1 * (C b * X + C d) ^ k.2).coeff k.2 := by
  set A := C c * X + C a with hA
  set B := C b * X + C d with hB
  let S (j m : ℕ) := ∑ k ∈ antidiagonal m, (A ^ k.1 * B ^ k.2).coeff (k.2 + j)
  have l (u v : R) (P : R[X]) (k) : ((C u * X + C v) * P).coeff (k + 1) = u * P.coeff k + v * P.coeff (k + 1) := by
    simp [add_mul, mul_assoc]
  have s (m) : S 1 (m + 1) = c * S 0 m + a * S 1 m := by
    have : (B ^ (m + 1)).coeff (m + 1 + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_lt (by omega))
    simp only [S, Nat.sum_antidiagonal_succ, pow_zero, one_mul, this, zero_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [pow_succ', mul_assoc, l]; rfl
  have t (m) : S 0 (m + 1) = a ^ (m + 1) + (b * S 0 m + d * S 1 m) := by
    simp only [S, Nat.sum_antidiagonal_succ', mul_sum, ← sum_add_distrib, add_zero]
    congr 1
    · simp [coeff_zero_eq_eval_zero, hA]
    · exact sum_congr rfl fun k _ => by rw [pow_succ', mul_left_comm, l]
  have z : S 0 0 = 1 := by simp [S]
  change _ = S 0 m
  induction m using Nat.twoStepInduction with
  | zero => exact z.symm
  | one => rw [t, z]; simp [S, complete, coeff_one]
  | more m i j => rw [complete, i, j, t (m + 1), s, t]; ring

variable {V V' R : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [CommRing R] [Algebra ℂ R]

theorem exists_nilpotent {α : Type*} (ω : α → V' →ₗ[ℂ] R) (h : ∀ u u' z, ω u z * ω u' z = 0) (S : Submodule ℂ V')
    [FiniteDimensional ℂ S] : ∃ I : Ideal R, I ^ (Module.finrank ℂ S + 1) = ⊥ ∧ ∀ u, ∀ z ∈ S, ω u z ∈ I := by
  let e := Module.finBasis ℂ S
  let J (i) : Ideal R := .span (.range fun u => ω u (e i))
  have q (i) : J i ^ 2 = ⊥ := by
    rw [sq, Ideal.span_mul_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨u', rfl⟩, rfl⟩
    exact h ..
  have p (s : Finset _) : s.sup J ^ (#s + 1) = ⊥ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s m ih =>
      rw [sup_cons, card_cons, ← Ideal.add_eq_sup, add_pow]
      refine sum_eq_zero fun k _ => ?_
      rcases le_or_gt 2 k with l | l
      · rw [pow_eq_zero_of_le l (q i)]; simp
      · rw [pow_eq_zero_of_le (show #s + 1 ≤ #s + 1 + 1 - k by omega) ih]; simp
  refine ⟨univ.sup J, by simpa using p univ, fun u z m => ?_⟩
  rw [show z = ((⟨z, m⟩ : S) : V') from rfl, ← e.sum_repr ⟨z, m⟩, Submodule.coe_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Submodule.coe_smul, map_smul]
  exact Submodule.smul_of_tower_mem _ _ (le_sup (f := J) (mem_univ i) (Ideal.subset_span ⟨u, rfl⟩))

structure IsWedge (w : V →ₗ[ℂ] V →ₗ[ℂ] R) : Prop where
  swap (u v) : w u v = -w v u
  mul (u u' v) : w u v * w u' v = 0

variable {w : V →ₗ[ℂ] V →ₗ[ℂ] R} {m : ℕ}

theorem IsWedge.rank (h : IsWedge w) {x y : Fin (m + 1) → ℂ} (i : LinearIndependent ℂ ![x, y])
    (u u' v v' : Fin (m + 1) → V) (a : ∑ i, x i • v i = 0) (b : ∑ i, y i • v i = 0) (a' : ∑ i, x i • v' i = 0)
    (b' : ∑ i, y i • v' i = 0) : complete (∑ i, w (u i) (v i) + ∑ i, w (u' i) (v' i))
      ((∑ i, w (u i) (v i)) * (∑ i, w (u' i) (v' i)) - (∑ i, w (u i) (v' i)) * ∑ i, w (u' i) (v i)) m = 0 := by
  let ω (u : V) : V × V →ₗ[ℂ] R[X] :=
    { toFun z := C (w u z.2) * X + C (w u z.1)
      map_add' _ _ := by simp; ring
      map_smul' _ _ := by simp [← smul_C] }
  let L := Fintype.linearCombination ℂ fun i => (v i, v' i)
  obtain ⟨I, z, s⟩ := exists_nilpotent ω (fun u u' z => by
    have a := congrArg C (h.mul u u' z.1)
    have b := congrArg C (h.mul u u' z.2)
    have c := congrArg C (h.mul u u' (z.1 + z.2))
    simp only [map_mul, map_add, map_zero] at a b c
    change (C _ * X + C _) * (C _ * X + C _) = 0
    linear_combination (1 - X) * a + (X ^ 2 - X) * b + X * c) (LinearMap.range L)
  have k : 2 ≤ Module.finrank ℂ (LinearMap.ker L) := by
    refine (finrank_span_eq_card i).ge.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [L, Fintype.linearCombination_apply, ← prod_mk_sum, a, b, a', b']
  have d := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at d
  have t (u : Fin (m + 1) → V) : C (∑ i, w (u i) (v' i)) * X + C (∑ i, w (u i) (v i)) ∈ I := by
    simp only [map_sum, sum_mul, ← sum_add_distrib]
    exact sum_mem fun i _ => s (u i) (v i, v' i) ⟨Pi.single i 1, by simp [L]⟩
  rw [complete_eq_trace]
  refine sum_eq_zero fun j e => ?_
  have := Ideal.mul_mem_mul (Ideal.pow_mem_pow (t u) j.1) (Ideal.pow_mem_pow (t u') j.2)
  rw [← pow_add, mem_antidiagonal.1 e, pow_eq_zero_of_le (by omega) z] at this
  rw [Ideal.mem_bot.1 this, coeff_zero]

theorem IsWedge.flags (h : IsWedge w) {p p' β β' : Fin (m + 1) → ℂ} {P P' B B' : Fin (m + 1) → V} {a c : ℂ}
    {A A' K K' θ θ' : V} {ξ η γ : R} (ha : ∑ i, β i * β' i = a) (hc : ∑ i, p' i * p i = c) (a0 : a ≠ 0) (c0 : c ≠ 0)
    (y : ∑ i, β i * p i = 0) (y' : ∑ i, p' i * β' i = 0) (hA : ∑ i, β' i • B i = A) (hA' : ∑ i, β i • B' i = A')
    (hK : ∑ i, p' i • P i = K) (hK' : ∑ i, p i • P' i = K') (hθ : ∑ i, β i • P i = θ) (hθ' : ∑ i, β' i • P' i = θ')
    (d : ∑ i, p i • B i = -θ) (d' : ∑ i, p' i • B' i = -θ')
    (hξ : ξ = a⁻¹ • ∑ i, w (B i) (B' i) - a⁻¹ ^ 2 • w A A') (hη : η = c⁻¹ • ∑ i, w (P i) (P' i) - c⁻¹ ^ 2 • w K K')
    (hγ : γ = -(a⁻¹ * c⁻¹) • (w θ θ' * (ξ + η) + (∑ i, w (B i) (P i) - w (a⁻¹ • A + c⁻¹ • K) θ) *
      (∑ i, w (B' i) (P' i) - w (a⁻¹ • A' + c⁻¹ • K') θ'))) : complete (ξ - η) (-(ξ * η) - γ) m = 0 := by
  let π (t : ℂ) (v : Fin (m + 1) → V) (i) : V :=
    t • v i - β' i • (t * a⁻¹) • ∑ j, β j • v j - p i • (t * c⁻¹) • ∑ j, p' j • v j
  have e (x : Fin (m + 1) → ℂ) (t v) : ∑ i, x i • π t v i = t • ∑ i, x i • v i -
      (∑ i, x i * β' i) • (t * a⁻¹) • ∑ j, β j • v j - (∑ i, x i * p i) • (t * c⁻¹) • ∑ j, p' j • v j := by
    rw [sum_smul, sum_smul, smul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [π]; module
  have r (t v) : ∑ i, β i • π t v i = 0 := by rw [e, ha, y]; match_scalars <;> field_simp <;> ring
  have r' (t v) : ∑ i, p' i • π t v i = 0 := by rw [e, hc, y']; match_scalars <;> field_simp <;> ring
  have i : LinearIndependent ℂ ![β, p'] := LinearIndependent.pair_iff.2 fun s t z => by
    have k (x : Fin (m + 1) → ℂ) : s * ∑ i, β i * x i + t * ∑ i, p' i * x i = 0 := by
      simpa [dotProduct, add_mul, sum_add_distrib, mul_sum, mul_assoc] using congrArg (· ⬝ᵥ x) z
    exact ⟨by simpa [ha, y', a0] using k β', by simpa [hc, y, c0] using k p⟩
  have s (u : Fin (m + 1) → V) (t v) : ∑ i, w (u i) (π t v i) = t • ∑ i, w (u i) (v i) -
      (t * a⁻¹) • w (∑ i, β' i • u i) (∑ j, β j • v j) - (t * c⁻¹) • w (∑ i, p i • u i) (∑ j, p' j • v j) := by
    simp only [π]
    generalize ∑ j, β j • v j = x, ∑ j, p' j • v j = x'
    simp only [map_sum, LinearMap.sum_apply, smul_sum, ← sum_sub_distrib, map_sub, map_smul, LinearMap.smul_apply]
    exact sum_congr rfl fun i _ => by module
  have f (u v : Fin (m + 1) → V) : ∑ i, w (u i) (v i) = -∑ i, w (v i) (u i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => h.swap ..
  have z := h.rank i B P' (π a⁻¹ B') (π c⁻¹ P) (r ..) (r' ..) (r ..) (r' ..)
  simp only [s, hA, hA', hK, hK', hθ, hθ', d, d', f P', map_neg, LinearMap.neg_apply, neg_neg, h.swap θ' θ,
    h.swap K' K, h.swap θ K, h.swap θ' A'] at z
  rw [← z, hγ, hξ, hη]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg]
  congr 1
  · ring
  · linear_combination (algebraMap ℂ R a⁻¹ * algebraMap ℂ R c⁻¹) ^ 2 * h.mul θ θ θ'

end FormsAsCovers.Infinity.Thom

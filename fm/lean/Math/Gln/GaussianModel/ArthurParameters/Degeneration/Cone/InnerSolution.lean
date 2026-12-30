import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Polynomial TensorProduct

section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B] (φ : A →ₗ[ℂ] B) {u u' : Module.End ℂ A} {v : Module.End ℂ B}

theorem map_end_pow (h : ∀ t, φ (u t) = v (φ t)) (i : ℕ) (t : A) : φ ((u ^ i) t) = (v ^ i) (φ t) := by
  induction i generalizing t <;> simp [pow_succ, *]

theorem map_end_aeval (h : ∀ t, φ (u t) = v (φ t)) (P : ℂ[X]) (t : A) : φ (aeval u P t) = aeval v P (φ t) := by
  simp [aeval_eq_sum_range, map_end_pow φ h]

theorem map_end_fixed (h : ∀ t, φ (u t) = φ t) (P : ℂ[X]) (t : A) : φ (aeval u P t) = P.eval 1 • φ t := by
  rw [map_end_aeval φ (v := 1) h, ← map_one (algebraMap ℂ (Module.End ℂ B)), aeval_algebraMap_apply]; rfl

theorem end_pow_congr (c : Commute u u') {t : A} (h : u t = u' t) (i : ℕ) : (u ^ i) t = (u' ^ i) t := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, c.pow_right, Module.End.mul_apply, h, pow_succ]; rfl

end

namespace Cone
variable {k : Type} [Field k] (T : Cone k)

def shift (g : T.B.G) (n : ℤ) : Module.End ℂ T.K := KGroup.twist ((g, n) : T.B.G × ℤ)

variable {T}

theorem shift_mul (g h : T.B.G) (m n : ℤ) : T.shift g m * T.shift h n = T.shift (g + h) (m + n) := (KGroup.twist_add ..).symm

@[simp] theorem shift_zero : T.shift 0 0 = 1 := KGroup.twist_zero

theorem shift_pow (g : T.B.G) (m : ℤ) (n : ℕ) : T.shift g m ^ n = T.shift (n • g) (n * m) := by
  induction n <;> simp [pow_succ, shift_mul, add_smul, add_mul, *]

theorem commute_shift (g h : T.B.G) (m n : ℤ) : Commute (T.shift g m) (T.shift h n) := by
  rw [commute_iff_eq, shift_mul, shift_mul, add_comm g, add_comm m]

theorem degree_shift {y} (h : y ∈ T.probes) (n : ℤ) (t : T.K) : T.degree y (T.shift 0 n t) = T.degree y t := degree_twist (T.memIdealOfMemInvariantSubvarieties h) n t

theorem exists_quotient (a : ℤ) : ∃ Q : Module.End ℂ T.K, (∀ g n, Commute (T.shift g n) Q) ∧ T.shift 0 (-a) - 1 = (T.shift 0 (-1) - 1) * Q ∧
    ∀ y ∈ T.probes, ∀ t, T.degree y (Q t) = a * T.degree y t := by
  induction a using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨Q, c, e, d⟩ := ih
    refine ⟨Q + T.shift 0 (-a), fun g n => (c g n).add_right (commute_shift ..), ?_, fun y m t => by simp [d y m, degree_shift m, add_mul]⟩
    rw [mul_add, ← e, sub_mul, shift_mul]; simp
  | pred a ih =>
    obtain ⟨Q, c, e, d⟩ := ih
    refine ⟨Q - T.shift 0 (1 + a), fun g n => (c g n).sub_right (commute_shift ..), ?_, fun y m t => by simp [d y m, degree_shift m, sub_mul]⟩
    rw [mul_sub, ← e, sub_mul, shift_mul]; simp

theorem EigenvectorSplitting.solve (x : T.EigenvectorSplitting) (α β n : ℕ) (p q : ℤ) (pos : ∀ d ∈ x.weights, β * d < q) : ∃ (P : ℂ[X]) (t : T.K), P.eval 1 = 1 ∧
    ((T.shift (-(α • T.lam)) (-p) - 1) ^ n) (aeval (T.shift 0 (-1)) P (∑ d ∈ x.weights, x.part d)) = ((T.shift (-(β • T.lam)) (-q) - 1) ^ n) t ∧
    ∀ y ∈ T.probes, T.degree y t = (∑ d ∈ x.weights, x.mass d * ((p - α * d) / (q - β * d) : ℂ) ^ n) * x.profile y := by
  let τ := T.shift 0 (-1)
  have comm g m (P : ℂ[X]) t : ((T.shift g m - 1) ^ n) (aeval τ P t) = aeval τ P (((T.shift g m - 1) ^ n) t) :=
    map_end_aeval _ (LinearMap.congr_fun (((commute_shift g 0 m (-1)).sub_left (.one_left _)).pow_left n)) P t
  have deg {y} (m : y ∈ T.probes) := map_end_fixed (T.degree y) (degree_shift m (-1))
  suffices ∀ s ⊆ x.weights, ∃ (P : ℂ[X]) (t : T.K), P.eval 1 = 1 ∧
      ((T.shift (-(α • T.lam)) (-p) - 1) ^ n) (aeval τ P (∑ d ∈ s, x.part d)) = ((T.shift (-(β • T.lam)) (-q) - 1) ^ n) t ∧
      ∀ y ∈ T.probes, T.degree y t = (∑ d ∈ s, x.mass d * ((p - α * d) / (q - β * d) : ℂ) ^ n) * x.profile y from this _ le_rfl
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨1, 0, by simp⟩
  | insert d s new ih =>
    rw [Finset.insert_subset_iff]
    intro ⟨m, l⟩
    obtain ⟨P, t, one, e, dt⟩ := ih l
    have eigen (α : ℕ) (p : ℤ) : ((T.shift (-(α • T.lam)) (-p) - 1) ^ n) (x.part d) = ((T.shift 0 (-(p - α * d)) - 1) ^ n) (x.part d) := by
      refine end_pow_congr (((commute_shift ..).sub_left (.one_left _)).sub_right (.one_right _)) (congrArg (· - x.part d) ?_) n
      have := end_pow_congr (u := T.shift T.lam d) (.one_right _) (x.twist_part d m) α
      rw [one_pow, Module.End.one_apply, shift_pow] at this
      refine (congrArg _ this.symm).trans ?_
      rw [← Module.End.mul_apply, shift_mul, neg_add_cancel, neg_add_eq_sub, ← neg_sub]
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_pos.2 (pos d m)).le
    have ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := pos d m; omega)
    obtain ⟨Q, c, eQ, dQ⟩ := exists_quotient (T := T) (p - α * d)
    let G : ℂ[X] := ∑ i ∈ .range b, X ^ i
    have eG : T.shift 0 (-(q - β * d)) - 1 = (τ - 1) * aeval τ G := by simp only [G, map_sum, aeval_X_pow, mul_geom_sum]; simp [hb, τ, shift_pow]
    have cG {u} (h : Commute τ u) : Commute (aeval τ G) u := by simpa [G] using Commute.sum_left _ _ _ fun i _ => h.pow_left i
    have cQ g m t : ((T.shift g m - 1) ^ n) ((Q ^ n) t) = (Q ^ n) (((T.shift g m - 1) ^ n) t) :=
      LinearMap.congr_fun (((c g m).sub_left (.one_left _)).pow_pow n n) t
    have c' : Commute (τ - 1) Q := (c ..).sub_left (.one_left _)
    have key : aeval τ G ^ n * ((τ - 1) * Q) ^ n = Q ^ n * ((τ - 1) * aeval τ G) ^ n := by
      have a := cG (((Commute.refl τ).sub_right (.one_right _)).mul_right (c ..))
      have b := (c'.mul_left (cG (c ..))).symm
      rw [← a.mul_pow, ← b.mul_pow, a, b, (cG (c ..)).right_comm]
    have e' : ((T.shift (-(α • T.lam)) (-p) - 1) ^ n) (aeval τ (G ^ n) (x.part d)) = ((T.shift (-(β • T.lam)) (-q) - 1) ^ n) ((Q ^ n) (x.part d)) := by
      rw [comm, cQ, eigen, eigen, eG, eQ, map_pow]
      exact LinearMap.congr_fun key _
    have val : G.eval 1 = b := by simp [G]
    refine ⟨((b : ℂ) ^ n)⁻¹ • (P * G ^ n), ((b : ℂ) ^ n)⁻¹ • (aeval τ P ((Q ^ n) (x.part d)) + aeval τ (G ^ n) t), by simp [one, val, ne], ?_, fun y h => ?_⟩
    · rw [Finset.sum_insert new, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_add, map_add, map_add, comm _ _ P, comm _ _ (G ^ n), ← e, ← e',
        ← comm, ← comm, ← Module.End.mul_apply (aeval τ P), ← Module.End.mul_apply (aeval τ (G ^ n)), ← map_mul, ← map_mul, mul_comm P]
    have dQ j t : T.degree y ((Q ^ j) t) = (p - α * d : ℂ) ^ j * T.degree y t := by induction j generalizing t <;> simp [pow_succ, dQ y h, mul_assoc, *]
    rw [map_smul, map_add, deg h, deg h, dQ, dt y h, x.degree_part d m y h, one, eval_pow, val, Finset.sum_insert new,
      show (q - β * d : ℂ) = b from mod_cast hb, div_pow]
    generalize (∑ d ∈ s, _ : ℂ) = r
    simp only [smul_eq_mul]; field_simp

theorem shift_sub_one : T.shift 0 (-1) - 1 = T.hbar * T.shift 0 (-1) := by
  change _ = (1 - T.shift 0 1) * _
  rw [sub_mul, shift_mul]; simp

variable {H : Type} [AddCommGroup H] [Module ℂ H]

variable (T) in
def pairing (y : T.stack.Point) : T.K ⊗[ℂ] H →ₗ[ℂ] H := lift (LinearMap.lsmul ℂ H ∘ₗ T.degree y)

@[simp] theorem pairing_tmul (y : T.stack.Point) (t : T.K) (f : H) : T.pairing y (t ⊗ₜ f) = T.degree y t • f := rfl

theorem shift_cancel (n : ℤ) (t : T.K) : T.shift 0 (-n) (T.shift 0 n t) = t := by rw [← Module.End.mul_apply, shift_mul]; simp

theorem Dual.eq_zero (h : T.Dual) {t : T.K ⊗[ℂ] H} (z : (T.shift 0 (-1) - 1).rTensor H t = 0) : t = 0 :=
  (injective_iff_map_eq_zero _).1 (Module.Flat.rTensor_preserves_injective_linearMap _
    (shift_sub_one (T := T) ▸ h.injective.comp (Function.LeftInverse.injective (shift_cancel _)))) t z

theorem Dual.exists_eq (h : T.Dual) {t : T.K ⊗[ℂ] H} (z : ∀ y ∈ T.probes, T.pairing y t = 0) : ∃ s, (T.shift 0 (-1) - 1).rTensor H s = t := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ H
  obtain ⟨a, rfl⟩ := eq_repr_basis_right b t
  refine sum_mem (S := ((T.shift 0 (-1) - 1).rTensor H).range) fun i m => ?_
  obtain ⟨s, e⟩ := h.detect (a i) fun y p => linearIndependent_iff'.1 b.linearIndependent a.support (fun i => T.degree y (a i))
    (by simpa only [Finsupp.sum, map_sum, pairing_tmul] using z y p) i m
  exact ⟨T.shift 0 1 s ⊗ₜ b i, by rw [LinearMap.rTensor_tmul, shift_sub_one, Module.End.mul_apply, shift_cancel, e]⟩

end Cone
end ArthurParameters.Cut

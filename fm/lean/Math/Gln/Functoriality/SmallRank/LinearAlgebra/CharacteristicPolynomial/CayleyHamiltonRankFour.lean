import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
section

namespace LocalGlobalTorsion.T.RankFourTraceIdentities

def cayleyHamiltonFour {A : Type} [CommRing A] (p q : ℕ → A) : A :=
  24 * q 4 - 24 * p 1 * q 3 + 12 * (p 1 ^ 2 - p 2) * q 2 - 4 * (p 1 ^ 3 - 3 * p 1 * p 2 + 2 * p 3) * q 1 +
    (p 1 ^ 4 - 6 * p 1 ^ 2 * p 2 + 3 * p 2 ^ 2 + 8 * p 1 * p 3 - 6 * p 4) * q 0

theorem map_cayleyHamiltonFour {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p q : ℕ → A) :
    φ (cayleyHamiltonFour p q) = cayleyHamiltonFour (fun k => φ (p k)) fun k => φ (q k) := by
  simp [cayleyHamiltonFour, map_ofNat]

theorem cayleyHamiltonFour_entry_eq_zero {A : Type} [CommRing A] (x : Matrix (Fin 4) (Fin 4) A) (i j : Fin 4) :
    cayleyHamiltonFour (fun k => (x ^ k).trace) (fun k => (x ^ k) i j) = 0 := by
  have h2 : x ^ 2 = x * x := sq x
  have h3 : x ^ 3 = x * x * x := by rw [pow_succ, h2]
  have h4 : x ^ 4 = x * x * x * x := by rw [pow_succ, h3]
  simp only [cayleyHamiltonFour, h2, h3, h4, pow_one, pow_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.one_apply, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_true, if_false] <;> ring

theorem cayleyHamiltonFour_trace_eq_zero {A : Type} [CommRing A] (x y : Matrix (Fin 4) (Fin 4) A) :
    cayleyHamiltonFour (fun k => (x ^ k).trace) (fun k => (y * x ^ k).trace) = 0 := by
  have : cayleyHamiltonFour (fun k => (x ^ k).trace) (fun k => (y * x ^ k).trace) =
      ∑ i, ∑ j, y i j * cayleyHamiltonFour (fun k => (x ^ k).trace) (fun k => (x ^ k) j i) := by
    have e : ∀ k, (y * x ^ k).trace = ∑ i, ∑ j, y i j * (x ^ k) j i := fun k => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp only [cayleyHamiltonFour, e, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp [this, cayleyHamiltonFour_entry_eq_zero]

variable {T R : Type} [CommRing T] [Ring R] [Algebra T R]

theorem pow_eqv (f : R →ₗ[T] T) {a b : R} (h : ∀ y z, f (y * a * z) = f (y * b * z)) (k : ℕ) (y : R) :
    f (y * a ^ k) = f (y * b ^ k) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mul_assoc, ih, h, pow_succ', mul_assoc]

def rankTwoCubicIdentity (f : R →ₗ[T] T) (x : R) : T := f x ^ 3 - 3 * f x * f (x * x) + 2 * f (x * x * x)

theorem cub_eq_zero_of_cayleyHamiltonFour (f f' : R →ₗ[T] T) (ε : R) (hf : ∀ y z, f (y * ε * z) = f (y * z))
    (hf' : ∀ y z, f' (y * ε * z) = 0) (h2 : f' 1 = 2) (hu : IsUnit (2 : T)) (A : Subring R) (hε : ε ∈ A)
    (hA : ∀ x ∈ A, ∀ y ∈ A, cayleyHamiltonFour (fun k => (f + f') (x ^ k)) (fun k => (f + f') (y * x ^ k)) = 0)
    (x : R) (hx : x ∈ A) : rankTwoCubicIdentity f x = 0 := by
  have key : ∀ n : ℕ, cayleyHamiltonFour (fun k => f (x ^ k) + (n : T) ^ k * 2) (fun k => (n : T) ^ k * 2) = 0 := fun n => by
    have hm : ε * x + (n : R) * (1 - ε) ∈ A :=
      add_mem (mul_mem hε hx) (mul_mem (natCast_mem A n) (sub_mem A.one_mem hε))
    have e1 : ∀ y z, f (y * (ε * x + (n : R) * (1 - ε)) * z) = f (y * x * z) := fun y z => by
      have : y * (ε * x + (n : R) * (1 - ε)) * z = y * ε * (x * z) + (y * n * z - y * n * ε * z) := by noncomm_ring
      rw [this, map_add, map_sub, hf, hf, mul_assoc y x, sub_self, add_zero]
    have e2 : ∀ y z, f' (y * (ε * x + (n : R) * (1 - ε)) * z) = f' (y * n * z) := fun y z => by
      have : y * (ε * x + (n : R) * (1 - ε)) * z = y * ε * (x * z) + (y * n * z - y * n * ε * z) := by noncomm_ring
      rw [this, map_add, map_sub, hf', hf', sub_zero, zero_add]
    have e3 : ∀ k, f' ((n : R) ^ k) = (n : T) ^ k * 2 := fun k => by
      rw [← h2, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_one, map_pow (algebraMap T R),
        map_natCast (algebraMap T R)]
    have e4 : ∀ w, f ((1 - ε) * w) = 0 := fun w => by
      have := hf 1 w
      rw [one_mul, one_mul] at this
      rw [sub_mul, map_sub, one_mul, this, sub_self]
    have e5 : ∀ w, f' ((1 - ε) * w) = f' w := fun w => by
      have := hf' 1 w
      rw [one_mul] at this
      rw [sub_mul, map_sub, one_mul, this, sub_zero]
    have h := hA _ hm _ (sub_mem A.one_mem hε)
    have p1 := fun k => pow_eqv f e1 k 1
    have p2 := fun k => pow_eqv f' e2 k 1
    simp only [one_mul] at p1 p2
    simpa only [LinearMap.add_apply, e4, e5, p1, p2, e3, zero_add] using h
  have k0 := key 0
  have k1 := key 1
  have h3 : x ^ 3 = x * x * x := by rw [pow_succ, sq]
  simp only [cayleyHamiltonFour, pow_one, h3, sq x, Nat.cast_zero, Nat.cast_one] at k0 k1
  refine (hu.pow 3).mul_right_eq_zero.1 ?_
  unfold rankTwoCubicIdentity
  linear_combination k1 - k0

def tri (f : R →ₗ[T] T) (x y z : R) : T :=
  f x * f y * f z - f x * f (y * z) - f y * f (x * z) - f z * f (x * y) + f (x * y * z) + f (y * x * z)

theorem tri_zero (f : R →ₗ[T] T) (hc : ∀ x y, f (x * y) = f (y * x)) (hu : IsUnit (6 : T)) (A : Subring R)
    (hA : ∀ x ∈ A, rankTwoCubicIdentity f x = 0) (x y z : R) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : tri f x y z = 0 := by
  have h1 := hA _ (add_mem (add_mem hx hy) hz)
  have h2 := hA _ (add_mem hx hy)
  have h3 := hA _ (add_mem hx hz)
  have h4 := hA _ (add_mem hy hz)
  have h5 := hA _ hx
  have h6 := hA _ hy
  have h7 := hA _ hz
  have c1 : f (y * z * x) = f (x * y * z) := by rw [hc, mul_assoc]
  have c2 : f (z * x * y) = f (x * y * z) := by rw [mul_assoc, hc]
  have c3 : f (x * z * y) = f (y * x * z) := by rw [hc, mul_assoc]
  have c4 : f (z * y * x) = f (y * x * z) := by rw [mul_assoc, hc]
  simp only [rankTwoCubicIdentity, add_mul, mul_add, map_add] at h1 h2 h3 h4 h5 h6 h7
  refine hu.mul_right_eq_zero.1 ?_
  unfold tri
  simp only [c1, c2, c3, c4, hc y x, hc z x, hc z y] at *
  linear_combination h1 - h2 - h3 - h4 + h5 + h6 + h7

end LocalGlobalTorsion.T.RankFourTraceIdentities
end
section

open IsLocalRing Polynomial
namespace LocalGlobalTorsion.T.RankFourTraceIdentities
variable {T S : Type} [CommRing T] [Ring S] [Algebra T S]

def PolarisedCayleyHamiltonTwo (f : S →ₗ[T] T) : Prop :=
  ∀ u v, u * v + v * u - f u • v - f v • u + (f u * f v - f (u * v)) • (1 : S) = 0

theorem corner {f : S →ₗ[T] T} (h : PolarisedCayleyHamiltonTwo f) (h2 : f 1 = 2) {e u : S} (h1 : f e = 1) (a : e * u = u) (b : u * e = u) :
    u = f u • e := by
  have := h u (1 - e)
  have e1 : f (1 - e) = 1 := by rw [map_sub, h2, h1]; norm_num
  rw [e1, mul_sub, sub_mul, mul_one, one_mul, a, b, sub_self, map_zero, mul_one, sub_zero, one_smul, smul_sub] at this
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  abel

theorem rep_of {f : S →ₗ[T] T} (h : PolarisedCayleyHamiltonTwo f) (h2 : f 1 = 2) (hc : ∀ x y, f (x * y) = f (y * x)) {e P Q : S}
    (he : e * e = e) (h1 : f e = 1) (a : e * P = P) (b : P * e = 0) (c : e * Q = 0) (d : Q * e = Q)
    (hPQ : f (P * Q) = 1) : ∃ ρ : S →* Matrix (Fin 2) (Fin 2) T, (∀ x, (ρ x).trace = f x) ∧
      ∀ x i j, ρ x i j = f (![e, P] i * x * ![e, Q] j) := by
  have e1 : f (1 - e) = 1 := by rw [map_sub, h2, h1]; norm_num
  have hQP : e + Q * P = 1 := by
    have := corner h h2 (u := Q * P) e1 (by rw [sub_mul, one_mul, ← mul_assoc, c, zero_mul, sub_zero])
      (by rw [mul_sub, mul_one, mul_assoc, b, mul_zero, sub_zero])
    rw [this, hc, hPQ, one_smul, add_sub_cancel]
  have hU : ∀ i, e * ![e, P] i = ![e, P] i := fun i => by fin_cases i <;> simpa
  have hV : ∀ i, ![e, Q] i * e = ![e, Q] i := fun i => by fin_cases i <;> simpa
  have hs : ∑ i, ![e, Q] i * ![e, P] i = 1 := by simpa [he] using hQP
  have h11 : ∀ i j, f (![e, P] i * ![e, Q] j) = (1 : Matrix (Fin 2) (Fin 2) T) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [he, b, c, h1, hPQ]
  generalize ![e, P] = U at *
  generalize ![e, Q] = V at *
  refine ⟨{ toFun := fun x => Matrix.of fun i j => f (U i * x * V j)
            map_one' := by ext i j; simp [h11]
            map_mul' := fun x y => ?_ }, fun x => ?_, fun _ _ _ => rfl⟩
  · ext i j
    have : U i * (x * y) * V j = ∑ k, (U i * x * V k) * (U k * y * V j) := by
      calc _ = U i * x * (∑ k, V k * U k) * (y * V j) := by rw [hs]; noncomm_ring
        _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp only [Matrix.of_apply, Matrix.mul_apply, this, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := corner h h2 (u := U i * x * V k) h1 (by rw [← mul_assoc, ← mul_assoc, hU]) (by rw [mul_assoc, hV])
    conv_lhs => rw [h3]
    rw [smul_mul_assoc, map_smul, ← mul_assoc, ← mul_assoc, hU, smul_eq_mul]
  · have : ∀ i, f (U i * x * V i) = f (V i * U i * x) := fun i => by rw [hc, mul_assoc]
    simp only [Matrix.trace, Matrix.diag, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, this]
    rw [← map_sum, ← Finset.sum_mul, hs, one_mul]

theorem ex_root [IsLocalRing T] [HenselianRing T (maximalIdeal T)] (a d : T) (ha : residue T a = 1)
    (hd : residue T d = 0) : ∃ β, β * β - a * β + d = 0 ∧ residue T β = 0 := by
  obtain ⟨β, h1, h2⟩ := HenselianRing.is_henselian (I := maximalIdeal T) (X ^ 2 + (C d - C a * X)) (by
      refine monic_X_pow_add ?_
      compute_degree!) 0 (by simpa using (residue_eq_zero_iff _).1 hd) (by
      have : IsUnit (Ideal.Quotient.mk (maximalIdeal T) a) := (show IsUnit (residue T a) from ha ▸ isUnit_one)
      simpa using this)
  refine ⟨β, ?_, (residue_eq_zero_iff _).2 (by simpa using h2)⟩
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_sub, eval_C, eval_mul] at h1
  linear_combination h1

theorem rep_faith [IsLocalRing T] [HenselianRing T (maximalIdeal T)] (hu : IsUnit (2 : T)) {f : S →ₗ[T] T}
    (h : PolarisedCayleyHamiltonTwo f) (h2 : f 1 = 2) (hc : ∀ x y, f (x * y) = f (y * x)) {R : Type} [Ring R] [Algebra T R]
    (ι : R →ₐ[T] S) (π : R →ₐ[T] Matrix (Fin 2) (Fin 2) (ResidueField T)) (hπ : Function.Surjective π)
    (hr : ∀ z, residue T (f (ι z)) = (π z).trace) :
    ∃ (ρ : S →* Matrix (Fin 2) (Fin 2) T), (∀ x, (ρ x).trace = f x) ∧
      (∀ z i j, residue T (ρ (ι z) i j) = π z i j) := by
  obtain ⟨x, hx⟩ := hπ !![1, 0; 0, 0]
  obtain ⟨p, hp⟩ := hπ !![0, 1; 0, 0]
  obtain ⟨q, hq⟩ := hπ !![0, 0; 1, 0]
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have ha : residue T (f (ι x)) = 1 := by rw [hr, hx]; simp
  have hd : residue T (w * (f (ι x) * f (ι x) - f (ι x * ι x))) = 0 := by
    rw [← map_mul ι, map_mul, map_sub, map_mul, ha, hr, map_mul, hx]; simp [Matrix.trace]
  obtain ⟨β, hβ, hβ0⟩ := ex_root _ _ ha hd
  have sm : ∀ (c : T) (M : Matrix (Fin 2) (Fin 2) (ResidueField T)), c • M = residue T c • M := fun c M =>
    (algebraMap_smul (ResidueField T) c M).symm
  have inv : ∀ c : T, residue T c = 1 → ∃ s, s * c = 1 ∧ residue T s = 1 := fun c hc => by
    obtain ⟨s, hs⟩ := ((residue_ne_zero_iff_isUnit c).1 (by rw [hc]; exact one_ne_zero)).exists_left_inv
    exact ⟨s, hs, by simpa [hc] using congrArg (residue T) hs⟩
  obtain ⟨s, hs, hs1⟩ := inv (f (ι x) - 2 * β) (by simp [ha, hβ0])
  let ε : R := s • (x - β • 1)
  have hε : π ε = !![1, 0; 0, 0] := by simp [ε, sm, hs1, hβ0, hx]
  have he : ι ε * ι ε = ι ε := by
    have h3 := congrArg (fun y => w • y) (h (ι x) (ι x))
    simp only [ε, map_smul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
    have h4 : ι x * ι x = f (ι x) • ι x - (w * (f (ι x) * f (ι x) - f (ι x * ι x))) • 1 := by
      rw [smul_zero] at h3
      rw [← sub_eq_zero, ← h3]
      match_scalars
      · linear_combination -hw
      · linear_combination f (ι x) * hw
      · ring
    rw [h4]
    match_scalars
    · linear_combination s * hs
    · linear_combination (-s * β) * hs - s * s * hβ
  have h1 : f (ι ε) = 1 := by
    simp only [ε, map_smul, map_sub, map_one, h2, smul_eq_mul]
    linear_combination hs
  obtain ⟨c, hc1, hc2⟩ := inv (f (ι (ε * p * (1 - ε) * ((1 - ε) * q * ε)))) (by
    rw [hr]; simp only [map_mul, map_sub, map_one, hε, hp, hq, Matrix.one_fin_two]; simp [Matrix.trace])
  obtain ⟨ρ, t1, t2⟩ := rep_of h h2 hc (P := ι (ε * p * (1 - ε))) (Q := ι (c • ((1 - ε) * q * ε))) he h1
    (by simp only [map_mul, ← mul_assoc, he])
    (by simp only [map_mul, map_sub, map_one, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero])
    (by simp only [map_smul, map_mul, map_sub, map_one, mul_smul_comm, ← mul_assoc, mul_sub, mul_one, he, sub_self,
      zero_mul, smul_zero])
    (by simp only [map_smul, map_mul, smul_mul_assoc, mul_assoc, he])
    (by rw [← map_mul, mul_smul_comm, map_smul, map_smul, smul_eq_mul, hc1])
  refine ⟨ρ, t1, fun z i j => ?_⟩
  have hP : π (ε * p * (1 - ε)) = !![0, 1; 0, 0] := by
    simp only [map_mul, map_sub, map_one, hε, hp, Matrix.one_fin_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hQ : π (c • ((1 - ε) * q * ε)) = !![0, 0; 1, 0] := by
    simp only [map_smul, sm, hc2, one_smul, map_mul, map_sub, map_one, hε, hq, Matrix.one_fin_two]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [t2]
  generalize ε * p * (1 - ε) = P at *
  generalize c • ((1 - ε) * q * ε) = Q at *
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_mul ι, hr, map_mul π, hε, hP, hQ] <;>
    simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem rep_gen [IsLocalRing T] [HenselianRing T (maximalIdeal T)] (hu : IsUnit (2 : T)) {f : S →ₗ[T] T}
    (h : ∀ x y z, tri f x y z = 0) (h2 : f 1 = 2) (hc : ∀ x y, f (x * y) = f (y * x)) {R : Type} [Ring R] [Algebra T R]
    (ι : R →ₐ[T] S) (π : R →ₐ[T] Matrix (Fin 2) (Fin 2) (ResidueField T)) (hπ : Function.Surjective π)
    (hr : ∀ z, residue T (f (ι z)) = (π z).trace) :
    ∃ (ρ : S →* Matrix (Fin 2) (Fin 2) T), (∀ x, (ρ x).trace = f x) ∧
      (∀ z i j, residue T (ρ (ι z) i j) = π z i j) ∧ ∀ x x', (∀ y, f (x * y) = f (x' * y)) → ρ x = ρ x' := by
  let c : RingCon S :=
    { r := fun a b => ∀ y, f (a * y) = f (b * y)
      iseqv := ⟨fun _ _ => rfl, fun h y => (h y).symm, fun h h' y => (h y).trans (h' y)⟩
      mul' := fun {a b a' b'} h h' y => by
        rw [mul_assoc, h, hc, mul_assoc, h', ← mul_assoc, hc, mul_assoc]
      add' := fun h h' y => by rw [add_mul, add_mul, map_add, map_add, h, h'] }
  let g : c.Quotient →ₗ[T] T :=
    { toFun := Quotient.lift f fun a b hab => by simpa using hab 1
      map_add' := by
        rintro ⟨a⟩ ⟨b⟩
        exact f.map_add a b
      map_smul' := by
        rintro t ⟨b⟩
        exact f.map_smul t b }
  let m := c.mkₐ T
  have hm : Function.Surjective m := c.mkₐ_surjective
  have hg : ∀ a, g (m a) = f a := fun _ => rfl
  have he : ∀ a b, (∀ y, f (a * y) = f (b * y)) → m a = m b := fun a b h => Quotient.sound h
  obtain ⟨ρ, t1, t2⟩ := rep_faith (f := g) hu (fun u v => by
      obtain ⟨u, rfl⟩ := hm u
      obtain ⟨v, rfl⟩ := hm v
      have := he (u * v + v * u - f u • v - f v • u + (f u * f v - f (u * v)) • (1 : S)) 0 fun y => by
        have := h u v y
        simp only [tri] at this
        simp only [add_mul, sub_mul, smul_mul_assoc, map_add, map_sub, map_smul, one_mul, zero_mul, map_zero, smul_eq_mul]
        linear_combination this
      rw [← map_mul m u v, hg, hg, hg]
      simpa only [map_add, map_sub, map_smul, map_one, map_zero, ← map_mul m] using this)
    (by rw [← map_one m, hg, h2]) (fun u v => by
      obtain ⟨u, rfl⟩ := hm u
      obtain ⟨v, rfl⟩ := hm v
      rw [← map_mul, ← map_mul, hg, hg, hc]) (m.comp ι) π hπ hr
  exact ⟨ρ.comp (m : S →* c.Quotient), fun x => t1 _, t2, fun x x' h => congrArg ρ (he _ _ h)⟩

end LocalGlobalTorsion.T.RankFourTraceIdentities
end
section

namespace LocalGlobalTorsion.T.RankFourTraceIdentities
variable {T H : Type} [CommRing T] [Group H]

theorem bil_ext {F F' : MonoidAlgebra T H → MonoidAlgebra T H → T}
    (a1 : ∀ x x' y, F (x + x') y = F x y + F x' y) (a2 : ∀ x y y', F x (y + y') = F x y + F x y')
    (s1 : ∀ (c : T) x y, F (c • x) y = c * F x y) (s2 : ∀ (c : T) x y, F x (c • y) = c * F x y)
    (a1' : ∀ x x' y, F' (x + x') y = F' x y + F' x' y) (a2' : ∀ x y y', F' x (y + y') = F' x y + F' x y')
    (s1' : ∀ (c : T) x y, F' (c • x) y = c * F' x y) (s2' : ∀ (c : T) x y, F' x (c • y) = c * F' x y)
    (h : ∀ g g', F (.of _ _ g) (.of _ _ g') = F' (.of _ _ g) (.of _ _ g')) (x y) : F x y = F' x y := by
  induction x using MonoidAlgebra.induction_on with
  | add x x' h1 h2 => rw [a1, a1', h1, h2]
  | smul c x h1 => rw [s1, s1', h1]
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | add x x' h1 h2 => rw [a2, a2', h1, h2]
    | smul c x h1 => rw [s2, s2', h1]
    | of g' => exact h g g'

theorem tau_ext (F : MonoidAlgebra T H →ₗ[T] T) (τ : H) (ζ : T)
    (h : ∀ g h, F (.of _ _ (g * (h * τ * h⁻¹))) = ζ * F (.of _ _ g)) (y z) :
    F (y * .of _ _ τ * z) = ζ * F (y * z) := by
  refine bil_ext (F := fun y z => F (y * .of _ _ τ * z)) (F' := fun y z => ζ * F (y * z))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun g g' => ?_) y z
  iterate 8
    intros
    simp only [add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_left_comm ζ]
  rw [← map_mul, ← map_mul, ← map_mul, ← h (g * g') g'⁻¹]
  congr 2
  group

theorem grp_tri (F F' : MonoidAlgebra T H →ₗ[T] T) (τ : H) (ζ c : T) (hc : c * (ζ - 1) = 1)
    (h : ∀ g h, F (.of _ _ (g * (h * τ * h⁻¹))) = ζ * F (.of _ _ g))
    (h' : ∀ g h, F' (.of _ _ (g * (h * τ * h⁻¹))) = 1 * F' (.of _ _ g)) (h2 : F 1 = 2) (hu : IsUnit (6 : T))
    (A : Subring (MonoidAlgebra T H)) (hg : ∀ g, .of _ _ g ∈ A) (hcA : c • 1 ∈ A) (h4 : (F + F') 1 = 4)
    (hA : ∀ x ∈ A, ∀ y ∈ A, (F + F') (x * y) = (F + F') (y * x) ∧
      cayleyHamiltonFour (fun k => (F + F') (x ^ k)) (fun k => (F + F') (y * x ^ k)) = 0) :
    (∀ x y, F (x * y) = F (y * x)) ∧ ∀ x y z, tri F x y z = 0 := by
  let ε : MonoidAlgebra T H := (c • 1) * (.of _ _ τ - 1)
  have hε : ε ∈ A := mul_mem hcA (sub_mem (hg τ) A.one_mem)
  have e : ∀ y z, y * ε * z = c • (y * .of _ _ τ * z - y * z) := fun y z => by
    simp only [ε, smul_mul_assoc, mul_smul_comm, one_mul, mul_sub, sub_mul, mul_one, smul_sub]
  have e1 : ∀ y z, F (y * ε * z) = F (y * z) := fun y z => by
    rw [e, map_smul, map_sub, tau_ext F τ ζ h, smul_eq_mul]
    linear_combination F (y * z) * hc
  have e2 : ∀ y z, F' (y * ε * z) = 0 := fun y z => by
    rw [e, map_smul, map_sub, tau_ext F' τ 1 h', one_mul, sub_self, smul_zero]
  have hu2 : IsUnit (2 : T) := isUnit_of_mul_isUnit_left (y := 3) (by convert hu using 1; norm_num)
  have hcm : ∀ x y, F (x * y) = F (y * x) := by
    refine bil_ext (F := fun x y => F (x * y)) (F' := fun x y => F (y * x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun g g' => ?_)
    iterate 8
      intros
      simp only [add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    have := (hA _ (hg g) _ (mul_mem (hg g') hε)).1
    rw [LinearMap.add_apply, LinearMap.add_apply, e1, e2, ← mul_assoc, ← mul_one (_ * ε), e1, e2, mul_one] at this
    simpa only [add_zero] using this
  have h5 : F' 1 = 2 := by
    rw [LinearMap.add_apply, h2] at h4
    linear_combination h4
  have h6 := tri_zero F hcm hu A (cub_eq_zero_of_cayleyHamiltonFour F F' ε e1 e2 h5 hu2 A hε fun x hx y hy => (hA x hx y hy).2)
  refine ⟨hcm, fun x y z => ?_⟩
  induction z using MonoidAlgebra.induction_on with
  | add z z' h1 h2 =>
    simp only [tri, mul_add, map_add] at *
    linear_combination h1 + h2
  | smul c z h1 =>
    simp only [tri, mul_smul_comm, map_smul, smul_eq_mul] at *
    linear_combination c * h1
  | of g =>
    refine bil_ext (F := fun x y => tri F x y (.of _ _ g)) (F' := fun _ _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun a b => h6 _ _ _ (hg a) (hg b) (hg g)) x y
    iterate 4
      intros
      simp only [tri, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      ring
    all_goals simp

end LocalGlobalTorsion.T.RankFourTraceIdentities
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped TensorProduct Classical
noncomputable section
namespace LocalGlobalTorsion.T.RankFourTraceIdentities
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def incl (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right

theorem ex_cmp (T : CompleteNoetherianLocalAlgebra E) : ∃ (B : Type) (_ : CommRing B) (u : Ol l →+* B) (v : T.R →+* B), Cmp T u v ∧
    Function.Injective v := by
  let _ : Algebra (OE E) (Ol l) := (incl E).toAlgebra
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    by_cases ha : (a : Ql l) = 0
    · exact .inr (by rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _)
    by_cases hb : (b : Ql l) = 0
    · exact .inl (by rw [show b = 0 from Subtype.ext hb]; exact dvd_zero _)
    exact (le_total _ _).imp (dvd_of_norm ha) (dvd_of_norm hb)⟩
  have hi : Function.Injective (algebraMap (OE E) (Ol l)) := fun a b h => Subtype.ext (congrArg (fun z : Ol l => (z : Ql l)) h)
  have : FaithfulSMul (OE E) (Ol l) := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : Module.Flat (OE E) (Ol l) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    infer_instance
  have : IsLocalHom (algebraMap (OE E) (Ol l)) := ⟨fun o ho => unit_iff.2 fun h =>
    (ho.map (residue (Ol l))).ne_zero (residue_eq_zero_iff_norm_lt_one₃.2 h)⟩
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := OE E) (B := Ol l)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : T.R →ₐ[OE E] Ol l ⊗[OE E] T.R).toRingHom :=
    fun a b hab => Module.FaithfullyFlat.tensorProduct_mk_injective (A := OE E) (B := Ol l) T.R (by exact hab)
  refine ⟨Ol l ⊗[OE E] T.R, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    (Algebra.TensorProduct.includeRight : T.R →ₐ[OE E] _).toRingHom, fun o => ?_, hinj⟩
  exact ((Algebra.TensorProduct.includeLeft (S := OE E) : Ol l →ₐ[OE E] Ol l ⊗[OE E] T.R).commutes o).trans
    ((Algebra.TensorProduct.includeRight : T.R →ₐ[OE E] Ol l ⊗[OE E] T.R).commutes o).symm

theorem ex_gr (T : CompleteNoetherianLocalAlgebra E) {X J : Type} (x : X → T.R) (val : J → X → Ol l) (h : SatisfiesPointRelations T x val) :
    ∃ Γ : Subring ((J → Ol l) × T.R), (∀ a, (fun j => val j a, x a) ∈ Γ) ∧
      (∀ o, (fun _ => incl E o, algebraMap _ T.R o) ∈ Γ) ∧ ∀ p ∈ Γ, p.1 = 0 → p.2 = 0 := by
  obtain ⟨B, _, u, v, huv, hv⟩ := ex_cmp T
  let F : MvPolynomial X (Ol l) →+* (J → Ol l) × B :=
    (RingHom.pi fun j => MvPolynomial.eval (val j)).prod (MvPolynomial.eval₂Hom u fun a => v (x a))
  refine ⟨F.range.comap ((RingHom.id _).prodMap v), fun a => ⟨.X a, ?_⟩, fun o => ⟨.C (incl E o), ?_⟩, ?_⟩
  · ext j <;> simp [F]
  · ext j
    · simp [F]
    · simpa [F] using (show u (incl E o) = _ from huv o)
  · rintro ⟨a, b⟩ ⟨Q, hQ⟩ rfl
    have h1 := h B u v huv Q fun j => congrFun (congrArg Prod.fst hQ) j
    exact hv ((congrArg Prod.snd hQ).symm.trans (h1.trans v.map_zero.symm))

theorem ex_sub' {O Λ T H J : Type} [CommRing O] [CommRing Λ] [CommRing T] [Group H] (i : O →+* Λ) (i' : O →+* T)
    (r : J → H →* Matrix (Fin 4) (Fin 4) Λ) (F : MonoidAlgebra T H →ₗ[T] T) (Γ : Subring ((J → Λ) × T))
    (h1 : ∀ g, (fun j => (r j g).trace, F (.of _ _ g)) ∈ Γ) (h2 : ∀ o, (fun _ => i o, i' o) ∈ Γ)
    (h3 : ∀ p ∈ Γ, p.1 = 0 → p.2 = 0) :
    ∃ A : Subring (MonoidAlgebra T H), (∀ g, .of _ _ g ∈ A) ∧ (∀ o : O, i' o • 1 ∈ A) ∧ F 1 = 4 ∧
      ∀ x ∈ A, ∀ y ∈ A, F (x * y) = F (y * x) ∧ cayleyHamiltonFour (fun k => F (x ^ k)) (fun k => F (y * x ^ k)) = 0 := by
  let Φ : O × H →* (J → Matrix (Fin 4) (Fin 4) Λ) × MonoidAlgebra T H :=
    { toFun := fun a => (fun j => i a.1 • r j a.2, i' a.1 • .of _ _ a.2)
      map_one' := Prod.ext (funext fun j => by simp) (by simp; rfl)
      map_mul' := fun a b => Prod.ext (funext fun j => by simp [smul_smul, mul_comm]) (by
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul, smul_mul_smul_comm]) }
  let L := Subring.closure (Set.range Φ)
  let θ : (J → Matrix (Fin 4) (Fin 4) Λ) × MonoidAlgebra T H →+ (J → Λ) × T :=
    { toFun := fun p => (fun j => (p.1 j).trace, F p.2)
      map_zero' := Prod.ext (funext fun j => by simp) (by simp)
      map_add' := fun a b => Prod.ext (funext fun j => by simp) (by simp) }
  have hL : ∀ p ∈ L, θ p ∈ Γ := fun p hp => by
    rw [Subring.mem_closure_iff, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at hp
    refine ((AddSubgroup.closure_le (Γ.toAddSubgroup.comap θ)).2 ?_) hp
    rintro _ ⟨⟨o, g⟩, rfl⟩
    have := mul_mem (h2 o) (h1 g)
    refine (congrArg (· ∈ Γ) (Prod.ext (funext fun j => ?_) ?_)).mp this
    · exact (Matrix.trace_smul (i o) (r j g)).symm
    · exact (F.map_smul (i' o) _).symm
  refine ⟨L.map (RingHom.snd _ _), fun g => ⟨Φ (1, g), Subring.subset_closure ⟨_, rfl⟩, by simp [Φ]⟩,
    fun o => ⟨Φ (o, 1), Subring.subset_closure ⟨_, rfl⟩, rfl⟩, ?_, ?_⟩
  · exact sub_eq_zero.1 (h3 _ (sub_mem (hL 1 L.one_mem) (natCast_mem Γ 4)) (funext fun j => by simp [θ]))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    constructor
    · exact sub_eq_zero.1 (h3 _ (sub_mem (hL _ (mul_mem hx hy)) (hL _ (mul_mem hy hx))) (funext fun j =>
        sub_eq_zero.2 (Matrix.trace_mul_comm (x.1 j) (y.1 j))))
    · let p : ℕ → Γ := fun k => ⟨_, hL _ (pow_mem hx k)⟩
      let q : ℕ → Γ := fun k => ⟨_, hL _ (mul_mem hy (pow_mem hx k))⟩
      refine (map_cayleyHamiltonFour ((RingHom.snd _ _).comp Γ.subtype) p q).symm.trans
        (h3 _ (cayleyHamiltonFour p q).2 (funext fun j => ?_))
      exact (map_cayleyHamiltonFour ((Pi.evalRingHom _ j).comp ((RingHom.fst _ _).comp Γ.subtype)) p q).trans
        (cayleyHamiltonFour_trace_eq_zero (x.1 j) (y.1 j))

theorem ex_sub (T : CompleteNoetherianLocalAlgebra E) (H : Subgroup G) {J : Type} (t : G → T.R) (r : J → Rep 4 (Ol l)) (val) (x : Empty → T.R)
    (h : Fam H T 4 x t r val) (F : MonoidAlgebra T.R H →ₗ[T.R] T.R) (hF : ∀ g : H, F (.of _ _ g) = t g) :
    ∃ A : Subring (MonoidAlgebra T.R H), (∀ g, .of _ _ g ∈ A) ∧ (∀ o : OE E, algebraMap _ T.R o • 1 ∈ A) ∧ F 1 = 4 ∧
      ∀ x ∈ A, ∀ y ∈ A, F (x * y) = F (y * x) ∧ cayleyHamiltonFour (fun k => F (x ^ k)) (fun k => F (y * x ^ k)) = 0 := by
  obtain ⟨Γ, h1, h2, h3⟩ := ex_gr T _ _ h.clo
  exact ex_sub' (incl E) (algebraMap _ T.R) (fun j => (Units.coeHom _).comp
    (MonoidHom.mk' (fun g : H => r j g) fun a b => (h.rep j).1 _ a.2 _ b.2)) F Γ
    (fun g => by rw [hF]; exact h1 (.inr g)) h2 h3

end LocalGlobalTorsion.T.RankFourTraceIdentities
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
open scoped Classical
noncomputable section
namespace LocalGlobalTorsion.T
namespace RankFourTraceIdentities
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem unit_nat {n : ℕ} (h : ¬ l ∣ n) : IsUnit (n : OE E) := unit_iff.2 fun h1 => h (by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h2 := residue_eq_zero_iff_norm_lt_one₃.2 h1
  rwa [map_natCast, CharP.cast_eq_zero_iff _ l] at h2)

theorem unit_root {ζ : OE E} {N : ℕ} (h : IsPrimitiveRoot ζ N) (h1 : 1 < N) (h2 : ¬ l ∣ N) : IsUnit (ζ - 1) := by
  by_contra hn
  have h3 : residue _ ζ = 1 := by
    rw [← sub_eq_zero, ← map_one (residue (OE E)), ← map_sub, residue_eq_zero_iff]
    exact hn
  have h4 := congrArg (residue _) (h.geom_sum_eq_zero h1)
  simp only [map_sum, map_pow, h3, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at h4
  exact ((unit_nat h2).map (residue (OE E))).ne_zero (by rw [map_natCast, h4])

theorem ex_lin {T H : Type} [CommRing T] [Group H] (f : H → T) :
    ∃ F : MonoidAlgebra T H →ₗ[T] T, ∀ g, F (.of _ _ g) = f g :=
  ⟨(MonoidAlgebra.basis H T).constr T f, fun g => (MonoidAlgebra.basis H T).constr_basis T f g⟩

end RankFourTraceIdentities
open RankFourTraceIdentities

theorem splitting_statement_holds : Spl := by
  intro l _ E k T t f f' J r τ ζ N H₀ ρb ⟨_, fd, _, hl⟩ hF ht hτ hζ hN hlN ⟨K, fK, hK⟩ h2 hff hH hO hI hres
  obtain ⟨F, eF⟩ := ex_lin fun g : Gal k => f g
  obtain ⟨F', eF'⟩ := ex_lin fun g : Gal k => f' g
  obtain ⟨A, a1, a2, a3, a4⟩ := ex_sub T (Gal k) t r _ _ hF (F + F') fun g => by
    rw [LinearMap.add_apply, eF, eF', ht g g.2]
  obtain ⟨c, hc⟩ := (unit_root hζ hN hlN).exists_left_inv
  have h6 : IsUnit (6 : T.R) := by
    have : ¬ l ∣ 6 := fun h => by
      have h1 := Nat.le_of_dvd (by norm_num) h
      have h2 : l.Prime := Fact.out
      interval_cases l
      · omega
      · norm_num at h2
    simpa [map_ofNat] using (unit_nat (E := E) this).map (algebraMap _ T.R)
  have hu2 : IsUnit (2 : T.R) := isUnit_of_mul_isUnit_left (y := 3) (by convert h6 using 1; norm_num)
  have F1 : F 1 = 2 := (eF 1).trans h2
  obtain ⟨c1, c2⟩ := grp_tri F F' ⟨τ, hτ⟩ (algebraMap _ _ ζ) (algebraMap _ _ c)
    (by simpa using congrArg (algebraMap _ T.R) hc)
    (fun g h => by rw [eF, eF]; exact (hff g g.2 h h.2).1)
    (fun g h => by rw [eF', eF', one_mul]; exact (hff g g.2 h h.2).2) F1 h6 A a1 (a2 c) a3 a4
  obtain ⟨σ, hσ⟩ := ex_rho T hO
  have hsp := span_rho T two_pos hO hI σ hσ
  let π := MonoidAlgebra.lift T.R (Matrix (Fin 2) (Fin 2) (ResidueField T.R)) H₀ ((Units.coeHom _).comp σ)
  let ι := MonoidAlgebra.lift T.R (MonoidAlgebra T.R (Gal k)) H₀
    ((MonoidAlgebra.of T.R (Gal k)).comp (Subgroup.inclusion hH))
  have eπ : ∀ g, π (.of _ _ g) = (σ g).val := fun g => MonoidAlgebra.lift_of _ g
  have eι : ∀ g : H₀, ι (.of _ _ g) = .of _ _ ⟨g, hH g.2⟩ := fun g => MonoidAlgebra.lift_of _ g
  have sm : ∀ (c : T.R) (M : Matrix (Fin 2) (Fin 2) (ResidueField T.R)), c • M = residue T.R c • M := fun c M =>
    (algebraMap_smul (ResidueField T.R) c M).symm
  have hπ : Function.Surjective π := fun M => by
    have hM : M ∈ Submodule.span (ResidueField T.R) (Set.range fun g => (σ g).val) := hsp ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨_, eπ g⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨c • a, by rw [map_smul, sm]⟩
  have := T.complete
  obtain ⟨ρ, r1, r2, r3⟩ := rep_gen hu2 c2 F1 c1 ι π hπ fun z => by
    induction z using MonoidAlgebra.induction_on with
    | add x y h1 h2 => simp only [map_add, h1, h2, Matrix.trace_add]
    | smul c x h1 => simp only [map_smul, sm, Matrix.trace_smul, smul_eq_mul, map_mul, h1]
    | of g =>
      obtain ⟨o, o1, o2⟩ := hres g g.2
      refine kap_inj T ?_
      rw [eι, eF, eπ, kap_res, (residueMap_eq_iff_sub_mem_maximalIdeal T).2 o1, o2, ← hσ g]
      exact (AddMonoidHom.map_trace (kap T).toAddMonoidHom _).symm
  let R : Gal k →* GL (Fin 2) T.R := (ρ.comp (MonoidAlgebra.of T.R (Gal k))).toHomUnits
  let ρ' : Rep 2 T.R := fun g => if h : g ∈ Gal k then R ⟨g, h⟩ else 1
  have e : ∀ g (h : g ∈ Gal k), (ρ' g).val = ρ (.of _ _ ⟨g, h⟩) := fun g h => by
    simp only [ρ', dif_pos h]
    rfl
  have hom : IsHom (Gal k) ρ' := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, e _ ha, e _ hb, e _ (mul_mem ha hb), ← map_mul, ← map_mul]
    rfl)
  have cont : Cont (Gal k) (maximalIdeal T.R) ρ' := fun n => by
    refine ⟨Gal K, (isOpen_Gal K).mem_nhds (Gal K).one_mem, fun g hg hg' i j => ?_⟩
    have : ρ (.of _ _ ⟨g, hg'⟩) = ρ 1 := r3 _ _ fun y => by
      rw [c1, one_mul]
      induction y using MonoidAlgebra.induction_on with
      | add x y h1 h2 => simp only [add_mul, map_add, h1, h2]
      | smul c x h1 => simp only [smul_mul_assoc, map_smul, h1]
      | of a =>
        rw [← map_mul, eF, eF]
        exact hK a a.2 g hg' hg
    rw [e g hg', this, map_one, sub_self]
    exact zero_mem _
  refine ⟨ρ', hom, cont, ⟨fun a ha b hb => hom a (hH ha) b (hH hb), fun n => ?_, fun g hg i j => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨U, hU, h⟩ := cont n
    exact ⟨U, hU, fun g hg hg' => h g hg (hH hg')⟩
  · obtain ⟨o, ho⟩ := T.res ((ρ' g).val i j)
    refine ⟨o, ho, ?_⟩
    have h1 := r2 (.of _ _ ⟨g, hg⟩) i j
    rw [eι, eπ, ← e] at h1
    rw [← (residueMap_eq_iff_sub_mem_maximalIdeal T).2 ho, ← kap_res, h1]
    exact congrArg (fun u : GL (Fin 2) (kl l) => u.val i j) (hσ ⟨g, hg⟩)
  · rw [e g hg, r1, eF]

end LocalGlobalTorsion.T
end
end

import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

theorem ratfunc_ext {k L : Type} [Field k] [Field L] (f g : RatFunc k →+* L)
    (hC : ∀ x, f (RatFunc.C x) = g (RatFunc.C x)) (hX : f RatFunc.X = g RatFunc.X) : f = g := by
  have h : f.comp (algebraMap k[X] (RatFunc k)) = g.comp (algebraMap k[X] (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro a; simpa [RatFunc.algebraMap_C] using hC a
    · simpa [RatFunc.algebraMap_X] using hX
  exact IsLocalization.ringHom_ext (nonZeroDivisors k[X]) h

theorem map_algebraMap_ratFunc_eq_self_of_fixes_X {k O : Type} [Field k] [Field O] [Algebra (RatFunc k) O] (σ : O →+* O)
    (hC : ∀ x, σ (algebraMap (RatFunc k) O (RatFunc.C x)) = algebraMap (RatFunc k) O (RatFunc.C x))
    (hX : σ (algebraMap (RatFunc k) O RatFunc.X) = algebraMap (RatFunc k) O RatFunc.X)
    (r : RatFunc k) : σ (algebraMap (RatFunc k) O r) = algebraMap (RatFunc k) O r := by
  have := ratfunc_ext (σ.comp (algebraMap (RatFunc k) O)) (algebraMap (RatFunc k) O) hC hX
  exact congrArg (fun φ : RatFunc k →+* O => φ r) this

theorem algebraMap_ratFunc_C_mem_kO {p : ℕ} [Fact p.Prime] {k O : Type} [Field k] [Finite k] [CharP k p] [Field O]
    [Algebra (RatFunc k) O] (x : k) : algebraMap (RatFunc k) O (RatFunc.C x) ∈ kO O p := by
  have := Fintype.ofFinite k
  obtain ⟨m, hp, hcard⟩ := FiniteField.card k p
  refine ⟨m, m.pos, ?_⟩
  rw [← map_pow, ← map_pow, ← hcard, FiniteField.pow_card]

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₄ {R : Type} [Monoid R] {x : R} {p n : ℕ} (h : x ^ (p ^ n) = x) :
    ∀ j, x ^ (p ^ (n * j)) = x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem ratFunc_X_pow_inj {F0 : Type} [Field F0] {a b : ℕ}
    (h : (RatFunc.X : RatFunc F0) ^ a = RatFunc.X ^ b) : a = b := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_pow] at h
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective F0 h)
  simpa using h2

theorem eval2_ratFunc_X_ne_zero_of_pow_pow_eq_self {p : ℕ} [hp : Fact p.Prime] {F0 A Om : Type} [Field F0] [CharP F0 p] [Field A]
    [Field Om] [Algebra (RatFunc F0) Om] (e : A →+* Om)
    (he : ∀ x, ∃ n, 1 ≤ n ∧ e x ^ (p ^ n) = e x)
    (P : A[X]) (hP : P ≠ 0) : P.eval₂ e (algebraMap (RatFunc F0) Om RatFunc.X) ≠ 0 := by
  haveI : CharP (RatFunc F0) p :=
    charP_of_injective_algebraMap (algebraMap F0 (RatFunc F0)).injective p
  haveI : CharP Om p := charP_of_injective_algebraMap (algebraMap (RatFunc F0) Om).injective p
  choose nn hn1 hnx using he
  set Q := P.map e with hQ
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).2 hP
  set N := ∏ i ∈ P.support, nn (P.coeff i) with hN
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by have := hn1 (P.coeff i); omega
  have hcoef : ∀ i, Q.coeff i ^ (p ^ N) = Q.coeff i := by
    intro i
    rw [hQ, Polynomial.coeff_map]
    by_cases hi : i ∈ P.support
    · obtain ⟨j, hj⟩ : nn (P.coeff i) ∣ N := Finset.dvd_prod_of_mem _ hi
      rw [hj]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self₄ (hnx _) j
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  set fr := iterateFrobenius Om p N with hfr
  have hmap : Q.map fr = Q := by
    ext i; rw [Polynomial.coeff_map, hfr, iterateFrobenius_def, hcoef]
  intro h0
  set z := algebraMap (RatFunc F0) Om RatFunc.X with hz
  have h1 : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact h0
  have hroot : ∀ j, Q.eval (z ^ (p ^ (N * j))) = 0 := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      have : z ^ (p ^ (N * (j + 1))) = fr (z ^ (p ^ (N * j))) := by
        rw [hfr, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.mul_succ]
      rw [this, ← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, ih, map_zero]
  have hinj : Function.Injective fun j : ℕ => z ^ (p ^ (N * j)) := by
    intro a b hab
    simp only [hz, ← map_pow] at hab
    have := ratFunc_X_pow_inj ((algebraMap (RatFunc F0) Om).injective hab)
    have h2 := Nat.pow_right_injective hp.out.two_le this
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  apply hQ0
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact Set.infinite_of_injective_forall_mem hinj fun j => hroot j



section kO
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [Field O] [CharP O p]

theorem add_mem_kO {x y : O} (hx : x ∈ kO O p) (hy : y ∈ kO O p) : x + y ∈ kO O p := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [add_pow_char_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₄ hx m, mul_comm, pow_pow_mul_eq_self_of_pow_pow_eq_self₄ hy n]

theorem mul_mem_kO {x y : O} (hx : x ∈ kO O p) (hy : y ∈ kO O p) : x * y ∈ kO O p := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, pow_pow_mul_eq_self_of_pow_pow_eq_self₄ hx m, mul_comm n m, pow_pow_mul_eq_self_of_pow_pow_eq_self₄ hy n]

theorem one_mem_kO : (1 : O) ∈ kO O p := ⟨1, le_rfl, one_pow _⟩

theorem zero_mem_kO : (0 : O) ∈ kO O p :=
  ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩

theorem exists_ringHom_inverse_of_constantsRingBijection {kk : Type} [Field kk] (ep : O → AlgebraicClosure kk) (h : IsConstantsRingBijection p kk O ep) :
    ∃ e : AlgebraicClosure kk →+* O, (∀ u, e u ∈ kO O p) ∧ (∀ u, ep (e u) = u) ∧
      (∀ x ∈ kO O p, e (ep x) = x) := by
  obtain ⟨hb, h1, hr⟩ := h
  set g := Function.invFunOn ep (kO O p) with hgdef
  have hg1 : ∀ u, g u ∈ kO O p := fun u => Function.invFunOn_mem (hb.surjOn (Set.mem_univ u))
  have hg2 : ∀ u, ep (g u) = u := fun u => Function.invFunOn_eq (hb.surjOn (Set.mem_univ u))
  have hg3 : ∀ x ∈ kO O p, g (ep x) = x := fun x hx => hb.injOn (hg1 _) hx (hg2 _)
  have h0 : ep 0 = 0 := by
    have := (hr 0 zero_mem_kO 0 zero_mem_kO).1
    rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    hg1, hg2, hg3⟩
  · simpa [h1] using hg3 1 one_mem_kO
  · intro u v
    refine hb.injOn (hg1 _) (mul_mem_kO (hg1 u) (hg1 v)) ?_
    rw [hg2, (hr _ (hg1 u) _ (hg1 v)).2, hg2, hg2]
  · simpa [h0] using hg3 0 zero_mem_kO
  · intro u v
    refine hb.injOn (hg1 _) (add_mem_kO (hg1 u) (hg1 v)) ?_
    rw [hg2, (hr _ (hg1 u) _ (hg1 v)).1, hg2, hg2]

end kO



theorem exists_ratFunc_ringHom_of_eval2_ne_zero {A Om : Type} [Field A] [Field Om] (e : A →+* Om) (z : Om)
    (ht : ∀ P : A[X], P ≠ 0 → P.eval₂ e z ≠ 0) :
    ∃ j : RatFunc A →+* Om, (∀ u, j (RatFunc.C u) = e u) ∧ j RatFunc.X = z := by
  refine ⟨RatFunc.liftRingHom (Polynomial.eval₂RingHom e z) ?_, ?_, ?_⟩
  · intro P hP
    rw [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_of_ne_zero (ht P (nonZeroDivisors.ne_zero hP))
  · intro u; simp
  · simp

theorem exists_ratFunc_ringHom_comp_eq_algebraMap {k A O : Type} [Field k] [Field A] [Field O] [Algebra (RatFunc k) O]
    (φ : k →+* A) (j : RatFunc A →+* O)
    (hjC : ∀ x, j (RatFunc.C (φ x)) = algebraMap (RatFunc k) O (RatFunc.C x))
    (hjX : j RatFunc.X = algebraMap (RatFunc k) O RatFunc.X) :
    ∃ la : RatFunc k →+* RatFunc A, j.comp la = algebraMap (RatFunc k) O := by
  set φ' : k[X] →+* RatFunc A := Polynomial.eval₂RingHom (RatFunc.C.comp φ) RatFunc.X with hφ'
  have hcomp : j.comp φ' = (algebraMap (RatFunc k) O).comp (algebraMap k[X] (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [hφ', hjC, RatFunc.algebraMap_C]
    · simp [hφ', hjX, RatFunc.algebraMap_X]
  have hne : ∀ P : k[X], P ≠ 0 → φ' P ≠ 0 := by
    intro P hP h0
    have := congrArg j h0
    rw [map_zero, ← RingHom.comp_apply, hcomp, RingHom.comp_apply] at this
    exact hP ((RatFunc.algebraMap_injective k) ((algebraMap (RatFunc k) O).injective
      (by rw [this, map_zero, map_zero])))
  refine ⟨RatFunc.liftRingHom φ' ?_, ?_⟩
  · intro P hP
    rw [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_of_ne_zero (hne P (nonZeroDivisors.ne_zero hP))
  · apply ratfunc_ext
    · intro x; simp [hφ', hjC]
    · simp [hφ', hjX]

theorem exists_eval2_eq_zero_of_comp_eq_algebraMap {K0 K1 O : Type} [Field K0] [Field K1] [Field O] [Algebra K1 O]
    [Algebra.IsAlgebraic K1 O] (j : K0 →+* O) (la : K1 →+* K0)
    (h : j.comp la = algebraMap K1 O) (x : O) :
    ∃ P : K0[X], P ≠ 0 ∧ P.eval₂ j x = 0 := by
  obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K1) x
  refine ⟨P.map la, (Polynomial.map_ne_zero_iff la.injective).2 hP0, ?_⟩
  rw [Polynomial.eval₂_map, h]
  exact hPx


theorem exists_ringEquiv_compatible_of_algebraic {K0 O1 O2 : Type} [Field K0] [Field O1] [Field O2] [IsAlgClosed O1]
    [IsAlgClosed O2] (j1 : K0 →+* O1) (j2 : K0 →+* O2)
    (h1 : ∀ x : O1, ∃ P : K0[X], P ≠ 0 ∧ P.eval₂ j1 x = 0)
    (h2 : ∀ x : O2, ∃ P : K0[X], P ≠ 0 ∧ P.eval₂ j2 x = 0) :
    ∃ ψ : O1 ≃+* O2, ∀ r, ψ (j1 r) = j2 r := by
  letI : Algebra K0 O1 := j1.toAlgebra
  letI : Algebra K0 O2 := j2.toAlgebra
  haveI : IsAlgClosure K0 O1 := ⟨inferInstance, ⟨fun x => by
    obtain ⟨P, hP, hx⟩ := h1 x
    exact ⟨P, hP, by rw [Polynomial.aeval_def]; exact hx⟩⟩⟩
  haveI : IsAlgClosure K0 O2 := ⟨inferInstance, ⟨fun x => by
    obtain ⟨P, hP, hx⟩ := h2 x
    exact ⟨P, hP, by rw [Polynomial.aeval_def]; exact hx⟩⟩⟩
  refine ⟨(IsAlgClosure.equiv K0 O1 O2).toRingEquiv, fun r => ?_⟩
  exact (IsAlgClosure.equiv K0 O1 O2).commutes r

end LFunctionModPrime
end G
end PadicSections

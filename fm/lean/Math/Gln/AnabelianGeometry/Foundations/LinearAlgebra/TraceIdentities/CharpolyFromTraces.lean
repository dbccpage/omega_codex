import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.TraceStatements
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceIdentities.NewtonIdentities

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

theorem oneAlgRec {l : ℕ} [Fact l.Prime] (s : ℕ → ZMod l) (A B : (ZMod l)[X])
    (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) (hA : A.natDegree < l) (hB : B.natDegree < l)
    (hrA : ∀ n : ℕ, 1 ≤ n → (n : ZMod l) * A.coeff n = ∑ m ∈ Finset.Icc 1 n, s m * A.coeff (n - m))
    (hrB : ∀ n : ℕ, 1 ≤ n → (n : ZMod l) * B.coeff n = ∑ m ∈ Finset.Icc 1 n, s m * B.coeff (n - m)) :
    A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hA0, hB0]
    by_cases hnl : l ≤ n
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    have hn0 : (n : ZMod l) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd hn h) hnl
    apply mul_left_cancel₀ hn0
    rw [hrA n hn, hrB n hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := (Finset.mem_Icc.1 hm).1
    rw [ih (n - m) (by omega)]

theorem oneAlgReflect {R : Type} [Semiring R] (N : ℕ) (f : R[X]) : reflect N (reflect N f) = f := by
  ext i
  simp

theorem oneAlgRevRev {R : Type} [Semiring R] (f : R[X]) (hf : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have ht : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr hf)
  have hd : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  have hd' : (reflect f.natDegree f).natDegree = f.natDegree := hd
  unfold reverse
  rw [hd']
  exact oneAlgReflect _ _

theorem charpoly_dvd_X_pow_sub_one_pow {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (N : ℕ) (hN : A ^ N = 1) :
    A.charpoly ∣ (X ^ N - 1) ^ Fintype.card n := by
  set K := AlgebraicClosure F
  set φ := algebraMap F K
  rw [← Polynomial.map_dvd_map φ φ.injective (Matrix.charpoly_monic A), ← Matrix.charpoly_map,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  set A' := A.map φ
  have hA' : A' ^ N = 1 := by
    rw [show A' = φ.mapMatrix A from rfl, ← map_pow, hN, map_one]
  have hs : A'.charpoly.Splits := IsAlgClosed.splits _
  rw [hs.eq_prod_roots_of_monic (Matrix.charpoly_monic A')]
  have hcard : A'.charpoly.roots.card = Fintype.card n := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  rw [← hcard, ← Multiset.prod_replicate, ← Multiset.map_const']
  apply Multiset.prod_dvd_prod_of_dvd
  intro μ hμ
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : Fintype.card n = 0 := Fintype.card_eq_zero
    rw [h0, Multiset.card_eq_zero] at hcard
    rw [hcard] at hμ
    simp at hμ
  have h1 : μ ∈ spectrum K A' := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (mem_roots (Matrix.charpoly_monic A').ne_zero).1 hμ
  have := hne
  have h2 := spectrum.pow_mem_pow A' N h1
  rw [hA', spectrum.one_eq] at h2
  exact h2

theorem oneAlgToMatPow {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) (f : Module.End R V) (m : ℕ) :
    LinearMap.toMatrix b b (f ^ m) = (LinearMap.toMatrix b b f) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearMap.toMatrix_id]
  | succ m ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]

theorem oneAlgBlocksPow {R : Type} [CommRing R] {a c : Type} [Fintype a] [Fintype c]
    [DecidableEq a] [DecidableEq c] (A : Matrix a a R) (D : Matrix c c R) (m : ℕ) :
    (Matrix.fromBlocks A 0 0 D) ^ m = Matrix.fromBlocks (A ^ m) 0 0 (D ^ m) := by
  induction m with
  | zero => simp [Matrix.fromBlocks_one]
  | succ m ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem oneAlgTrBlocks {R : Type} [CommRing R] {a c : Type} [Fintype a] [Fintype c]
    (A : Matrix a a R) (D : Matrix c c R) :
    Matrix.trace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem alg_holds : NewtonPowerSumRecurrence := by
  intro l _ M W _ _ _ _ _ _ T Ps N hN hPsN P hP0 hPl hdim hrec
  classical
  set bM := Module.finBasis (ZMod l) M
  set bW := Module.finBasis (ZMod l) W
  set AM := LinearMap.toMatrix bM bM T
  set AW := LinearMap.toMatrix bW bW Ps
  set C := Matrix.fromBlocks AM 0 0 AW with hC
  have hCrev : C.charpolyRev = AM.charpolyRev * AW.charpolyRev := by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, hC,
      Matrix.charpoly_fromBlocks_zero₁₂, reverse_mul_of_domain]
  have htrC : ∀ m, Matrix.trace (C ^ m) = LinearMap.trace (ZMod l) M (T ^ m) +
      LinearMap.trace (ZMod l) W (Ps ^ m) := by
    intro m
    rw [hC, oneAlgBlocksPow, oneAlgTrBlocks, LinearMap.trace_eq_matrix_trace _ bM,
      LinearMap.trace_eq_matrix_trace _ bW, oneAlgToMatPow, oneAlgToMatPow]
  have hrecC : ∀ k : ℕ, 1 ≤ k → (k : ZMod l) * C.charpolyRev.coeff k = ∑ m ∈ Finset.Icc 1 k,
      -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m)) *
        C.charpolyRev.coeff (k - m) := by
    intro k hk
    rw [oneAlgNewton C k hk]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [htrC]
  have hC0 : C.charpolyRev.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  have hCl : C.charpolyRev.natDegree < l := by
    rw [← Matrix.reverse_charpoly]
    refine (reverse_natDegree_le _).trans_lt ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hdim
  have hPC : P = C.charpolyRev := oneAlgRec _ P _ hP0 hC0 hPl hCl hrec hrecC
  refine ⟨Module.finrank (ZMod l) M, bM, AW.charpolyRev, by rw [hPC, hCrev], ?_⟩
  have hAWN : AW ^ N = 1 := by
    rw [← oneAlgToMatPow, hPsN, Module.End.one_eq_id, LinearMap.toMatrix_id]
  have hdet : AW.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hAWN
    rw [Matrix.det_pow, h, zero_pow (by omega), Matrix.det_one] at this
    exact zero_ne_one this
  have hχ0 : AW.charpoly.coeff 0 ≠ 0 := by
    intro h
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero]
  rw [← Matrix.reverse_charpoly, oneAlgRevRev _ hχ0]
  refine (charpoly_dvd_X_pow_sub_one_pow AW N hAWN).trans (pow_dvd_pow _ ?_)
  have hne : ∀ Z : Matrix (Fin (Module.finrank (ZMod l) M)) (Fin (Module.finrank (ZMod l) M)) (ZMod l),
      Z.charpolyRev ≠ 0 := by
    intro Z hZ
    have := congrArg (fun p => p.coeff 0) hZ
    simp only [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, eval_zero] at this
    exact one_ne_zero this
  have hne2 : AW.charpolyRev ≠ 0 := by
    intro hZ
    have := congrArg (fun p => p.coeff 0) hZ
    simp only [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, eval_zero] at this
    exact one_ne_zero this
  rw [hPC, hCrev, natDegree_mul (hne _) hne2, ← Matrix.reverse_charpoly AW, reverse_natDegree,
    natTrailingDegree_eq_zero.2 (Or.inr hχ0), Nat.sub_zero, Matrix.charpoly_natDegree_eq_dim]
  omega

end LFunctionModPrime
end G
end PadicSections

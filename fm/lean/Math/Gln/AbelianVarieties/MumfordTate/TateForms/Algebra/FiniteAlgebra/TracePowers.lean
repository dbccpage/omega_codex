import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.FiniteAlgebra.Defs
open Matrix
noncomputable section
namespace MumfordTateTateForms.LU

theorem fFrTrPow {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (M : Matrix n n R) : trace (M ^ p) = trace M ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  cases isEmpty_or_nonempty n
  · simp [Matrix.trace, zero_pow hp.ne']
  haveI : ExpChar R p := ExpChar.prime Fact.out
  have key : Polynomial.expand R p (M ^ p).charpoly = M.charpoly ^ p := by
    unfold charpoly
    rw [AlgHom.map_det, ← coe_detMonoidHom,
      ← (detMonoidHom : Matrix n n (Polynomial R) →* Polynomial R).map_pow]
    apply congr_arg det
    refine matPolyEquiv.injective ?_
    rw [map_pow, matPolyEquiv_charmatrix, sub_pow_char_of_commute, ← Polynomial.C_pow]
    · exact (id (matPolyEquiv_eq_X_pow_sub_C p M) :)
    · exact (Polynomial.C M).commute_X
  have h2 : (M ^ p).charpoly = M.charpoly.map (frobenius R p) := by
    apply Polynomial.expand_injective hp
    rw [key, ← Polynomial.map_frobenius_expand p, Polynomial.map_expand]
  rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h2, Polynomial.coeff_map]
  generalize M.charpoly.coeff _ = c
  have h3 := (frobenius R p).map_neg c
  simp only [frobenius_def] at h3
  exact h3.symm

theorem trace_pow_char_pow {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (p K : ℕ) [Fact p.Prime]
    [CharP R p] (M : Matrix n n R) : trace (M ^ p ^ K) = trace M ^ p ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [pow_succ, pow_mul, fFrTrPow, ih, ← pow_mul]

theorem fFrSumPow {M ι : Type} [Ring M] (p K : ℕ) [Fact p.Prime] [CharP M p] (s : Finset ι)
    (f : ι → M) (h : ∀ i j, Commute (f i) (f j)) :
    (∑ i ∈ s, f i) ^ p ^ K = ∑ i ∈ s, f i ^ p ^ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero K (Fact.out : p.Prime).ne_zero)]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      add_pow_char_pow_of_commute p K (Commute.sum_right _ _ _ fun i _ => h j i), ih]

section
variable {R β : Type} [CommRing R] [Fintype β] [DecidableEq β] {a : Option β → Matrix β β R}

def elementOfCoordinates₂ (a : Option β → Matrix β β R) (u : β → R) : Matrix β β R := ∑ x, u x • a (some x)

theorem mul_elementOfCoordinates (hA : FAlg a) (c : Option β) (u : β → R) :
    a c * elementOfCoordinates₂ a u = elementOfCoordinates₂ a (a c *ᵥ u) := by
  simp only [elementOfCoordinates₂, Finset.mul_sum, Matrix.mul_smul, hA.mul, Finset.smul_sum, smul_smul, mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem pow_mul_elementOfCoordinates (hA : FAlg a) (c : Option β) (m : ℕ) (u : β → R) :
    a c ^ m * elementOfCoordinates₂ a u = elementOfCoordinates₂ a (a c ^ m *ᵥ u) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, mul_elementOfCoordinates hA, ih, mulVec_mulVec]

theorem elementOfCoordinates_single (i : β) : elementOfCoordinates₂ a (Pi.single i 1) = a (some i) := by
  simp [elementOfCoordinates₂, Pi.single_apply]

theorem fFr3 (hA : FAlg a) (n : ℕ) (c : β) :
    a (some c) ^ (n + 1) = ∑ x, fP a n x c • a (some x) := by
  have h := pow_mul_elementOfCoordinates hA (some c) n (Pi.single c 1)
  rw [elementOfCoordinates_single, ← pow_succ] at h
  rw [h, elementOfCoordinates₂]
  exact Finset.sum_congr rfl fun x _ => by simp [fP, mulVec, dotProduct, Pi.single_apply]

theorem fFr3' (hA : FAlg a) (n : ℕ) (c : β) :
    a (some c) ^ (n + 1) = elementOfCoordinates₂ a (fun y => fP a n y c) := fFr3 hA n c

theorem fFrTr (P : Matrix β β R) (u : β → R) :
    trace (P * elementOfCoordinates₂ a u) = ∑ y, u y * trace (P * a (some y)) := by
  simp [elementOfCoordinates₂, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul]

theorem elementOfCoordinates_powerMatrix_mulVec (hA : FAlg a) (n : ℕ) (w : β → R) :
    elementOfCoordinates₂ a (fP a n *ᵥ w) = ∑ z, w z • a (some z) ^ (n + 1) := by
  simp only [fFr3 hA n, Finset.smul_sum, smul_smul]
  simp only [elementOfCoordinates₂, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem fFrMulApply (X : Matrix β β R) (x i : β) :
    (fT a * X) x i = trace (a none * a (some x) * elementOfCoordinates₂ a (fun y => X y i)) := by
  rw [fFrTr, mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem fFr2 (hA : FAlg a) (p K n : ℕ) [Fact p.Prime] [CharP R p] (hn : n + 1 = p ^ K)
    (c : Option β) :
    fT a * (a c ^ (n + 1) * fP a n) = fT a * (fP a n * (a c).map (· ^ (n + 1))) := by
  cases isEmpty_or_nonempty β
  · ext x; exact isEmptyElim x
  have key : ∀ i, elementOfCoordinates₂ a (fun y => (a c ^ (n + 1) * fP a n) y i) =
      elementOfCoordinates₂ a (fun y => (fP a n * (a c).map (· ^ (n + 1))) y i) := by
    intro i
    have e1 : (fun y => (a c ^ (n + 1) * fP a n) y i) = a c ^ (n + 1) *ᵥ (fun y => fP a n y i) := by
      ext y; simp [mul_apply, mulVec, dotProduct]
    have e2 : (fun y => (fP a n * (a c).map (· ^ (n + 1))) y i) =
        fP a n *ᵥ (fun z => a c z i ^ (n + 1)) := by
      ext y; simp [mul_apply, mulVec, dotProduct]
    rw [e1, e2, ← pow_mul_elementOfCoordinates hA, elementOfCoordinates_powerMatrix_mulVec hA, ← fFr3' hA n i, ← (hA.comm c (some i)).mul_pow, hA.mul, hn,
      fFrSumPow p K]
    · simp [smul_pow]
    · intro x y; exact ((hA.comm (some x) (some y)).smul_left _).smul_right _
  ext x i
  rw [fFrMulApply, fFrMulApply, key]

theorem fFr1 (hA : FAlg a) (p K n : ℕ) [Fact p.Prime] [CharP R p] (hn : n + 1 = p ^ K) :
    ∃ L : Matrix β β R, (fT a).map (· ^ (n + 1)) = L * a none * a none ^ n * fP a n := by
  refine ⟨(Matrix.of fun x y => trace (a (some x) ^ (n + 1) * a (some y))), ?_⟩
  ext x x'
  have hL : ((Matrix.of fun x y => trace (a (some x) ^ (n + 1) * a (some y))) * a none * a none ^ n * fP a n) x x' =
      trace (a (some x) ^ (n + 1) * elementOfCoordinates₂ a (fun y => (a none ^ (n + 1) * fP a n) y x')) := by
    rw [fFrTr, mul_assoc _ (a none), ← pow_succ', mul_assoc, mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : (fun y => (a none ^ (n + 1) * fP a n) y x') = a none ^ (n + 1) *ᵥ (fun y => fP a n y x') := by
    ext y; simp [mul_apply, mulVec, dotProduct]
  have hl : (fT a).map (· ^ (n + 1)) x x' = trace ((a none * a (some x) * a (some x')) ^ (n + 1)) := by
    rw [map_apply, hn, trace_pow_char_pow]; rfl
  rw [hl, hL, e, ← pow_mul_elementOfCoordinates hA, ← fFr3' hA n x',
    (Commute.mul_left (hA.comm none (some x')) (hA.comm (some x) (some x'))).mul_pow,
    (hA.comm none (some x)).mul_pow, ((hA.comm none (some x)).pow_pow _ _).eq, mul_assoc]

end

theorem finiteAlgebra_trace_powers_holds : FiniteAlgebraPropertyFr := by
  intro R β _ _ _ a p K n _ _ hA hn
  exact ⟨fFr1 hA p K n hn, fun c => fFr2 hA p K n hn c, fFr3 hA n⟩

end MumfordTateTateForms.LU

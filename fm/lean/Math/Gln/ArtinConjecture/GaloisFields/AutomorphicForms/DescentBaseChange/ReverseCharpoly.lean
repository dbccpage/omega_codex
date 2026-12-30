import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedBaseChange
variable {K : Type} [Field K]

def lp (a : Multiset K) : K[X] := (a.map fun z => 1 - C z * X).prod

theorem roots_lin {z : K} (hz : z ≠ 0) : (1 - C z * X : K[X]).roots = {z⁻¹} := by
  have h : (1 - C z * X : K[X]) = C (-z) * (X - C z⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hz]
    simp only [C_neg, map_one]
    ring
  rw [h, roots_C_mul _ (neg_ne_zero.2 hz), roots_X_sub_C]

theorem roots_lp {a : Multiset K} (ha : (0 : K) ∉ a) : (lp a).roots = a.map (·⁻¹) := by
  unfold lp
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    rw [Multiset.mem_cons, not_or] at ha
    have h1 : (1 - C z * X : K[X]) ≠ 0 := fun h => by simpa using congrArg (coeff · 0) h
    have h2 : ((a.map fun z => 1 - C z * X).prod) ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
      simpa using congrArg (coeff · 0) hx
    rw [Multiset.map_cons, Multiset.prod_cons, roots_mul (mul_ne_zero h1 h2), roots_lin (Ne.symm ha.1), ih ha.2,
      Multiset.map_cons, Multiset.singleton_add]

theorem lp_inj {a b : Multiset K} (ha : (0 : K) ∉ a) (hb : (0 : K) ∉ b) (h : lp a = lp b) : a = b := by
  have := congrArg roots h
  rw [roots_lp ha, roots_lp hb] at this
  exact Multiset.map_injective inv_injective this

theorem rev_eq [IsAlgClosed K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : M.charpolyRev = lp M.charpoly.roots := by
  have hs := (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  rw [← Matrix.reverse_charpoly]
  conv_lhs => rw [hs]
  generalize M.charpoly.roots = a
  unfold lp
  induction a using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
  | cons z a ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    rw [reverse, natDegree_X_sub_C]
    ext k
    rcases k with - | - | k <;> simp [coeff_reflect, coeff_X, coeff_one, coeff_C, Polynomial.revAt]

theorem zero_notMem_roots {n : ℕ} (M : GL (Fin n) K) : (0 : K) ∉ M.val.charpoly.roots := fun h => by
  have h1 := (mem_roots'.1 h).2
  rw [IsRoot, ← coeff_zero_eq_eval_zero] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff M.val
  rw [h1, mul_zero] at h2
  exact (Matrix.GeneralLinearGroup.det_ne_zero M) h2

theorem pow_step [IsAlgClosed K] {n : ℕ} (M : GL (Fin n) K) {a : Multiset K} (h0 : (0 : K) ∉ a) (e k : ℕ)
    (h : lp (a.map (· ^ e)) = ((M ^ e : GL (Fin n) K)).val.charpolyRev) :
    lp (a.map (· ^ (e * k))) = ((M ^ (e * k) : GL (Fin n) K)).val.charpolyRev := by
  have h1 : (0 : K) ∉ a.map (· ^ e) := fun hm => by
    obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hm
    exact h0 (eq_zero_of_pow_eq_zero hx' ▸ hx)
  rw [rev_eq] at h
  have h2 := lp_inj h1 (zero_notMem_roots _) h
  rw [rev_eq, pow_mul, Units.val_pow_eq_pow_val, ArtinGaloisProofs.SlopeUniqueness.roots_pow, ← h2, Multiset.map_map]
  refine congrArg lp (Multiset.map_congr rfl fun x _ => ?_)
  exact pow_mul x e k

theorem lp_map {L : Type} [Field L] (i : L ≃+* K) (a : Multiset L) (e : ℕ) :
    ((a.map (· ^ e)).map fun z => 1 - C (i z) * X).prod = lp ((a.map i).map (· ^ e)) := by
  unfold lp
  simp only [Multiset.map_map, Function.comp_def, map_pow]

end ArtinGaloisProofs.DescendedBaseChange

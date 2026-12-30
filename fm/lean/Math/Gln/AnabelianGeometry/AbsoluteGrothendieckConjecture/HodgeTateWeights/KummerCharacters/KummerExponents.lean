import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.RootsOfUnity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ε : ℕ → K) (r : ℕ → K)

theorem root_chain_pow_pow_eq_zeroth (hr : ∀ k, r (k + 1) ^ p = r k) (k : ℕ) : r k ^ p ^ k = r 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, hr, ih]

theorem root_chain_ne_zero (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0) (k : ℕ) : r k ≠ 0 := fun h => by
  have := root_chain_pow_pow_eq_zeroth (p := p) r hr k
  rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
  exact h0 this.symm

theorem primitiveRoot_pow_eq_of_zmod_eq (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (k : ℕ) {a b : ℕ} (h : (a : ZMod (p ^ k)) = b) :
    ε k ^ a = ε k ^ b := by
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hfo : IsOfFinOrder (ε k) := isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, hp, (hε k).pow_eq_one⟩
  refine hfo.pow_eq_pow_iff_modEq.2 ?_
  rw [← (hε k).eq_orderOf]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h

theorem primitiveRoot_pow_val_add₃ (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (k : ℕ) (a b : ZMod (p ^ k)) :
    ε k ^ (a + b).val = ε k ^ a.val * ε k ^ b.val := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_add]
  exact primitiveRoot_pow_eq_of_zmod_eq ε hε k (by simp)

theorem primitiveRoot_pow_val_mul (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (k : ℕ) (a b : ZMod (p ^ k)) :
    ε k ^ (a * b).val = (ε k ^ a.val) ^ b.val := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_mul]
  exact primitiveRoot_pow_eq_of_zmod_eq ε hε k (by simp)

theorem zmod_eq_of_primitiveRoot_pow_mul_eq₂ (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (k : ℕ) {a b : ZMod (p ^ k)} {y : K} (hy : y ≠ 0)
    (h : ε k ^ a.val * y = ε k ^ b.val * y) : a = b := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.val_injective _ ((hε k).pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (mul_right_cancel₀ hy h))

theorem exists_zmod_eq_primitiveRoot_pow_mul_root_chain (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (k : ℕ) {y : K} (hy : y ^ p ^ k = r 0) : ∃ m : ZMod (p ^ k), y = ε k ^ m.val * r k := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hrk := root_chain_ne_zero (p := p) r hr h0 k
  obtain ⟨i, hi, e⟩ := (hε k).eq_pow_of_pow_eq_one (ξ := y / r k) (by
    rw [div_pow, hy, root_chain_pow_pow_eq_zeroth r hr, div_self h0])
  refine ⟨(i : ZMod (p ^ k)), ?_⟩
  rw [ZMod.val_natCast_of_lt hi, e, div_mul_cancel₀ _ hrk]

open Classical in
def rootChainKummerExponent (φ : K → K) (k : ℕ) : ZMod (p ^ k) :=
  if h : ∃ m : ZMod (p ^ k), φ (r k) = ε k ^ m.val * r k then h.choose else 0

theorem rootChainKummerExponent_spec (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (φ : K →+* K) (hφ : φ (r 0) = r 0) (k : ℕ) : φ (r k) = ε k ^ (rootChainKummerExponent (p := p) ε r φ k).val * r k := by
  have h : ∃ m : ZMod (p ^ k), φ (r k) = ε k ^ m.val * r k :=
    exists_zmod_eq_primitiveRoot_pow_mul_root_chain ε r hε hr h0 k (by rw [← map_pow, root_chain_pow_pow_eq_zeroth r hr, hφ])
  unfold rootChainKummerExponent
  rw [dif_pos h]
  exact h.choose_spec

theorem rootChainKummerExponent_eq (hε : ∀ k, IsPrimitiveRoot (ε k) (p ^ k)) (hr : ∀ k, r (k + 1) ^ p = r k) (h0 : r 0 ≠ 0)
    (φ : K →+* K) (hφ : φ (r 0) = r 0) (k : ℕ) {m : ZMod (p ^ k)} (h : φ (r k) = ε k ^ m.val * r k) :
    rootChainKummerExponent (p := p) ε r φ k = m :=
  zmod_eq_of_primitiveRoot_pow_mul_eq₂ ε hε k (root_chain_ne_zero (p := p) r hr h0 k) ((rootChainKummerExponent_spec ε r hε hr h0 φ hφ k).symm.trans h)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters

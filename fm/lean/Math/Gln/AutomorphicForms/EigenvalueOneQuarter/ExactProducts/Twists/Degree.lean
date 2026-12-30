import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.BlockMatrices
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.LabelShift

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule
open Fintype (card)
open scoped NNReal Kronecker

noncomputable section

namespace ExactProducts

variable {O ε n κ ρ' κ' : Type} [CommRing O] [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ']
  [Fintype κ'] {f : LabelledMatrixFun O (PartitionProfile × ℝ)} {k : Matrix ε κ O}
  {out : Matrix n κ O}

def joinLabels (p : κ → PartitionProfile × ℝ) (q : κ' → PartitionProfile × ℝ) :
    κ × κ' → PartitionProfile × ℝ := fun c => labelJoin (p c.1) (q c.2)

variable (f k out) in
def twistDegree (p : κ → PartitionProfile × ℝ) : LabelledMatrixFun O (PartitionProfile × ℝ) :=
  fun ρ' κ' _ _ N q => (f (twistRows k out N) (joinLabels p q) - (card κ' - card ρ') * f k p -
    card ρ' * f (fromRows k out) p - card ε * ∑ i, (q i).2) / card n

open Label in
theorem apply_kronecker_one [DecidableEq κ'] (hf : IsConvexDegree f) (hk : k.mulVec.Surjective)
    (p q) : f (k ⊗ₖ (1 : Matrix κ' κ' O)) (joinLabels p q) =
      card κ' * f k p + card ε * ∑ i, (q i).2 := by
  rw [vol_kronecker_one hf.toIsLogVolume hk]
  simp only [joinLabels, apply_labelJoin_const hf hk, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

open Label in
theorem apply_one_kronecker [DecidableEq κ] (hf : IsConvexDegree f) {N : Matrix ρ' κ' O}
    (hN : N.mulVec.Surjective) (p q) : f ((1 : Matrix κ κ O) ⊗ₖ N) (joinLabels p q) =
      card κ * f N q + card ρ' * ∑ a, (p a).2 := by
  rw [vol_one_kronecker hf.toIsLogVolume hN]
  simp only [joinLabels, apply_const_labelJoin hf hN, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

omit [Fintype ε] [Fintype n] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem twistRows_eq [DecidableEq κ'] (N : Matrix ρ' κ' O) :
    twistRows k out N = fromRows (k ⊗ₖ (1 : Matrix κ' κ' O)) (out ⊗ₖ N) := by
  rw [twistRows]
  congr!

abbrev twistFormula [DecidableEq κ'] (h : (fromRows k out).mulVec.Surjective) {N : Matrix ρ' κ' O}
    (hN : N.mulVec.Surjective) (ℓ : κ × κ' → PartitionProfile × ℝ) :
    PositivePrimitiveFormula O (PartitionProfile × ℝ) (n × ρ') where
  label := ℓ
  eqn := k ⊗ₖ (1 : Matrix κ' κ' O)
  out := out ⊗ₖ N
  onto e y := by
    obtain ⟨x, hx⟩ := surjective_twistRows h hN (Sum.elim e y)
    rw [twistRows_eq, fromRows_mulVec] at hx
    exact ⟨x, funext fun i => congrFun hx (.inl i), funext fun i => congrFun hx (.inr i)⟩

open Label in
theorem apply_twistRows_mul_left_le (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) {ρ'' : Type} [Fintype ρ''] (l : Matrix ρ'' ρ' O)
    {v : Matrix ρ' κ' O} (eq : card ρ'' = card ρ') (hv : v.mulVec.Surjective)
    (hv' : (l * v).mulVec.Surjective) (ℓ) :
    f (twistRows k out (l * v)) ℓ ≤ f (twistRows k out v) ℓ := by
  classical
  refine hf.vol_le_of_ker_mul_le_ker 1 .one (by simpa using surjective_twistRows h hv)
    (surjective_twistRows h hv') (fun x hx => ?_) (by simp [eq])
  have factor : out ⊗ₖ (l * v) = ((1 : Matrix n n O) ⊗ₖ l) * (out ⊗ₖ v) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [one_mulVec, twistRows_eq, fromRows_mulVec, Sum.elim_eq_zero_iff] at hx
  rw [twistRows_eq, fromRows_mulVec, Sum.elim_eq_zero_iff, factor, ← mulVec_mulVec, hx.2,
    mulVec_zero]
  exact ⟨hx.1, rfl⟩

open Label in
theorem apply_twistRows_mul_right_le (hf : IsConvexDegree f)
    (h : (fromRows k out).mulVec.Surjective) (p) {κ'' : Type} [Fintype κ''] {v : Matrix ρ' κ' O}
    (θ : Matrix κ' κ'' O) {a a'} (hθ : θ.RespectsLabels a' a) (hv : v.mulVec.Surjective)
    (hv' : (v * θ).mulVec.Surjective) :
    f (twistRows k out (v * θ)) (joinLabels p a') - (card κ'' * f k p + card ε * ∑ i, (a' i).2) ≤
      f (twistRows k out v) (joinLabels p a) - (card κ' * f k p + card ε * ∑ i, (a i).2) := by
  classical
  have hk := surjective_of_fromRows_left h
  rw [← apply_kronecker_one hf hk, ← apply_kronecker_one hf hk, twistRows_eq, twistRows_eq]
  refine hf.degree_le_degree_of_one_mem_hom (w := twistFormula h hv' (joinLabels p a'))
    (w' := twistFormula h hv (joinLabels p a)) ⟨(1 : Matrix κ κ O) ⊗ₖ θ, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨c, i⟩ ⟨c', i'⟩ ne
    rw [kronecker_apply] at ne
    obtain rfl : c = c' := by
      by_contra ne'
      exact ne (by rw [one_apply_ne ne', zero_mul])
    exact labelJoin_mono le_rfl (hθ i i' (right_ne_zero_of_mul ne))
  · have swap : k ⊗ₖ (1 : Matrix κ' κ' O) * (1 : Matrix κ κ O) ⊗ₖ θ =
        (1 : Matrix ε ε O) ⊗ₖ θ * k ⊗ₖ (1 : Matrix κ'' κ'' O) := by
      simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    change (k ⊗ₖ (1 : Matrix κ'' κ'' O)) *ᵥ x = 0 at hx
    change (k ⊗ₖ (1 : Matrix κ' κ' O)) *ᵥ _ = 0
    rw [mulVec_mulVec, swap, ← mulVec_mulVec, hx, mulVec_zero]
  · change (out ⊗ₖ v) *ᵥ _ = _ *ᵥ (out ⊗ₖ (v * θ)) *ᵥ x
    rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, one_mulVec]

open Label in
theorem twistDegree_mul_mul_le (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective) (p)
    {ρ'' κ'' : Type} [Fintype ρ''] [Fintype κ''] (l : Matrix ρ'' ρ' O) {v : Matrix ρ' κ' O}
    (θ : Matrix κ' κ'' O) {a a'} (hθ : θ.RespectsLabels a' a) (eq : card ρ'' = card ρ')
    (hv : v.mulVec.Surjective) (hv' : (l * v * θ).mulVec.Surjective) :
    twistDegree f k out p (l * v * θ) a' ≤ twistDegree f k out p v a := by
  have hl : (l * v).mulVec.Surjective := fun y =>
    (hv' y).imp' θ.mulVec fun x hx => by rwa [mulVec_mulVec]
  have right := apply_twistRows_mul_right_le hf h p θ hθ hl hv'
  have left := apply_twistRows_mul_left_le hf h l eq hv hl (joinLabels p a)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [eq]
  linarith

open Label in
theorem apply_twistRows_fromBlocks (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective)
    (p) {ρ'' κ'' : Type} [Fintype ρ''] [Fintype κ''] {v : Matrix ρ' κ' O} (u : Matrix ρ' κ'' O)
    {v' : Matrix ρ'' κ'' O} (a a') (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) :
    f (twistRows k out (fromBlocks v u 0 v')) (joinLabels p (Sum.elim a a')) =
      f (fromBlocks (twistRows k out v) (fromRows 0 (out ⊗ₖ u)) 0 (twistRows k out v'))
        (Sum.elim (joinLabels p a) (joinLabels p a')) := by
  classical
  let e : ε × (κ' ⊕ κ'') ⊕ n × (ρ' ⊕ ρ'') ≃ (ε × κ' ⊕ n × ρ') ⊕ ε × κ'' ⊕ n × ρ'' :=
    ((Equiv.prodSumDistrib ..).sumCongr (Equiv.prodSumDistrib ..)).trans (Equiv.sumSumSumComm ..)
  rw [← vol_reindex hf.toIsLogVolume (mulVec_surjective_fromBlocks_zero₂₁
    (surjective_twistRows h hv) (surjective_twistRows h hv')) e (Equiv.prodSumDistrib ..)]
  congr 1
  · ext (⟨c, i | i⟩ | ⟨c, i | i⟩) ⟨c', j | j⟩ <;>
      simp [e, twistRows_eq, Matrix.one_apply, Equiv.sumSumSumComm]
  · funext ⟨c, i⟩
    rcases i with i | i <;> simp [joinLabels]

open Label in
theorem isLogVolume_twistDegree (hf : IsConvexDegree f) (h : (fromRows k out).mulVec.Surjective)
    (p) : IsLogVolume (twistDegree f k out p) := by
  refine ⟨fun l _ θ _ _ => twistDegree_mul_mul_le hf h p l θ, fun u _ a a' hv hv' => ?_,
    fun a a' hv hv' => ?_⟩
  · have := hf.add_le (fromRows 0 (out ⊗ₖ u)) (joinLabels p a) (joinLabels p a')
      (surjective_twistRows h hv) (surjective_twistRows h hv')
    simp only [twistDegree, apply_twistRows_fromBlocks hf h p u a a' hv hv', ← add_div,
      Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith
  · have := hf.fromBlocks_eq (joinLabels p a) (joinLabels p a')
      (surjective_twistRows h hv) (surjective_twistRows h hv')
    simp only [twistDegree, apply_twistRows_fromBlocks hf h p 0 a a' hv hv', kronecker_zero,
      fromRows_zero, this, Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    ring

end ExactProducts

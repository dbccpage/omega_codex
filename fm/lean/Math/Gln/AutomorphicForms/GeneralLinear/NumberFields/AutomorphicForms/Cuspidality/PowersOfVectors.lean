import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
open Matrix
open LanglandsGroupTheory.Forms (tensorPower)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace GeneralLinearForms.Cuspidal.Sym
open GeneralLinearForms.LanglandsGroupStatements
open Ten Finset
variable {n k : ℕ}

variable (k) in
def pv (v : Fin n → ℂ) : (Fin k → Fin n) → ℂ := fun s => ∏ i, v (s i)
theorem kronecker_mulVec_vectorPower (F : Fin k → ComplexSquareMatrix₅ n) (v s) : (kron F *ᵥ pv k v) s = ∏ i, (F i *ᵥ v) (s i) := by
  simp only [mulVec, dotProduct, kron_apply, pv, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
theorem derivation_mulVec_vectorPower_eq_zero {H : ComplexSquareMatrix₅ n} {v} (h : H *ᵥ v = 0) : der k H *ᵥ pv k v = 0 := by
  rw [der_eq, sum_mulVec]
  refine sum_eq_zero fun i _ => funext fun s => ?_
  rw [atSlot_eq, kronecker_mulVec_vectorPower]
  exact prod_eq_zero (mem_univ i) (by simp [h])
theorem star_pv_dotProduct_pv (w v : Fin n → ℂ) : star (pv k w) ⬝ᵥ pv k v = (star w ⬝ᵥ v) ^ k := by
  rw [← Fin.prod_const]
  simp only [dotProduct, pv, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, Pi.star_apply, star_prod]
theorem vectorPower_smul (a : ℂ) (v : Fin n → ℂ) : pv k (a • v) = a ^ k • pv k v := by
  ext s; simp [pv, prod_mul_distrib]
theorem tensorPower_vecMulVec_star (v : Fin n → ℂ) : tensorPower k (vecMulVec v (star v)) = vecMulVec (pv k v) (star (pv k v)) := by
  ext s t; simp [tensorPower_apply, vecMulVec_apply, pv, prod_mul_distrib]
theorem tensorPower_mulVec_eq_self {E : ComplexSquareMatrix₅ n} {y : (Fin k → Fin n) → ℂ} (h : ∀ i, atSlot i E *ᵥ y = y) : tensorPower k E *ᵥ y = y := by
  have : ∀ S : Finset (Fin k), kron (fun j => if j ∈ S then E else 1) *ᵥ y = y := fun S => by
    induction S using Finset.induction_on with
    | empty => simp only [notMem_empty, ite_false]; exact (congrArg (· *ᵥ y) (map_one kron)).trans (one_mulVec y)
    | insert i S hi ih =>
      have : (fun j => if j ∈ insert i S then E else 1) = Pi.mulSingle i E * fun j => if j ∈ S then E else 1 := funext fun j => by
        by_cases e : j = i
        · subst e; simp [hi]
        · simp [e]
      rw [this, map_mul, ← mulVec_mulVec, ih]; exact h i
  simpa [tensorPower_eq_kronecker] using this univ
open scoped MatrixOrder in
theorem atSlot_posSemidef {K : ComplexSquareMatrix₅ n} (h : K.PosSemidef) (i : Fin k) : (atSlot i K).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg
  have : atSlot i (star B) = (atSlot i B)ᴴ := by
    ext s t; simp [atSlot_apply, eq_comm, apply_ite]
  rw [map_mul, this]
  exact posSemidef_conjTranspose_mul_self _

theorem ker_der {H : ComplexSquareMatrix₅ n} {v} (hv : star v ⬝ᵥ v = 1) (hH : H.IsHermitian) (Hv : H *ᵥ v = 0) (neg : ∀ u, u ≠ 0 → star v ⬝ᵥ u = 0 → (star u ⬝ᵥ H *ᵥ u).re < 0)
    {y} (hy : der k H *ᵥ y = 0) : ∃ a : ℂ, y = a • pv k v := by
  have vH : ∀ x, star v ⬝ᵥ H *ᵥ x = 0 := fun x => by rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec, Hv]; simp
  have ps : (-H).PosSemidef := .of_dotProduct_mulVec_nonneg hH.neg fun x => by
    have e : star x ⬝ᵥ H *ᵥ x = star (x - (star v ⬝ᵥ x) • v) ⬝ᵥ H *ᵥ (x - (star v ⬝ᵥ x) • v) := by
      simp [mulVec_sub, mulVec_smul, Hv, vH]
    refine Complex.le_def.2 ⟨?_, (hH.neg.im_star_dotProduct_mulVec_self x).symm⟩
    rw [neg_mulVec, dotProduct_neg, Complex.neg_re, Complex.zero_re, neg_nonneg, e]
    by_cases z : x - (star v ⬝ᵥ x) • v = 0
    · simp [z]
    · exact (neg _ z (by simp [hv])).le
  set E := vecMulVec v (star v) with hE
  have Ex : ∀ x, E *ᵥ x = (star v ⬝ᵥ x) • v := fun x => by rw [hE, vecMulVec_mulVec, op_smul_eq_smul]
  obtain ⟨G, hG⟩ : ∃ G, G * (E - H) = 1 := by
    refine (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E - H).mulVecLin).2 fun x hx => ?_)).exists_left_inv
    rw [mulVecLin_apply, sub_mulVec, Ex] at hx
    have x0 : star v ⬝ᵥ x = 0 := by simpa [vH, hv] using congrArg (star v ⬝ᵥ ·) hx
    by_contra z
    have := neg x z x0
    rw [x0, zero_smul, zero_sub, neg_eq_zero] at hx
    simp [hx] at this
  have eG : G * -H = 1 - E := by
    have : -H = (E - H) * (1 - E) := by
      rw [mul_sub, mul_one, sub_mul, hE, mul_vecMulVec, mul_vecMulVec, Hv, ← hE, Ex, hv, one_smul, ← hE]; simp
    rw [this, ← mul_assoc, hG, one_mul]
  have s0 : ∑ i, star y ⬝ᵥ atSlot i (-H) *ᵥ y = 0 := by
    rw [← dotProduct_sum, ← sum_mulVec, ← der_eq, der_neg, neg_mulVec, hy]; simp
  rw [sum_eq_zero_iff_of_nonneg fun i _ => (atSlot_posSemidef ps i).dotProduct_mulVec_nonneg y] at s0
  have fix : tensorPower k E *ᵥ y = y := tensorPower_mulVec_eq_self fun i => by
    have z := (atSlot_posSemidef ps i).dotProduct_mulVec_zero_iff.1 (s0 i (mem_univ i))
    have e : atSlot i (1 - E) = atSlot i 1 - atSlot i E := by
      ext s t; simp only [Matrix.sub_apply, atSlot_apply, sub_mul]
    have : atSlot i (1 - E) *ᵥ y = 0 := by rw [← eG, map_mul, ← mulVec_mulVec, z, mulVec_zero]
    rw [e, map_one, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact this.symm
  exact ⟨_, by rw [← fix, hE, tensorPower_vecMulVec_star, vecMulVec_mulVec, op_smul_eq_smul]⟩

theorem proj_mulVec_vectorPower (v : Fin n → ℂ) : proj true k n *ᵥ pv k v = pv k v := by
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have e : ∀ σ, slot n σ *ᵥ pv k v = pv k v := fun σ => funext fun s => by
    rw [slot_mulVec]; exact Equiv.prod_comp σ⁻¹ fun i => v (s i)
  simp [proj_eq, smul_mulVec, sum_mulVec, sg, e, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, this]

open MvPolynomial in
theorem mul_proj_zero {A : TensorPowerOperator k n} (h : ∀ v : Fin n → ℂ, (∀ i, v i ≠ 0) → A *ᵥ pv k v = 0) : A * proj true k n = 0 := by
  ext s t
  set B := A * proj true k n with hB
  let f : (Fin k → Fin n) → Fin n →₀ ℕ := fun r => ∑ i, Finsupp.single (r i) 1
  have p0 : ∑ r, monomial (f r) (B s r) = 0 := funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun v hv => by
    have : (B *ᵥ pv k v) s = 0 := by rw [hB, ← mulVec_mulVec, proj_mulVec_vectorPower, h v fun i => hv i trivial]; rfl
    rw [map_zero, ← this, map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_one (B s r), ← C_mul_monomial, monomial_sum_one]
    simp [pv, eval_monomial]
  have e : ∀ r, (if f r = f t then B s r else 0) = (if f r = f t then 1 else 0) * B s t := fun r => by
    split_ifs with c
    · have m : ∀ r, Finsupp.toMultiset (f r) = univ.val.map r := fun r => by
        simp only [f, map_sum, Finsupp.toMultiset_single, one_smul]
        rw [← Multiset.sum_map_singleton (univ.val.map r), Multiset.map_map]; rfl
      obtain ⟨σ, hσ⟩ := LanglandsGroupTheory.Forms.exists_reorder ((m r).symm.trans ((congrArg _ c).trans (m t)))
      obtain rfl : t ∘ σ = r := funext hσ
      exact mul_proj_comp A σ s t
    · simp
  have := congrArg (fun p => p.coeff (f t)) p0
  simp only [coeff_sum, coeff_monomial, e, ← sum_mul, sum_boole] at this
  refine (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨t, by simp⟩))
end GeneralLinearForms.Cuspidal.Sym

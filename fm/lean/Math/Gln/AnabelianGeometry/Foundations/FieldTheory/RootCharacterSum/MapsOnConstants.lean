import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantLemmas

noncomputable section

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime]

theorem zero_mem_kSet₄ {K : Type} [Field K] : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_rfl, by simp [(Fact.out : p.Prime).pos.ne']⟩

theorem one_mem_kSet₂ {K : Type} [Field K] : (1 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_rfl, by simp⟩

theorem sub_mem_kSet₂ {K : Type} [Field K] [CharP (HE.Cl K) p] {a b : HE.Cl K}
    (ha : a ∈ HE.kSet (K := K) p) (hb : b ∈ HE.kSet (K := K) p) : a - b ∈ HE.kSet (K := K) p :=
  GeomSumConstantValues.const_sub p a b ha hb

theorem add_mem_kSet₂ {K : Type} [Field K] [CharP (HE.Cl K) p] {a b : HE.Cl K}
    (ha : a ∈ HE.kSet (K := K) p) (hb : b ∈ HE.kSet (K := K) p) : a + b ∈ HE.kSet (K := K) p := by
  have h := sub_mem_kSet₂ ha (sub_mem_kSet₂ zero_mem_kSet₄ hb)
  simpa using h

theorem mul_mem_kSet₄ {K : Type} [Field K] {a b : HE.Cl K}
    (ha : a ∈ HE.kSet (K := K) p) (hb : b ∈ HE.kSet (K := K) p) : a * b ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := ha
  obtain ⟨m, hm, hym⟩ := hb
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [mul_pow, GeomSumConstantValues.pow_iter p n a hxn m, mul_comm n m, GeomSumConstantValues.pow_iter p m b hym n]

theorem pow_mem_kSet₃ {K : Type} [Field K] {a : HE.Cl K} (ha : a ∈ HE.kSet (K := K) p) (k : ℕ) :
    a ^ k ∈ HE.kSet (K := K) p := by
  induction k with
  | zero => simpa using (one_mem_kSet₂ (p := p) (K := K))
  | succ k ih => rw [pow_succ]; exact mul_mem_kSet₄ ih ha

theorem natCast_mem_kSet {K : Type} [Field K] [CharP (HE.Cl K) p] (k : ℕ) :
    (k : HE.Cl K) ∈ HE.kSet (K := K) p := by
  induction k with
  | zero => simpa using (zero_mem_kSet₄ (p := p) (K := K))
  | succ k ih => push_cast; exact add_mem_kSet₂ ih one_mem_kSet₂

def IsConstantsIsomorphism (K₁ K₂ : Type) [Field K₁] [Field K₂] (p : ℕ) (j : HE.Cl K₁ → HE.Cl K₂) : Prop :=
  Set.BijOn j (HE.kSet (K := K₁) p) (HE.kSet (K := K₂) p) ∧
    ∀ x ∈ HE.kSet (K := K₁) p, ∀ y ∈ HE.kSet (K := K₁) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y

variable {K₁ K₂ : Type} [Field K₁] [Field K₂] [CharP (HE.Cl K₁) p] [CharP (HE.Cl K₂) p]

theorem isConstantsIsomorphism_map_zero {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) : j 0 = 0 := by
  have := (hj.2 0 zero_mem_kSet₄ 0 zero_mem_kSet₄).1
  simp only [add_zero] at this
  exact left_eq_add.mp this

theorem isConstantsIsomorphism_map_one {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) : j 1 = 1 := by
  obtain ⟨y, hy, hy1⟩ := hj.1.2.2 (one_mem_kSet₂ (p := p) (K := K₂))
  have := (hj.2 1 one_mem_kSet₂ y hy).2
  rw [one_mul, hy1] at this
  have h : (1 : HE.Cl K₂) * j 1 = 1 * 1 := by rw [mul_comm, ← this]; simp
  simpa using h

theorem isConstantsIsomorphism_map_natCast {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) (k : ℕ) :
    j (k : HE.Cl K₁) = k := by
  induction k with
  | zero => simpa using isConstantsIsomorphism_map_zero hj
  | succ k ih =>
    push_cast
    rw [(hj.2 _ (natCast_mem_kSet k) _ one_mem_kSet₂).1, ih, isConstantsIsomorphism_map_one hj]

theorem isConstantsIsomorphism_map_sum {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) (s : Finset ℕ)
    (f : ℕ → HE.Cl K₁) (hf : ∀ i ∈ s, f i ∈ HE.kSet (K := K₁) p) :
    (∑ i ∈ s, f i) ∈ HE.kSet (K := K₁) p ∧ j (∑ i ∈ s, f i) = ∑ i ∈ s, j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using (zero_mem_kSet₄ (p := p) (K := K₁)), by simpa using isConstantsIsomorphism_map_zero hj⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem_kSet₂ hfa h1, by rw [(hj.2 _ hfa _ h1).1, h2]⟩

theorem constantsIsomorphism_map_pow {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) {r : HE.Cl K₁}
    (hr : r ∈ HE.kSet (K := K₁) p) (i : ℕ) : j (r ^ i) = j r ^ i := by
  induction i with
  | zero => simpa using isConstantsIsomorphism_map_one hj
  | succ i ih => rw [pow_succ, (hj.2 _ (pow_mem_kSet₃ hr i) _ hr).2, ih, pow_succ]

theorem isConstantsIsomorphism_map_eval {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) (F : Polynomial (HE.Cl K₁))
    (G : Polynomial (HE.Cl K₂)) (hF : ∀ k, F.coeff k ∈ HE.kSet (K := K₁) p)
    (hG : ∀ k, G.coeff k = j (F.coeff k)) {r : HE.Cl K₁} (hr : r ∈ HE.kSet (K := K₁) p) :
    F.eval r ∈ HE.kSet (K := K₁) p ∧ G.eval (j r) = j (F.eval r) := by
  have hdeg : G.natDegree ≤ F.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hG, Polynomial.coeff_eq_zero_of_natDegree_lt hk, isConstantsIsomorphism_map_zero hj]
  have hF' : F.eval r = ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * r ^ i :=
    Polynomial.eval_eq_sum_range r
  have hG' : G.eval (j r) = ∑ i ∈ Finset.range (F.natDegree + 1), G.coeff i * j r ^ i :=
    Polynomial.eval_eq_sum_range' (by omega) (j r)
  have hmem : ∀ i ∈ Finset.range (F.natDegree + 1), F.coeff i * r ^ i ∈ HE.kSet (K := K₁) p :=
    fun i _ => mul_mem_kSet₄ (hF i) (pow_mem_kSet₃ hr i)
  obtain ⟨h1, h2⟩ := isConstantsIsomorphism_map_sum hj _ _ hmem
  refine ⟨hF' ▸ h1, ?_⟩
  rw [hG', hF', h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hj.2 _ (hF i) _ (pow_mem_kSet₃ hr i)).2, hG]
  congr 1
  exact (constantsIsomorphism_map_pow hj hr i).symm

theorem isConstantsIsomorphism_map_derivative {j : HE.Cl K₁ → HE.Cl K₂} (hj : IsConstantsIsomorphism K₁ K₂ p j) (F : Polynomial (HE.Cl K₁))
    (G : Polynomial (HE.Cl K₂)) (hF : ∀ k, F.coeff k ∈ HE.kSet (K := K₁) p)
    (hG : ∀ k, G.coeff k = j (F.coeff k)) :
    (∀ k, (Polynomial.derivative F).coeff k ∈ HE.kSet (K := K₁) p) ∧
      ∀ k, (Polynomial.derivative G).coeff k = j ((Polynomial.derivative F).coeff k) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [Polynomial.coeff_derivative]
    exact mul_mem_kSet₄ (hF _) (by exact_mod_cast add_mem_kSet₂ (natCast_mem_kSet k) one_mem_kSet₂)
  · rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hG]
    have hk : ((k : HE.Cl K₁) + 1) ∈ HE.kSet (K := K₁) p := add_mem_kSet₂ (natCast_mem_kSet k) one_mem_kSet₂
    rw [(hj.2 _ (hF _) _ hk).2, (hj.2 _ (natCast_mem_kSet k) _ one_mem_kSet₂).1, isConstantsIsomorphism_map_natCast hj, isConstantsIsomorphism_map_one hj]

end G
end PadicSections

end

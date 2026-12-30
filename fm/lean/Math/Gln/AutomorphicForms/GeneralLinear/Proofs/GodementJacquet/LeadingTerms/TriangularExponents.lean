import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LeadingTerms.GaussianMoments

open Complex Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ} (p : ℕ)

def pos (j : Fin n) : Option (Tri n) :=
  if j.val < p then some (dgT j) else if h : j.val + 1 < n then
    some ⟨(j, ⟨j.val + 1, h⟩), by simp [Fin.le_def]⟩ else none
def w (j : Fin n) (x : Tri n) : ℕ := if pos p j = some x then 1 else 0
def triangularExponentSum (e : Fin n → Fin n → ℕ) (i : Fin n) (x : Tri n) : ℕ := ∑ j, e i j * w p j x
def d0 (e : Fin n → Fin n → ℕ) (d : Fin n × Fin n →₀ ℕ) (x : Tri n) : ℕ :=
  2 * (∑ i, ∑ a, d (i, a) * triangularExponentSum p e i x) + ∑ i, ∑ a, d (i, a) * w p i x
def ep (c : ℕ → ℕ × ℂ) (x : Tri n) : ℕ := if x.1.1 = x.1.2 then (c x.1.1).1 else 0
def triangularRowExponent (c : ℕ → ℕ × ℂ) (x : Tri n) : ℂ := (c x.1.1).2

theorem tri_apply (b : Tri n → ℝ) (a c : Fin n) (h : a ≤ c) : tri b a c = b ⟨(a, c), h⟩ := dif_pos h
theorem prod_w (b : Tri n → ℝ) (j : Fin n) (x₀ : Tri n) (h : pos p j = some x₀) :
    ∏ x, (b x : ℂ) ^ w p j x = b x₀ := by
  unfold w
  rw [h]
  simp only [Option.some.injEq]
  rw [Finset.prod_pow_boole]
  simp
theorem prod_w' (b : Tri n → ℝ) (j : Fin n) (h : pos p j = none) : ∏ x, (b x : ℂ) ^ w p j x = 1 := by
  unfold w
  rw [h]
  simp
theorem skewDiagonalEntry_tri_eq_prod_pow (b : Tri n → ℝ) (j : Fin n) : ((skewDiagonalEntry p (tri b) j : ℝ) : ℂ) = ∏ x, (b x : ℂ) ^ w p j x := by
  by_cases h1 : j.val < p
  · rw [prod_w p b j (dgT j) (by rw [pos, if_pos h1]), skewDiagonalEntry, if_pos h1, tri_apply b j j le_rfl]
    rfl
  · by_cases h2 : j.val + 1 < n
    · rw [prod_w p b j _ (by rw [pos, if_neg h1, dif_pos h2]), skewDiagonalEntry, if_neg h1, dif_pos h2, tri_apply]
    · rw [prod_w' p b j (by rw [pos, if_neg h1, dif_neg h2]), skewDiagonalEntry, if_neg h1, dif_neg h2]
      simp

theorem pos_cases {j : Fin n} {x : Tri n} (h : pos p j = some x) :
    x.1.1 = j ∧ ((j.val < p ∧ x.1.2 = j) ∨ (p ≤ j.val ∧ x.1.1 ≠ x.1.2)) := by
  unfold pos at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, Or.inl ⟨h1, rfl⟩⟩
  · obtain rfl := Option.some.inj h
    refine ⟨rfl, Or.inr ⟨not_lt.1 h1, fun h3 => ?_⟩⟩
    have := congrArg Fin.val h3
    simp at this

theorem w_ne {i : Fin n} {x : Tri n} (h : i ≠ x.1.1) : w p i x = 0 := by
  unfold w
  rw [if_neg]
  exact fun h2 => h (pos_cases p h2).1.symm

theorem w_diag {i : Fin n} (h : p ≤ i.val) (j : Fin n) : w p j (dgT i) = 0 := by
  unfold w
  rw [if_neg]
  intro h2
  obtain ⟨h3, h4 | h4⟩ := pos_cases p h2
  · have : i = j := h3
    subst this
    omega
  · exact h4.2 rfl

theorem d0_diag (e : Fin n → Fin n → ℕ) (d : Fin n × Fin n →₀ ℕ) {i : Fin n} (h : p ≤ i.val) : d0 p e d (dgT i) = 0 := by
  simp [d0, triangularExponentSum, w_diag p h]

theorem even_d0 (c : ℕ → ℕ × ℂ) (hc : ∀ i : Fin n, p ≤ i.val → (c i).1 = 0) (e : Fin n → Fin n → ℕ)
    (d : Fin n × Fin n →₀ ℕ) (hd : ∀ i : Fin n, Even ((c i).1 + ∑ a, d (i, a))) (x : Tri n) :
    Even (ep c x + d0 p e d x) := by
  have h1 : ∑ i, ∑ a, d (i, a) * w p i x = (∑ a, d (x.1.1, a)) * w p x.1.1 x := by
    rw [Finset.sum_eq_single x.1.1, Finset.sum_mul]
    · intro i _ hi
      simp [w_ne p hi]
    · simp
  unfold d0
  rw [h1, add_left_comm]
  refine (even_two_mul _).add ?_
  by_cases hw : pos p x.1.1 = some x
  · have h2 : w p x.1.1 x = 1 := by rw [w, if_pos hw]
    have h3 : ep c x = (c x.1.1).1 := by
      unfold ep
      split_ifs with h4
      · rfl
      · obtain ⟨-, h5 | h5⟩ := pos_cases p hw
        · exact absurd h5.2.symm h4
        · exact (hc _ h5.1).symm
    rw [h2, h3, mul_one]
    exact hd _
  · have h2 : w p x.1.1 x = 0 := by rw [w, if_neg hw]
    have h3 : ep c x = 0 := by
      unfold ep
      split_ifs with h4
      · apply hc
        by_contra h5
        apply hw
        unfold pos
        rw [if_pos (not_le.1 h5)]
        congr 1
        exact Subtype.ext (Prod.ext rfl h4)
      · rfl
    rw [h2, h3]
    simp

theorem mono_eq (e : Fin n → Fin n → ℕ) (d : Fin n × Fin n →₀ ℕ) (b : Tri n → ℝ) (k : Fin n → Fin n → ℂ) :
    ∏ i, ∏ a, ((∏ j, ((skewDiagonalEntry p (tri b) j : ℝ) : ℂ) ^ (2 * e i j)) * (skewDiagonalEntry p (tri b) i : ℝ) * k i a) ^ d (i, a)
      = (∏ i, ∏ a, k i a ^ d (i, a)) * ∏ x, (b x : ℂ) ^ d0 p e d x := by
  have hB : ∀ i, (∏ j, ((skewDiagonalEntry p (tri b) j : ℝ) : ℂ) ^ (2 * e i j)) * (skewDiagonalEntry p (tri b) i : ℝ)
      = ∏ x, (b x : ℂ) ^ (2 * triangularExponentSum p e i x + w p i x) := by
    intro i
    simp_rw [skewDiagonalEntry_tri_eq_prod_pow, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 2
    rw [triangularExponentSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hB, mul_pow, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  simp_rw [← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_congr rfl (fun i _ => Finset.prod_comm), Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp_rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [d0, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end GeneralLinearForms.GodementJacquet.RealPlaceMonomialSum

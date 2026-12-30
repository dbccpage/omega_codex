import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {K : Type} [NormedField K] {n : ℕ}

def IsCongruentToOne (ε : ℝ) (x : GL (Fin n) K) : Prop := ∀ a b, ‖(x.val - 1) a b‖ ≤ ε

theorem sum_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mul_le (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {A B : Matrix (Fin n) (Fin n) K} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ a b, ‖A a b‖ ≤ α) (hB : ∀ a b, ‖B a b‖ ≤ β) (a b : Fin n) : ‖(A * B) a b‖ ≤ α * β := by
  rw [Matrix.mul_apply]
  exact sum_le hu _ _ (mul_nonneg hα hβ) fun i _ => by
    rw [norm_mul]; exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hα

theorem one_le (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) K) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem kg_one_of_nonneg {ε : ℝ} (h0 : 0 ≤ ε) : IsCongruentToOne ε (1 : GL (Fin n) K) := fun a b => by simpa using h0

theorem norm_entry_le_one_of_kg (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ε : ℝ} (h1 : ε ≤ 1) {x : GL (Fin n) K} (h : IsCongruentToOne ε x) (a b : Fin n) :
    ‖x.val a b‖ ≤ 1 := by
  have : x.val a b = (x.val - 1) a b + (1 : Matrix (Fin n) (Fin n) K) a b := by simp
  rw [this]
  exact (hu _ _).trans (max_le ((h a b).trans h1) (one_le a b))

theorem kg_mul_of_ultrametric (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {x y : GL (Fin n) K}
    (hx : IsCongruentToOne ε x) (hy : IsCongruentToOne ε y) : IsCongruentToOne ε (x * y) := by
  intro a b
  have : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by
    rw [Units.val_mul]; noncomm_ring
  rw [this, Matrix.add_apply]
  refine (hu _ _).trans (max_le ?_ (hy a b))
  simpa using mul_le hu h0 zero_le_one hx (norm_entry_le_one_of_kg hu h1 hy) a b

theorem inv_int (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {x : GL (Fin n) K}
    (hx : IsCongruentToOne ε x) (a b : Fin n) : ‖x.inv a b‖ ≤ 1 := by
  have : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin n × Fin n => ‖x.inv p.1 p.2‖
  refine (hp (a, b)).trans ?_
  by_contra hc
  push Not at hc
  have e : x.inv = 1 + -((x.val - 1) * x.inv) := by
    have := x.val_inv
    rw [sub_mul, this]; simp
  have h2 : ‖((x.val - 1) * x.inv) p.1 p.2‖ ≤ ε * ‖x.inv p.1 p.2‖ :=
    mul_le hu h0 (norm_nonneg _) hx (fun a b => hp (a, b)) _ _
  have h3 : ‖x.inv p.1 p.2‖ ≤ max 1 (ε * ‖x.inv p.1 p.2‖) := by
    conv_lhs => rw [e]
    rw [Matrix.add_apply, Matrix.neg_apply]
    refine (hu _ _).trans (max_le_max (one_le _ _) ?_)
    rw [norm_neg]; exact h2
  rcases le_max_iff.1 h3 with h | h
  · linarith
  · nlinarith

theorem kg_inv_of_ultrametric (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) {x : GL (Fin n) K}
    (hx : IsCongruentToOne ε x) : IsCongruentToOne ε x⁻¹ := by
  intro a b
  have e : (x⁻¹).val - 1 = -((x.val - 1) * x.inv) := by
    have := x.val_inv
    rw [sub_mul, this]; simp
  rw [e, Matrix.neg_apply, norm_neg]
  simpa using mul_le hu h0 zero_le_one hx (inv_int hu h0 h1 hx) a b

theorem kg_conj_of_integral (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {ε : ℝ} (h0 : 0 ≤ ε) {x o : GL (Fin n) K}
    (ho : ∀ a b, ‖o.val a b‖ ≤ 1 ∧ ‖o.inv a b‖ ≤ 1) (hx : IsCongruentToOne ε x) : IsCongruentToOne ε (o * x * o⁻¹) := by
  intro a b
  have e : (o * x * o⁻¹).val - 1 = o.val * (x.val - 1) * o.inv := by
    have := o.val_inv
    rw [mul_sub, sub_mul, mul_one, this]; rfl
  rw [e]
  have := mul_le hu (mul_nonneg zero_le_one h0) zero_le_one
    (mul_le hu zero_le_one h0 (fun a b => (ho a b).1) hx) (fun a b => (ho a b).2) a b
  simpa using this

theorem norm_one_of (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {z : K} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have : z = (z - 1) + 1 := by ring
    rw [this]; exact (hu _ _).trans (max_le h.le (by simp))
  · have h2 : ‖(1 : K)‖ ≤ max ‖z‖ ‖-(z - 1)‖ := by
      have : (1 : K) = z + -(z - 1) := by ring
      conv_lhs => rw [this]
      exact hu _ _
    rw [norm_one, norm_neg] at h2
    rcases le_max_iff.1 h2 with h' | h'
    · exact h'
    · linarith
end GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods

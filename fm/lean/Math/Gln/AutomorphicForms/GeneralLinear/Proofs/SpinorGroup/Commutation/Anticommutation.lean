import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Commutation.RingIdentities

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCommutation
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

def Anticommute₂ (a b : SpinorMatrix R n) : Prop := a * b = -(b * a)

theorem Anticommute₂.symm {a b : SpinorMatrix R n} (h : Anticommute₂ a b) : Anticommute₂ b a := by
  unfold Anticommute₂ at *; rw [h, neg_neg]
theorem Anticommute₂.sl {a b : SpinorMatrix R n} (h : Anticommute₂ a b) (s : R) : Anticommute₂ (s • a) b := by
  unfold Anticommute₂ at *; rw [smul_mul_assoc, mul_smul_comm, h, smul_neg]
theorem Anticommute₂.sr {a b : SpinorMatrix R n} (h : Anticommute₂ a b) (s : R) : Anticommute₂ a (s • b) := (h.symm.sl s).symm
theorem Anticommute₂.nl {a b : SpinorMatrix R n} (h : Anticommute₂ a b) : Anticommute₂ (-a) b := by
  unfold Anticommute₂ at *; rw [neg_mul, mul_neg, h]
theorem Anticommute₂.nr {a b : SpinorMatrix R n} (h : Anticommute₂ a b) : Anticommute₂ a (-b) := h.symm.nl.symm
theorem Anticommute₂.of_zero {a : SpinorMatrix R n} (h : a * a = 0) : Anticommute₂ a a := by
  unfold Anticommute₂; rw [h, neg_zero]

theorem ga_false_eq_eM (i : Fin n) : ga R (i, false) = eM R i := by simp [ga]
theorem ga_true_eq_fM (i : Fin n) : ga R (i, true) = fM R i := by simp [ga]

theorem gaa (hR : Rel R n) (a : Fin n × Bool) : ga R a * ga R a = 0 := by
  obtain ⟨i, s⟩ := a
  cases s
  · rw [ga_false_eq_eM]; exact (hR.ee i i).2
  · rw [ga_true_eq_fM]; exact (hR.ff i i).2

theorem cliffordGenerator_anticommute (hR : Rel R n) (a c : Fin n × Bool) (h : a.1 ≠ c.1 ∨ a.2 = c.2) : Anticommute₂ (ga R a) (ga R c) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨k, t⟩ := c
  unfold Anticommute₂
  cases s <;> cases t <;> simp only [ga_false_eq_eM, ga_true_eq_fM]
  · exact eq_neg_of_add_eq_zero_left (hR.ee i k).1
  · have h1 : i ≠ k := by simpa using h
    have := hR.ef i k
    rw [if_neg h1] at this
    exact eq_neg_of_add_eq_zero_left this
  · have h1 : k ≠ i := by
      have : i ≠ k := by simpa using h
      exact this.symm
    have := hR.ef k i
    rw [if_neg h1] at this
    exact eq_neg_of_add_eq_zero_right this
  · exact eq_neg_of_add_eq_zero_left (hR.ff i k).1

theorem cliffordGenerator_anticommutator_eq_one (hR : Rel R n) (i : Fin n) : ga R (i, false) * ga R (i, true) + ga R (i, true) * ga R (i, false) = 1 := by
  rw [ga_false_eq_eM, ga_true_eq_fM]
  simpa using hR.ef i i

theorem gap (hR : Rel R n) (a : Fin n × Bool) : Anticommute₂ (pM R n) (ga R a) := by
  obtain ⟨i, s⟩ := a
  unfold Anticommute₂
  cases s
  · rw [ga_false_eq_eM]; exact (hR.pm.2 i).1
  · rw [ga_true_eq_fM]; exact (hR.pm.2 i).2

abbrev PositiveRootMonoid (R : Type) [CommRing R] (n : ℕ) (d : Bool) (τ : ℤ) : Submonoid (SpinorGL R n) :=
  Submonoid.closure {g | ∃ a' b' y', IsPositiveRoot d τ a' b' ∧ g = ro a' b' y'}

theorem rootElement_mem_positiveRootMonoid {τ : ℤ} {a : Fin n × Bool} {b} (h : IsPositiveRoot d τ a b) (y : R) : ro a b y ∈ PositiveRootMonoid R n d τ :=
  Submonoid.subset_closure ⟨a, b, y, h, rfl⟩

theorem rootElement_val (hT : Rot R n d) {a : Fin n × Bool} {b} (h : IsRoot₂ d a b) (y : R) : (ro a b y).val = 1 + (y • ga R a) * gb R b := by
  rw [(hT.val a b y h).1, smul_mul_assoc]

theorem concl (u g h : SpinorGL R n) (H : u.val * g.val = h.val * u.val) : u * g * u⁻¹ = h := by
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext H

theorem smul_comm' {u A : SpinorMatrix R n} (h : u * A = A * u) (y : R) : u * (y • A) = (y • A) * u := by
  rw [mul_smul_comm, smul_mul_assoc, h]

theorem fixed (hT : Rot R n d) {τ : ℤ} {a : Fin n × Bool} {b} (hP : IsPositiveRoot d τ a b) (y : R) (u : SpinorGL R n)
    (hA : u.val * ga R a = ga R a * u.val) (hB : u.val * gb R b = gb R b * u.val) : u * ro a b y * u⁻¹ ∈ PositiveRootMonoid R n d τ := by
  rw [concl u _ (ro a b y) (by rw [rootElement_val hT hP.1]; exact mul_one_add_mul_of_intertwines (smul_comm' hA y) hB)]
  exact rootElement_mem_positiveRootMonoid hP y

theorem wt_t (τ : ℤ) (i : Fin n) : wt τ (i, true) = -wt τ (i, false) := by simp [wt]

theorem Ps_swap {τ : ℤ} {a c : Fin n × Bool} (h : IsPositiveRoot d τ a (some c)) : IsPositiveRoot d τ c (some a) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · exact fun e => h1 e.symm
  · simp only [Option.elim] at h2 ⊢
    linarith

end GeneralLinearForms.Proofs₂.SpinorCommutation

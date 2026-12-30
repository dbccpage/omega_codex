import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.UnitaryCharacters
open Filter Matrix Polynomial
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower IsFunctor)
open SteinbergRankThree.Full.Input (Mean mean_const mean_mul)
open Automorphic (IsChar)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {φ ψ χ ξ : Γ → ℂ}
variable {d e : ℕ}
open UnitaryCharacterTheory

theorem eff_via (ρ : Param Γ n) {Φ} (h : IsFunctor Φ) : Eff (via Φ ρ) := by
  obtain ⟨m, σ, e⟩ := functor ρ h
  exact ⟨m, (isChar_traceCharacter σ).of_eq rfl fun g => by rw [via, ← e, trc, trace_eq_sum_roots_charpoly]⟩
theorem effective_powerCharacter (b : Bool) (k : ℕ) (ρ : Param Γ n) : Eff (pw b k ρ) :=
  eff_via ρ (by cases b; exacts [LanglandsGroupTheory.Forms.isFunctor_exterior k, LanglandsGroupTheory.Forms.isFunctor_symmetric k])
theorem Eff.pow (h : Eff φ) (k : ℕ) : Eff (φ ^ k) := by
  induction k with
  | zero => simpa using eff_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem Eff.congr (h : Eff φ) (e : φ = ψ) : Eff ψ := e ▸ h
theorem dim_unique (a : IsChar d φ) (b : IsChar e φ) : d = e := by exact_mod_cast a.map_one.symm.trans b.map_one
theorem Eff.isChar (h : Eff φ) (e : φ 1 = d) : IsChar d φ := by
  obtain ⟨c, h⟩ := h
  obtain rfl : c = d := by exact_mod_cast h.map_one.symm.trans e
  exact h
theorem Eff.eq_zero (h : Eff φ) (e : φ 1 = 0) : φ = 0 := eq_zero_of_isChar (h.isChar (by simpa using e))
theorem Irred.pos (h : Irred φ) (a : IsChar d φ) : 0 < d := Nat.pos_of_ne_zero fun z => ne_zero h (eq_zero_of_isChar (z ▸ a))
theorem line_mul_star (h : IsChar 1 ξ) : ξ * star ξ = 1 := funext fun g => by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_eq g]
theorem line_ne_zero (h : IsChar 1 ξ) (g : Γ) : ξ g ≠ 0 := fun z => by simpa [z] using h.norm_eq g
theorem line_conj (h : IsChar 1 ξ) (g : Γ) : conj (ξ g) = (ξ g)⁻¹ := eq_inv_of_mul_eq_one_right (congrFun (line_mul_star h) g)
theorem line_mul (a : IsChar 1 ξ) (b : IsChar 1 χ) : IsChar 1 (ξ * χ) := a.mul b
theorem irred_line (h : IsChar 1 ξ) : Irred ξ := ⟨⟨1, h⟩, by rw [line_mul_star h]; exact mean_const (1 : ℂ)⟩
theorem irred_one : Irred (1 : Γ → ℂ) := irred_line Automorphic.isChar_one
theorem Irred.star (h : Irred φ) : Irred (star φ) := ⟨h.1.star, by rw [star_star, mul_comm]; exact h.2⟩
theorem Irred.twist (h : Irred φ) (a : IsChar 1 ξ) : Irred (φ * ξ) :=
  ⟨h.1.mul ⟨1, a⟩, by rw [star_mul', mul_mul_mul_comm, line_mul_star a, mul_one]; exact h.2⟩
theorem isChar_twist (h : IsChar d φ) (a : IsChar 1 ξ) : IsChar d (φ * ξ) := (h.mul a).of_eq (mul_one d) fun _ => rfl
theorem Irred.le_iff (a : Irred φ) (b : Eff ψ) : Eff (ψ - φ) ↔ ip φ ψ ≠ 0 := by
  rw [← Nat.one_le_iff_ne_zero, le_innerProduct_iff_effective_sub a b, one_nsmul]
theorem Irred.le_add (a : Irred φ) (b : Eff ψ) (c : Eff χ) (h : Eff (ψ + χ - φ)) : Eff (ψ - φ) ∨ Eff (χ - φ) := by
  rw [a.le_iff (b.add c), innerProduct_add_right a.1 b c] at h
  rw [a.le_iff b, a.le_iff c]; omega
theorem Irred.eq_of_le (a : Irred φ) (b : Irred ψ) (h : Eff (ψ - φ)) : φ = ψ := eq_of_innerProduct_ne_zero a b ((a.le_iff b.1).1 h)
theorem dim_sub (a : IsChar d ψ) (b : IsChar e φ) (h : Eff (φ - ψ)) : ∃ c, IsChar c (φ - ψ) ∧ c + d = e :=
  have ⟨c, h⟩ := h; ⟨c, h, dim_unique (h.add a) (by simpa using b)⟩
theorem dim_le (a : IsChar d ψ) (b : IsChar e φ) (h : Eff (φ - ψ)) : d ≤ e := by
  obtain ⟨c, -, rfl⟩ := dim_sub a b h; omega
theorem eq_of_le (a : IsChar d ψ) (b : IsChar d φ) (h : Eff (φ - ψ)) : ψ = φ := by
  obtain ⟨c, h, k⟩ := dim_sub a b h
  obtain rfl : c = 0 := by omega
  exact (sub_eq_zero.1 (eq_zero_of_isChar h)).symm
theorem Eff.trans (a : Eff (φ - ψ)) (b : Eff (ψ - χ)) : Eff (φ - χ) := (a.add b).congr (by ring)
theorem Eff.exists_le (h : Eff φ) (z : φ ≠ 0) : ∃ ψ, Irred ψ ∧ Eff (φ - ψ) := by
  obtain ⟨s, i, rfl⟩ := split h
  induction s using Multiset.induction_on with
  | empty => simp at z
  | cons ψ s _ => exact ⟨ψ, i ψ (by simp), by simpa using eff_sum fun χ m => (i χ (Multiset.mem_cons_of_mem m)).1⟩
theorem UnitaryCharacterTheory.innerProduct_mul_left : ip (φ * χ) ψ = ip φ (star χ * ψ) := innerProduct_congr₂ (by rw [star_mul', star_star, mul_assoc])
theorem Irred.flip (a : Irred φ) (b : Irred ψ) (c : Eff χ) (h : Eff (χ * ψ - φ)) : Eff (Star.star χ * φ - ψ) := by
  rw [a.le_iff (c.mul b.1), innerProduct_comm₃ a.1 (c.mul b.1), mul_comm, innerProduct_mul_left] at h
  exact (b.le_iff (c.star.mul a.1)).2 h
theorem Irred.eff_ad (a : Irred φ) : Eff (φ * Star.star φ - 1) := by
  have := a.star.flip irred_one a.star.1 (by simpa using eff_zero)
  rwa [star_star] at this
theorem Irred.ip_one_mul_star_sub_one (a : Irred φ) : ip 1 (φ * Star.star φ - 1) = 0 := by
  have h := innerProduct_add_right eff_one a.eff_ad eff_one
  rw [sub_add_cancel, innerProduct_self_of_irred irred_one, mul_comm, ← innerProduct_mul_left, one_mul, innerProduct_self_of_irred a, mul_comm] at h
  omega
theorem Irred.twists (a : Irred φ) (x : IsChar 1 ξ) (h : Eff (φ * Star.star φ - 1 - ξ)) : Twists φ := by
  refine ⟨ξ, x, ?_, ?_⟩
  · rintro rfl
    exact (irred_one.le_iff a.eff_ad).1 h a.ip_one_mul_star_sub_one
  · have := (irred_line x).flip a a.star.1 ((h.add eff_one).congr (by ring))
    rw [star_star] at this
    exact (a.eq_of_le (a.twist x) this).symm
theorem exists_eig (ρ : Param Γ n) (g : Γ) : ∃ l : Fin n → ℂ, (∀ i, conj (l i) = (l i)⁻¹) ∧ (∀ i, l i ≠ 0) ∧ (ρ g).val.det = ∏ i, l i ∧
    ∀ j : ℕ, (ρ (g ^ j)).val.charpoly.roots = Finset.univ.val.map fun i => l i ^ j := by
  obtain ⟨V, l, v1, v2, e⟩ := uni_diag (ρ g)
  have u : diagonal l * (diagonal l)ᴴ = 1 := by
    have k : Vᴴ * ((ρ g).val * (ρ g).valᴴ) * V = 1 := by rw [param_mul_conjTranspose, mul_one, v1]
    rw [e] at k
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, v1, mul_one, ← mul_assoc Vᴴ V, one_mul] at k
    exact k
  have u1 : ∀ i, l i * conj (l i) = 1 := fun i => by simpa [diagonal_conjTranspose] using congrFun (congrFun u i) i
  refine ⟨l, fun i => eq_inv_of_mul_eq_one_right (u1 i), fun i => left_ne_zero_of_mul_eq_one (u1 i), ?_, fun j => ?_⟩
  · rw [e, det_mul_comm, ← mul_assoc, v1, one_mul, det_diagonal]
  · have : (ρ (g ^ j)).val = V * diagonal (fun i => l i ^ j) * Vᴴ := by
      induction j with
      | zero => simp [v2]
      | succ j ih =>
        rw [pow_succ, map_mul, Submonoid.coe_mul, ih, e]
        simp only [mul_assoc, ← mul_assoc Vᴴ V, v1, one_mul]
        rw [← mul_assoc (diagonal _), diagonal_mul_diagonal]; simp only [pow_succ]
    rw [this, roots_conj v1]
theorem traceCharacter_eq_sum_roots (ρ : Param Γ n) (g : Γ) : trc ρ g = (ρ g).val.charpoly.roots.sum := trace_eq_sum_roots_charpoly _
theorem isChar_det (ρ : Param Γ n) : IsChar 1 fun g => (ρ g).val.det :=
  Automorphic.isChar_one_iff.2 ⟨(continuous_subtype_val.comp ρ.continuous).matrix_det, fun g => CStarRing.norm_of_mem_unitary (det_of_mem_unitary (ρ g).2), fun g h => by simp⟩
end GeneralLinearForms.Cuspidal

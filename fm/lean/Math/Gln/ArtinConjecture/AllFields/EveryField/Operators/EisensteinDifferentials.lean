import Gln.ArtinConjecture.AllFields.EveryField.Operators.DifferentialsThirdKind.SeparationModP
namespace ArtinAllFields.EF.Op
open ArtinSoluble.L.Op ArtinSoluble.L.Loc ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k]

theorem exists_separate (Q : Quad p k 𝔈) (s : Bool) : ∃ (𝔭 : Periods Q) (μ : _) (j : ℕ) (h : ¬ p ∣ j), Q.IsEis s (𝔭.Ω s) μ ∧ j.Prime ∧
    ∀ (t : Pole p Unit →₀ Witt p) α, IsUnit (t α) →
    ∃ φ : k → ℤ, Good ⟨j, j, dvd_rfl, h⟩ (∅ : Set (Submodule k k)) φ ∧ ‖t.sum fun α c => (c : ℂ_[p]) * μ φ α‖ = 1 := by
  obtain ⟨𝔭, P⟩ := exists_periods Q
  have h3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt three_pos (by have := Q.seven_le; omega)
  obtain ⟨μ, E⟩ : ∃ μ, Q.IsEis s (𝔭.Ω s) μ := ⟨_, 𝔭.isEis s⟩
  refine ⟨𝔭, μ, 3, h3, E, Nat.prime_three, fun t α u => ?_⟩
  refine (DifferentialsThirdKind.separate (P s) E h3 t.support (t ·) (fun α => ArtinSoluble.Z.wittSubring_le_integers (t α).2) (Finsupp.mem_support_iff.2 u.ne_zero) fun lt => ?_).imp fun φ =>
    .imp_right (le_antisymm (ArtinSoluble.Z.wittSubring_le_integers ((Witt p).sum_mem fun α _ => mul_mem (t α).2 (E.witt φ α))))
  obtain ⟨v, e⟩ := u.exists_right_inv
  exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt (ArtinSoluble.Z.wittSubring_le_integers v.2)).ne (by rw [← norm_mul, ← Subring.coe_mul, e]; simp)

end ArtinAllFields.EF.Op

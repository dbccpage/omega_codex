import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.TestValues
import Gln.GaussianModel.Cohomology.Classes.Product.Defs

namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent
open RamanujanBound (copyAlong)
open scoped TensorProduct
variable {k R W : Type} [Field k] [OpField R] [Algebra k R] [Ring W] [Algebra k W] {ι κ : Type} [Fintype ι] [Fintype κ]

variable (k R ι κ) in
omit [Algebra k R] in
theorem exists_units : ∃ (u : ι → κ → R) (c : ℝ), c ≠ 0 ∧ ∀ (N : NeumannAlg k) (φ : R →+* N) (D : Matrix ι κ N),
    (∀ a i j, Commute (φ a) (D i j)) → ‖∑ i, ∑ j, φ (u i j) * D i j‖ = c * mrank D := by
  classical
  obtain ⟨E, mul, -, rank⟩ := exists_matrix_units R (Option (ι ⊕ κ))
  refine ⟨fun i j => E (some (.inl i)) (some (.inr j)), ‖E none none‖, by rw [rank]; positivity, fun N φ D c => ?_⟩
  have e (a b d i j) : φ a * (φ b * D i j) * φ d = φ (a * b * d) * D i j := by simp only [map_mul, mul_assoc, (c d i j).eq]
  have one {A : Type} [Ring A] [Norm A] [Neumann A] (a : A) : ‖a‖ = mrank (.of fun _ _ : Unit => a) := by simp [mrank_unique]
  rw [one, one, ← mrank_kronecker φ _ c]
  have le {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {A : Matrix α β N} {B : Matrix γ δ N} (U : α → γ → R) (V : δ → β → R)
      (h : ∀ a b, ∑ d, ∑ c, φ (U a c) * B c d * φ (V d b) = A a b) : mrank A ≤ mrank B := by
    rw [show A = (Matrix.of U).map φ * B * (Matrix.of V).map φ by ext; simp [Matrix.mul_apply, Finset.sum_mul, h]]
    exact (mrank_mul_le_left ..).trans (mrank_mul_le_right ..)
  refine le_antisymm (le (fun _ i => E (some (.inl i.2)) none) (fun j _ => E none (some (.inr j.2))) fun _ _ => ?_)
    (le (fun i _ => E none (some (.inl i.2))) (fun _ j => E (some (.inr j.2)) none) fun _ _ => ?_)
  · rw [Finset.sum_comm]; simp [Fintype.sum_prod_type, e, mul, -map_mul]
  · simp [Finset.mul_sum, Finset.sum_mul, e, mul, -map_mul, apply_ite φ]

theorem exists_value (z : R ⊗[k] W) : ∃ x, ∀ (N : NeumannAlg k) (P : Pairing k R W N), value x P.left P.right = P.both z :=
  (TensorProduct.exists_finset z).imp fun _ e _ _ => by simp [e, value, Pairing.both]

theorem exists_operator (d : Matrix ι κ (R ⊗[k] W)) : ∃ (x : Finset (R × W)) (c : ℝ), c ≠ 0 ∧
    ∀ (N : NeumannAlg k) (P : Pairing k R W N), ‖value x P.left P.right‖ = c * mrank (d.map P.both) := by
  choose t ht using fun i j => exists_value (d i j)
  obtain ⟨u, c, n, h⟩ := exists_units k R ι κ
  obtain ⟨x, e⟩ := exists_value (∑ i, ∑ j, ∑ p ∈ t i j, (copyAlong TestsBoundedBy.even (u i j) * copyAlong TestsBoundedBy.odd p.1) ⊗ₜ[k] p.2)
  refine ⟨x, c, n, fun N P => ?_⟩
  rw [show d.map P.both = .of fun i j => value (t i j) P.left P.right by ext; simp [ht], ← mrank_value_copy P TestsBoundedBy.odd, e,
    ← h N (P.left.toRingHom.comp (copyAlong TestsBoundedBy.even))]
  · simp [Pairing.both, value, Finset.mul_sum, mul_assoc]
  · exact fun a _ _ => .sum_right _ _ _ fun p _ => (((Pairing.sites k R).commute a p.1).map P.left).mul_right (P.commute ..)

end GaussianCohomology.DeFinettiTheory

import Gln.GaussianModel.Cohomology.Motive.FieldExtension
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R S : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] {X Y : Variety k} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth]

def SquaresLE (G : CorrespondenceSpace X X R) (M : ℝ) : Prop :=
  ∀ (L : Type) [OpField L] [Algebra k L] (φ : R →ₒ[k] L) (w : ClassSpace X L), ‖w‖ ≤ 1 → map φ.alg G ⬝ (w ⊠ w) ≤ M

def IsCov (c : CorrespondenceSpace X X R) : Prop := ∃ C ≥ (0 : ℝ), ∀ G M, SquaresLE G M → c ⬝ G ≤ C * M

variable {G c c' : CorrespondenceSpace X X R} {M r : ℝ}

theorem SquaresLE.nonneg (h : SquaresLE G M) : 0 ≤ M := by simpa using h R (.id k R) 0 (by simp)

theorem SquaresLE.le (h : SquaresLE G M) (φ : R →ₒ[k] S) (w : ClassSpace X S) : map φ.alg G ⬝ (w ⊠ w) ≤ M * ‖w‖ ^ 2 := by
  obtain rfl | n := eq_or_ne w 0; · simp
  have := h S φ (‖w‖⁻¹ • w) (by simp [norm_smul, n])
  grw [← this]; apply le_of_eq; simp; field_simp

theorem SquaresLE.map (h : SquaresLE G M) (φ : R →ₒ[k] S) : SquaresLE (map φ.alg G) M := fun L _ _ ψ => by simpa using h L (ψ.comp φ)

namespace IsCov

protected theorem zero : IsCov (0 : CorrespondenceSpace X X R) := ⟨0, le_rfl, by simp⟩

protected theorem add : IsCov c → IsCov c' → IsCov (c + c') := fun ⟨C, p, h⟩ ⟨C', p', h'⟩ =>
  ⟨C + C', by positivity, fun G M s => by simpa [add_mul] using add_le_add (h G M s) (h' G M s)⟩

protected theorem sum {ι : Type*} {s : Finset ι} {c : ι → CorrespondenceSpace X X R} (h : ∀ i ∈ s, IsCov (c i)) : IsCov (∑ i ∈ s, c i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

protected theorem smul (h : IsCov c) (q : 0 ≤ r) : IsCov (r • c) := let ⟨C, p, h⟩ := h
  ⟨r * C, by positivity, fun G M s => by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (h G M s) q⟩

theorem dot_nonneg (h : IsCov c) (p : ∀ (L : Type) [OpField L] [Algebra k L] (φ : R →ₒ[k] L) (w : ClassSpace X L), 0 ≤ map φ.alg G ⬝ (w ⊠ w)) : 0 ≤ c ⬝ G := by
  obtain ⟨C, -, h⟩ := h
  simpa using h (-G) 0 fun L _ _ φ w _ => by simpa using p L φ w

theorem of_imitates {c' : CorrespondenceSpace X X S} (h : IsCov c') (φ : R →ₒ[k] S) (e : ∀ G, c ⬝ G = c' ⬝ map φ.alg G) : IsCov c := let ⟨C, p, h⟩ := h
  ⟨C, p, fun G _ s => e G ▸ h _ _ (s.map φ)⟩

theorem square (x : ClassSpace X R) : IsCov (x ⊠ x) := ⟨‖x‖ ^ 2, by positivity, fun G M s => by simpa [mul_comm, dot_comm G] using s.le (.id k R) x⟩

theorem of_map (φ : R →ₒ[k] S) (h : IsCov (map φ.alg c)) : IsCov c := h.of_imitates φ (by simp)

theorem nonneg (h : IsCov c) (x : ClassSpace X R) : 0 ≤ c ⬝ (x ⊠ x) := h.dot_nonneg (by simp [mul_self_nonneg])

theorem conj (h : IsCov c) (φ : CorrespondenceSpace X Y R) : IsCov (φ ⊚ c ⊚ φᵀ) := by
  obtain ⟨C, p, h⟩ := h
  obtain ⟨D, q, d⟩ := exists_norm_app_le X Y
  refine ⟨C * (D * ‖φ‖) ^ 2, by positivity, fun G M s => ?_⟩
  rw [← app_tensor, app_dot, mul_assoc]
  refine h _ _ fun L _ _ ψ w l => ?_
  have := s.nonneg
  grw [map_app, app_dot, show app (map ψ.alg (φ ⊛ φ)ᵀ)ᵀ (w ⊠ w) = app (map ψ.alg φ) w ⊠ app (map ψ.alg φ) w by simp, s.le, d, l, norm_map_le]
  simp [mul_comm]

end IsCov
end GaussianCohomology

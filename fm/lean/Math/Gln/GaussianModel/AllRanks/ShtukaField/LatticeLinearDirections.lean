import Gln.GaussianModel.AllRanks.ShtukaField.StableLattices
import Gln.GaussianModel.AllRanks.ShtukaField.Embedding

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix NumberField

local notation "Qbar" => AlgebraicClosure ℚ

variable {n : ℕ} [HasField n] {g h : GL (Fin n) 𝔸} {α : Fin n → Qbar}

def linearAt (g : GL (Fin n) 𝔸) : Submodule Qbar (Fin n → Qbar) where
  carrier := {α | ∀ c, α ᵥ* (multAt g c).map (↑) = embeddingInAlgebraicClosure₂ n c • α}
  zero_mem' := by simp
  add_mem' a b c := by rw [add_vecMul, a c, b c, smul_add]
  smul_mem' _ _ a c := by rw [smul_vecMul, a c, smul_comm]

theorem mem_linearAt : α ∈ linearAt g ↔ ∀ c, α ᵥ* (multAt g c).map (↑) = embeddingInAlgebraicClosure₂ n c • α := .rfl

attribute [irreducible] linearAt

abbrev intDir (α : Fin n → 𝓞 (Fld n)) : Fin n → Qbar := fun i => embeddingInAlgebraicClosure₂ n (α i)

theorem fieldEmb_mem_linearAt_iff {α : Fin n → Fld n} : (fun i => embeddingInAlgebraicClosure₂ n (α i)) ∈ linearAt g ↔ ∀ c, α ᵥ* (multAt g c).map (↑) = c • α := by
  have : Function.Injective (embeddingInAlgebraicClosure₂ n) := RingHom.injective (embeddingInAlgebraicClosure₂ n : Fld n →+* Qbar)
  simp only [mem_linearAt, funext_iff]
  refine forall₂_congr fun c i => .trans ?_ this.eq_iff
  simp [vecMul, dotProduct]

theorem linearAt_mul_left (m : h ∈ linearGL n) : linearAt (h * g) = linearAt g := by ext; simp only [mem_linearAt, multAt_mul_left m]

theorem linearAt_of_mem (m : h ∈ linearGL n) : linearAt h = linearAt 1 := by simpa using linearAt_mul_left (g := 1) m

@[simp] theorem linearAt_shrink (X : ℝ) : linearAt (shrink n X) = linearAt 1 := linearAt_of_mem (shrink_mem X)

omit [HasField n] in
theorem map_cast_mul {K : Type*} [Field K] [CharZero K] (A B : Matrix (Fin n) (Fin n) ℚ) : ((A * B).map (↑) : Matrix _ _ K) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom K)

theorem vecMul_mem_linearAt (a : α ∈ linearAt g) {A : Matrix (Fin n) (Fin n) ℚ} (e : ∀ c, A * multAt h c = multAt g c * A) : α ᵥ* A.map (↑) ∈ linearAt h :=
  mem_linearAt.2 fun c => by rw [vecMul_vecMul, ← map_cast_mul, e, map_cast_mul, ← vecMul_vecMul, mem_linearAt.1 a, smul_vecMul]

theorem IsStable.vecMul_mem (s : IsStable g) (a : α ∈ linearAt g) (γ : GL (Fin n) ℚ) : α ᵥ* γ.1.map (↑) ∈ linearAt (g * ratGL γ) :=
  vecMul_mem_linearAt a fun c => by rw [s.multAt_mul_rat, mul_assoc, Units.mul_inv_cancel_left]

theorem IsStable.mul_multAt_of_real (s : IsStable g) (s' : IsStable h) {A : Matrix (Fin n) (Fin n) ℚ} (e : (realGL g).1 * A.map (↑) = (realGL h).1) (c) :
    A * multAt h c = multAt g c * A := map_injective (Rat.cast_injective (α := ℝ)) <| (realGL g).isUnit.mul_right_injective <| by
  simp only [map_cast_mul, ← mul_assoc, e, s.real_mul_multAt, s'.real_mul_multAt]; rw [mul_assoc, e]

theorem exists_coords (g : GL (Fin n) 𝔸) : ∃ (e : (Fin n → ℚ) ≃ₗ[ℚ] Fin (frank n) → Fld n) (B : Fin (frank n) → Fin n → 𝓞 (Fld n)),
    (∀ c t, e (multAt g c *ᵥ t) = c • e t) ∧ ∀ i j, B i j = e (Pi.single j 1) i := by
  obtain ⟨γ, e⟩ := exists_intertwiner (multAt g)
  let f := (GeneralLinearGroup.toLin γ⁻¹).toLinearEquiv.trans (restrictionCoordinates n).symm
  have val (t) : f t = (restrictionCoordinates n).symm (γ⁻¹.1 *ᵥ t) := rfl
  obtain ⟨N, z, int⟩ := exists_integral_multiples ℤ ℚ (Set.finite_range fun p : _ × _ => f (Pi.single p.2 1) p.1).toFinset
  refine ⟨f.trans (.smulOfNeZero ℚ _ N (by simpa)), fun i j => ⟨_, int _ ((Set.Finite.mem_toFinset _).2 ⟨(i, j), rfl⟩)⟩, fun c t => ?_,
    fun i j => (Int.cast_smul_eq_zsmul ℚ ..).symm⟩
  have : γ⁻¹.1 * multAt g c = mult n c * γ⁻¹.1 := by rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, e, Units.inv_mul_cancel_left]
  change (N : ℚ) • f _ = c • (N : ℚ) • f t
  rw [val, val, mulVec_mulVec, this, ← mulVec_mulVec, restrictionCoordinates_symm_mult, smul_comm]

theorem exists_basis_linearAt (g : GL (Fin n) 𝔸) : ∃ B : Fin (frank n) → Fin n → 𝓞 (Fld n), (∀ i, intDir (B i) ∈ linearAt g) ∧
    (∀ α ∈ linearAt g, ∃ a : Fin (frank n) → Qbar, ∑ i, a i • intDir (B i) = α) ∧ ∀ t : Fin n → ℚ, t ≠ 0 → ∃ i, ∑ j, t j * intDir (B i) j ≠ 0 := by
  obtain ⟨e, B, lin, b⟩ := exists_coords g
  have sum (t i) : ∑ j, t j * (B i j : Fld n) = e t i := by
    conv_rhs => rw [pi_eq_sum_univ' t]
    simp [b, Rat.smul_def]
  refine ⟨B, fun i => fieldEmb_mem_linearAt_iff.2 fun c => funext fun j => ?_, fun α a => ?_, fun t z => ?_⟩
  · have := sum (multAt g c *ᵥ Pi.single j 1) i
    rw [lin] at this; simpa [vecMul, dotProduct, mul_comm, b] using this
  · let φ := Fintype.linearCombination ℚ α
    have val (t) : φ t = α ⬝ᵥ (Rat.cast <| t ·) := by simp [φ, Fintype.linearCombination_apply, dotProduct, Rat.smul_def, mul_comm]
    have smul (c x) : φ (e.symm (c • x)) = embeddingInAlgebraicClosure₂ n c * φ (e.symm x) := by
      obtain ⟨t, rfl⟩ := e.surjective x
      rw [← lin, e.symm_apply_apply, e.symm_apply_apply, val, val, ← smul_eq_mul, ← smul_dotProduct, ← mem_linearAt.1 a, ← dotProduct_mulVec]
      exact congrArg _ (funext ((Rat.castHom Qbar).map_mulVec _ _))
    refine ⟨fun i => φ (e.symm (Pi.single i 1)), funext fun j => ?_⟩
    have := congrArg (φ <| e.symm ·) (pi_eq_sum_univ' (e (Pi.single j 1)))
    simp only [map_sum, smul, e.symm_apply_apply, ← b] at this
    simpa [mul_comm, φ] using this.symm
  · obtain ⟨i, z⟩ := Function.ne_iff.1 (e.map_ne_zero_iff.2 z)
    exact ⟨i, by simpa [← sum] using (map_ne_zero (embeddingInAlgebraicClosure₂ n)).2 z⟩

end Grand.Far

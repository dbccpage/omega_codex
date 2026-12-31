import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortPoint
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeLinearDirections
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

namespace Grand.Pencil
open Finset Matrix NumberField Far

local notation "Qbar" => AlgebraicClosure ℚ

variable (n : ℕ) [HasField n]

variable {n} in
theorem mem_linearAt_iff {α : Fin n → Qbar} : α ∈ linearAt (1 : GL (Fin n) 𝔸) ↔ IsLinDir n α := by
  have e c (t : Fin n → ℚ) : ∑ i, (mult n c *ᵥ t) i • α i = ∑ i, t i • (α ᵥ* (mult n c).map (↑)) i := by
    simp only [mulVec, vecMul, dotProduct, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, sum_mul, mul_sum, Matrix.map_apply]
    rw [sum_comm]; congr! 2; ring
  simp only [mem_linearAt, multAt_one, isLinDir_iff, e, algebraMap_eq_fieldEmb]
  exact forall_congr' fun c => ⟨fun h t => by simp [h, mul_sum], fun h => funext fun i => by simpa [Pi.single_apply] using h (Pi.single i 1)⟩

theorem exists_short_linear : ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : (Fin n → Qbar) → ℝ} {ν ε : ℝ}, 1 ≤ ν → (Steady ν ε fun β => f (linDir n β)) →
    ∀ a ∈ linearAt (1 : GL (Fin n) 𝔸), ∀ T : Finset (Fin n → ℤ), #T ≤ ν → (∀ t ∈ T, a ⬝ᵥ (t ·) ≠ 0) →
      ∃ α : Fin n → 𝓞 (Fld n), intDir α ∈ linearAt (1 : GL (Fin n) 𝔸) ∧ f (intDir α) ≤ f a + frank n * ε ∧ (∀ t ∈ T, α ⬝ᵥ (t ·) ≠ 0) ∧
        ∀ i, house (α i : Fld n) ^ n ≤ C * ν ^ (frank n - 1) := by
  classical
  obtain ⟨C, one, short⟩ := exists_short_over (Fld n) (frank n)
  obtain ⟨B, le⟩ := Finite.exists_le fun a => house (latticeDenominator n * fieldBasis n a) ^ n
  refine ⟨max B 1 * C, one_le_mul_of_one_le_of_one_le le_sup_right one, fun {f ν ε} ν1 st a lin T card z => ?_⟩
  obtain ⟨a, rfl⟩ := mem_linearAt_iff.1 lin
  have dot (β : Fin (frank n) → Qbar) (t : Fin n → ℤ) : linDir n β ⬝ᵥ (t ·) = β ⬝ᵥ fun i => embeddingInAlgebraicClosure₂ n ((restrictionCoordinates n).symm (t ·) i) := by
    simpa [dotProduct, Rat.smul_def, mul_comm, algebraMap_eq_fieldEmb] using sum_linDir n ((restrictionCoordinates n).symm (t ·)) β
  obtain ⟨β, low, ne, size⟩ := short (embeddingInAlgebraicClosure₂ n : Fld n →+* Qbar) ν1 st a (T.image fun t => (restrictionCoordinates n).symm (t ·)) (by grw [card_image_le, card])
    (forall_mem_image.2 fun t m => dot a t ▸ z t m)
  let α (i) : 𝓞 (Fld n) := ⟨_, latticeDenominator_basis n ((restrictionIndexEquiv n).symm i).2⟩ * β ((restrictionIndexEquiv n).symm i).1
  have val i : (α i : Fld n) = latticeDenominator n * fieldBasis n ((restrictionIndexEquiv n).symm i).2 * β ((restrictionIndexEquiv n).symm i).1 := rfl
  have e : intDir α = linDir n ((latticeDenominator n : Qbar) • fun i => embeddingInAlgebraicClosure₂ n (β i)) := funext fun i => by
    rw [intDir, val, linDir_apply, algebraMap_eq_fieldEmb]; simp; ring
  have d : (latticeDenominator n : Qbar) ≠ 0 := NeZero.ne _
  refine ⟨α, mem_linearAt_iff.2 ⟨_, e.symm⟩, e ▸ (st.smul _ d).trans_le low, fun t m z => ne _ (mem_image_of_mem _ m) ?_, fun i => ?_⟩
  · have : intDir α ⬝ᵥ (t ·) = 0 := by simpa [dotProduct] using congrArg (fun x => embeddingInAlgebraicClosure₂ n (algebraMap _ _ x)) z
    rw [e, dot, smul_dotProduct, smul_eq_zero_iff_right d] at this
    exact (map_eq_zero (embeddingInAlgebraicClosure₂ n)).1 (by simpa only [dotProduct, map_sum, map_mul] using this)
  · rw [val, mul_assoc _ C]
    refine (pow_le_pow_left₀ (house_nonneg _) (house_mul_le ..) n).trans ((mul_pow ..).trans_le ?_)
    exact mul_le_mul ((le _).trans le_sup_left) (by simpa only [fieldRank_mul_finrank] using size _) (pow_nonneg (house_nonneg _) _) (by positivity)

end Grand.Pencil

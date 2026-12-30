import Gln.GaussianModel.AllRanks.Chart.Decay.IntegralBasis
import Gln.GaussianModel.AllRanks.Chain.Structure

noncomputable section
namespace Grand.Tube
open 𝔸 NumberField
open Matrix hiding vec single
open Multiplies (basis den map_basis)

variable (n : ℕ) [HasField n]

theorem Multiplies.multIn_vec (a x y) : multIn n 𝔸 a *ᵥ vec x y = vec (.toLp 2 (multIn n ℝ a *ᵥ x)) (multIn n 𝔸f a *ᵥ y) := by
  rw [← map_multIn n (.fst ℝ 𝔸f), ← map_multIn n (.snd ℝ 𝔸f)]
  exact funext fun i => Prod.ext ((RingHom.fst ℝ 𝔸f).map_mulVec (multIn n 𝔸 a) (vec x y) i) ((RingHom.snd ℝ 𝔸f).map_mulVec (multIn n 𝔸 a) (vec x y) i)

theorem Multiplies.isIntegral (i) : IsIntegral ℤ (den n • fieldBasis n i) := by
  refine (isIntegral_algHom_iff ((mult n).restrictScalars ℤ) (mult_injective n)).1 ?_
  convert (Matrix.isIntegral (basis n i)).map (Algebra.ofId ℤ ℚ).mapMatrix
  exact (multIn_rat n ▸ map_basis n ℚ i).symm

theorem exists_multiplies : ∃ K ≥ 1, ∀ c : Chain n, c.IsFixed → Multiplies (basis n) K c := by
  obtain ⟨K₁, h₁⟩ := Finite.exists_le fun p : InfinitePlace (Fld n) × _ => p.1 (den n • fieldBasis n p.2) ^ 2
  obtain ⟨K₂, h₂⟩ := Finite.exists_le fun i => ∑ k, ofInt (basis n i) k ⬝ᵥ ofInt (basis n i) k
  obtain ⟨K, d, l₁, l₂⟩ := directed_of₃ (· ≤ ·) (fdeg n : ℝ) K₁ K₂
  have o := (Nat.one_le_cast.2 (fieldDegree_pos n)).trans d
  have norm (i x) : (ofInt (basis n i) *ᵥ x) ⬝ᵥ (ofInt (basis n i) *ᵥ x) ≤ K * (x ⬝ᵥ x) :=
    (Finset.sum_le_sum fun k _ => (sq _).ge.trans (dot_sq_le_dot (ofInt (basis n i) k) x)).trans
      ((Finset.sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right ((h₂ i).trans l₂) (dot_nonneg x)))
  refine ⟨K, o, fun c h => ⟨o, by simpa, norm, fun i x y m => ?_, fun i M _ t x y s _ m => ?_, fun s => ?_⟩⟩ <;> simp only [ofInt, map_basis] at norm ⊢
  · exact Multiplies.multIn_vec n .. ▸ h.mult_mem_core _ m
  · exact Multiplies.multIn_vec n .. ▸ h.int_mem_group M s ⟨_, Multiplies.isIntegral n i⟩ m
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  obtain ⟨ρ, L⟩ := h.exists_isLinear k
  have le (i) := (h₁ (c.place, i)).trans l₁
  refine ⟨j, b, k, fun i ξ => ?_, fun i u => ?_⟩
  · rw [← mulVec_transpose, ← quad_conj, transpose_transpose, L.q'_eq, quad_smul]
    exact mul_le_mul_of_nonneg_right (le i) (quad_nonneg b.q'_nonneg ξ)
  have m := Multiplies.mulVec_mem (basis n i) ((b.fin_mem_lattice (t := (u ·)) (d := 1)).2 ⟨u, by simp⟩)
  rw [map_basis, ← L.fin_eq, b.fin_mem_lattice] at m
  simp only [one_mul] at m
  refine m.imp fun v e => ⟨by rw [← e, L.fin_eq], fun a => ?_⟩
  rw [show pt v = (ρ (den n • fieldBasis n i)).map (algebraMap ℚ ℝ) *ᵥ pt u by
    generalize ρ _ = P at e; ext k; simpa [mulVec, dotProduct] using congr((($e k : ℚ) : ℝ)).symm]
  refine Multiplies.form_le (b.flow a).q_nonneg (b.flow a).q'_nonneg ((smul_ne_zero (Multiplies.den_ne_zero n) ((fieldBasis n).ne_zero i)).isUnit.map _)
    (le i) (norm i) (L.g_mul _) ?_ ?_ _ <;> simp only [BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, L.q_eq, L.q'_eq] <;> apply smul_comm

end Grand.Tube

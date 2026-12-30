import Gln.GaussianModel.AllRanks.Growth.LatticeShape
import Gln.GaussianModel.AllRanks.Growth.Sublattice
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Defs

noncomputable section

namespace Grand.Growth
open Filter 𝔸 Matrix Far Finset NumberField
open Polynomial (aeval)
variable {n N : ℕ} [HasField n] [NeZero n] {X : ℝ} {g : GL (Fin n) 𝔸} {Θ : Matrix (Fin n) (Fin n) ℤ}

omit [NeZero n] in
theorem HasAction.sum_le (h : HasAction g Θ) (t : Fin n → ℤ) (l) (le : ∀ i, |((realGL g).1⁻¹ᵀ *ᵥ (t ·)) i| ≤ l) (i) :
    ∑ j : Fin (fdeg n), |((realGL g).1⁻¹ᵀ *ᵥ ((Θᵀ ^ j.1 *ᵥ t) ·)) i| ≤ spread n * l := by
  refine (sum_le_sum (g := fun _ => n * (genBound n * l)) fun j _ => ?_).trans (by simp [spread, mul_assoc])
  have := ((SemiconjBy.units_inv_symm_left h.real_eq).pow_right j).eq
  rw [← map_pow, ← map_pow, coe_units_inv] at this
  rw [← cast_mulVec, mulVec_mulVec, ← transpose_pow, cast_transpose, ← transpose_mul, ← this, transpose_mul, ← mulVec_mulVec]
  exact abs_dotProduct_le (le_genBound j.2.le · i) le

theorem Shaped.eventually_refines (h : Shaped X g) (ne : N ≠ 0) {α : Fin n → 𝓞 (Fld n)} (lin : intDir α ∈ linearAt g) (nz : α ≠ 0) : ∀ᶠ 𝔭 : FPrime (Fld n) in cofinite,
    ∃ M g' α', Refines N M g g' ∧ (M.det.natAbs = 𝔭.p ∧ α' ᵥ* M.map (↑) = (𝔭.p : ℕ) • α ∧ ∃ i, 𝔭.res (α' i) ≠ 0) ∧ intDir α' ∈ linearAt g' ∧
      ∀ Z > 0, Z ^ n = (𝔭.p : ℕ) * X ^ n → Shaped Z g' := by
  have det : |(realGL g).1⁻¹ᵀ.det| = density g := by rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, density_of_integral h.integral]
  obtain ⟨⟨Θ, act⟩, k, nz⟩ := And.intro (exists_hasAction h.stable h.integral) (Function.ne_iff.1 nz)
  filter_upwards [FPrime.tendsto_p.eventually ((eventually_submodule (abs_pos.1 (det ▸ density_pos g)) (one_le_spread n) act.sum_le fun _ => act.linearIndependent).and
    ((eventually_gt_atTop N).and (eventually_isSimple n))), FPrime.eventually_res nz] with 𝔭 ⟨sub, big, simple⟩ unit
  have prime := 𝔭.p.2
  have root : aeval (𝔭.res (gen n)) (genPoly n) = 0 := by rw [aeval_res, aeval_genPoly, map_zero]
  have zero : aeval Θᵀ (genPoly n) = 0 := by rw [aeval_transpose, act.aeval_eq, transpose_zero]
  have moves : aeval (cast _ Θᵀ) (cofactor (genPoly n) (𝔭.res (gen n))) *ᵥ 𝔭.res ∘ α ≠ 0 := by
    rw [cast_transpose, mulVec_aeval ((mulVec_transpose ..).trans (act.vecMul_res lin _)), eval_cofactor root]
    exact smul_ne_zero (simple _) (Function.ne_iff.2 ⟨k, unit⟩)
  have eq : aeval (cast (ZMod 𝔭.p) Θᵀ) (cofactor (genPoly n) (𝔭.res (gen n))) = ∑ j : Fin (fdeg n), (cofactor (genPoly n) (𝔭.res (gen n))).coeff j • cast _ (Θᵀ ^ j.1) := by
    rw [Polynomial.aeval_eq_sum_range' (n := fdeg n), sum_range]
    · simp only [map_pow]
    · simpa [cofactor, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _), (monic_genPoly n).natDegree_map, natDegree_genPoly] using fieldDegree_pos n
  obtain ⟨e, A, B, π, dual, dot, le⟩ := sub _ _ _ (fun z => moves (by simp only [eq, congrFun z _]; simp)) eq moves
  have eigen := vecMul_cofactor root zero e
  obtain ⟨Θ', a, b, c⟩ := dual.exists_action eigen
  have abs : Bᵀ.det.natAbs = 𝔭.p := dual.transpose.det_eq
  obtain ⟨m, i, comm, r⟩ := ((Similar.transpose (dual.exists_intertwiner eigen c a b zero (dual.aeval_eq_zero a zero) (simple _))).symm prime).exists_refines (M := Bᵀ) (N := N) prime
    (by rw [← transpose_mul, b, transpose_mul]) (j := 1) (by rw [abs, pow_one]) (Nat.not_dvd_of_pos_of_lt (by omega) big)
  replace r := r (g * m⁻¹) (by simpa using mul_mem h.integral (inv_mem i))
  rw [inv_mul_cancel_right] at r
  have act' := act.mul_inv comm
  generalize g * m⁻¹ = g' at r act'
  refine ⟨_, g', cast _ A *ᵥ α, r, ⟨abs, ?_, (Function.ne_iff.1 dual.right).imp fun i ne => ?_⟩, act'.mem_linearAt.2 ?_, fun Z pos vol => ?_⟩
  · change _ ᵥ* (cast _ B)ᵀ = _
    rw [vecMul_transpose, mulVec_mulVec, ← map_mul, dual.mul_eq', map_zsmul, _root_.map_one, smul_mulVec, one_mulVec, natCast_zsmul]
  · rw [RingHom.map_mulVec, map_cast, dual.cast_eq, vecMulVec_mulVec]; exact mul_ne_zero ne dot
  · rw [cast_transpose, vecMul_transpose, mulVec_mulVec, ← map_mul, ← a, map_mul, ← mulVec_mulVec, cast_transpose, mulVec_transpose, act.mem_linearAt.1 lin, mulVec_smul]
  have ⟨p1, _, _⟩ : (1 : ℝ) ≤ (𝔭.p : ℕ) ∧ _ := ⟨mod_cast prime.pos, And.intro (one_le_spread n) (one_le_shape n)⟩
  have d := r.density_eq
  rw [abs] at d
  refine ⟨le_of_pow_le_pow_left₀ (NeZero.ne n) pos.le (by simpa [vol] using one_le_mul_of_one_le_of_one_le p1 (one_le_pow₀ h.one_le)), r.integral',
    by grw [d, vol, h.le_density], by grw [d, vol, h.density_le, mul_left_comm], fun i j => le_of_pow_le_pow_left₀ (NeZero.ne n) (by positivity) ?_, act'.isStable⟩
  rw [inv_eq_right_inv (B := ((realGL g).1⁻¹ᵀ * cast ℝ B)ᵀ) (by
    rw [transpose_mul, ← Matrix.mul_assoc]; exact (congrArg (· * _) r.real_eq).trans (mul_nonsing_inv _ (realGL g).det_ne_zero.isUnit))]
  calc _ ≤ _ := le j i
    _ ≤ (2 * (16 * spread n * n) ^ n) ^ n * (2 ^ n * Z ^ n) := by grw [det, h.density_le, mul_left_comm ((𝔭.p : ℕ) : ℝ), ← vol, ← le_self_pow₀ (one_le_two (α := ℝ)) (NeZero.ne n)]
    _ = _ := by rw [← mul_pow, ← mul_pow, shape]; congr 1; ring

end Grand.Growth

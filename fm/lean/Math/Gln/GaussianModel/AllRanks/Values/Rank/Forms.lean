import Gln.GaussianModel.AllRanks.Chain.Linear
import Gln.GaussianModel.AllRanks.Chain.GaussianKernel

noncomputable section

namespace Grand.Value.Rank

open Matrix Module ComplexConjugate

variable {n j : ℕ}

theorem rank_q'_le {F F' : BallForms n n} (d : Chain.SmoothedBallAction.IsDual F F') : F.q'.rank ≤ F'.q.rank := by
  have e := mul_eq_one_comm.1 d
  rw [BallForms.block, BallForms.block, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at e
  obtain ⟨a, -, b, -⟩ := e
  have maps (x) (m : x ∈ F'.qᵀ.mulVecLin.ker) : F'.g.mulVecLin x ∈ F.q'.mulVecLin.ker := by
    simpa only [add_mulVec, ← mulVec_mulVec, show F'.qᵀ *ᵥ x = 0 from m, mulVec_zero, zero_add, zero_mulVec] using! congr($b *ᵥ x)
  have l := LinearMap.finrank_le_finrank_of_injective (f := F'.g.mulVecLin.restrict maps) <| (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| by
    simpa only [add_mulVec, ← mulVec_mulVec, show F'.qᵀ *ᵥ x.1 = 0 from x.2, transpose_transpose, show F'.g *ᵥ x.1 = 0 from congrArg Subtype.val z, mulVec_zero,
      zero_add, one_mulVec] using! congr($a *ᵥ x.1).symm
  have r := F'.qᵀ.mulVecLin.finrank_range_add_finrank_ker
  have s := F.q'.mulVecLin.finrank_range_add_finrank_ker
  rw [← rank_transpose F'.q, Matrix.rank, Matrix.rank]; omega

open MatrixOrder in
theorem exists_complex {q : Matrix (Fin j) (Fin j) ℝ} (p : q.PosSemidef) (r : q.rank ≤ 2) : ∃ l : (Fin j → ℝ) →ₗ[ℝ] ℂ, ∀ t, t ⬝ᵥ q *ᵥ t = ‖l t‖ ^ 2 := by
  obtain ⟨B, rfl : q = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  let f : _ →ₗ[ℝ] Euc (Fin j) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ B.mulVecLin
  replace r : finrank ℝ f.range ≤ 2 := by rwa [LinearMap.range_comp, LinearEquiv.finrank_map_eq, ← Matrix.rank, ← rank_transpose_mul_self]
  let o := stdOrthonormalBasis ℝ f.range
  let i := (o.toBasis.constr ℝ (Complex.orthonormalBasisOneI ∘ Fin.castLE r)).isometryOfOrthonormal (v := o.toBasis) o.orthonormal <| by
    convert Complex.orthonormalBasisOneI.orthonormal.comp _ (Fin.castLE_injective r) using 1
    exact funext (o.toBasis.constr_basis ℝ _)
  refine ⟨i.toLinearMap ∘ₗ f.rangeRestrict, fun t => ?_⟩
  rw [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, i.norm_map, ← real_inner_self_eq_norm_sq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

theorem eq_zero_or {A B : Type*} [AddCommGroup A] [AddCommGroup B] {f g : A →+ B} (h : ∀ a, f a = 0 ∨ g a = 0) : f = 0 ∨ g = 0 := by
  simp only [AddMonoidHom.ext_iff, AddMonoidHom.zero_apply]
  by_contra! ⟨⟨a, x⟩, b, y⟩
  simpa [(h a).resolve_left x, (h b).resolve_right y, x, y] using h (a + b)

theorem eq_mul_or {u v s : ℂ} (a : ‖u‖ ^ 2 = ‖s‖ ^ 2 * ‖v‖ ^ 2) (b : ‖u + v‖ ^ 2 = ‖s + 1‖ ^ 2 * ‖v‖ ^ 2) : u - s * v = 0 ∨ u - conj s * v = 0 := by
  obtain rfl | z := eq_or_ne v 0
  · simpa using a
  apply_fun Complex.ofReal at a b
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_one] at a b
  refine mul_eq_zero.1 (mul_right_cancel₀ ((map_ne_zero conj).2 z) ?_)
  linear_combination u * (b - a) - v * a

theorem exists_form {K : Type} [Field K] (σ : K →+* ℂ) (R : K →+ Matrix (Fin j) (Fin j) ℝ) (one : R 1 = 1) {q : Matrix (Fin j) (Fin j) ℝ} (p : q.PosSemidef)
    (r : q.rank ≤ 2) (e : ∀ a, (R a)ᵀ * q * R a = ‖σ a‖ ^ 2 • q) :
    ∃ l : (Fin j → ℝ) →ₗ[ℝ] ℂ, (∀ a t, l (R a *ᵥ t) = σ a * l t) ∧ ∀ t, t ⬝ᵥ q *ᵥ t = ‖l t‖ ^ 2 := by
  obtain ⟨l, h⟩ := exists_complex p r
  have k (a t) : ‖l (R a *ᵥ t)‖ ^ 2 = ‖σ a‖ ^ 2 * ‖l t‖ ^ 2 := by
    rw [← h, ← h, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t, vecMul_transpose]
  let P (σ : K →+* ℂ) : K →+ (Fin j → ℝ) →+ ℂ := .mk' (fun a => .mk' (fun t => l (R a *ᵥ t) - σ a * l t) fun _ _ => by simp only [mulVec_add, map_add]; ring)
    fun _ _ => AddMonoidHom.ext fun _ => by simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_mulVec]; ring
  obtain z | z : P σ = 0 ∨ P ((starRingEnd ℂ).comp σ) = 0 := eq_zero_or fun a => eq_zero_or fun t =>
    eq_mul_or (k a t) (by simpa only [map_add, one, add_mulVec, one_mulVec, map_one] using k (a + 1) t)
  · exact ⟨l, fun a t => sub_eq_zero.1 congr($z a t), h⟩
  refine ⟨Complex.conjAe.toLinearMap ∘ₗ l, fun a t => ?_, by simpa using h⟩
  simp [show l (R a *ᵥ t) = conj (σ a) * l t from sub_eq_zero.1 congr($z a t)]

end Grand.Value.Rank

namespace Grand.BallForms.IsLinear

open Matrix NumberField Value.Rank

variable {n j : ℕ} [HasField n] {F : BallForms n j} {ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ} {w : InfinitePlace (Fld n)} (h : F.IsLinear ρ w)

include h

theorem exists_form_q (r : F.q.rank ≤ 2) :
    ∃ l : (Fin j → ℝ) →ₗ[ℝ] ℂ, (∀ a t, l ((ρ a).map (algebraMap ℚ ℝ) *ᵥ t) = w.embedding a * l t) ∧ ∀ t, F.quad t = ‖l t‖ ^ 2 :=
  let R := (algebraMap ℚ ℝ).mapMatrix.comp ρ.toRingHom
  exists_form w.embedding R.toAddMonoidHom R.map_one F.q_nonneg r fun a => w.norm_embedding_eq a ▸ h.q_eq a

theorem exists_form_q' (r : F.q'.rank ≤ 2) :
    ∃ l : (Fin n → ℝ) →ₗ[ℝ] ℂ, (∀ a ξ, l ((multIn n ℝ a)ᵀ *ᵥ ξ) = w.embedding a * l ξ) ∧ ∀ ξ, ξ ⬝ᵥ F.q' *ᵥ ξ = ‖l ξ‖ ^ 2 :=
  exists_form w.embedding (.mk' (fun a => (multIn n ℝ a)ᵀ) (by simp)) (by simp) F.q'_nonneg r fun a => w.norm_embedding_eq a ▸ h.q'_eq a

end Grand.BallForms.IsLinear

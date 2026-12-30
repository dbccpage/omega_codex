import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Relations
open Matrix

variable {k m n : Type} [Field k] [Fintype n] [DecidableEq n]

theorem exists_splitting {P : Matrix n n k} (hP : P * P = P) {r : ℕ} (hr : P.rank = r) :
    ∃ (A : Matrix n (Fin r) k) (B : Matrix (Fin r) n k), A * B = P ∧ B * A = 1 := by
  let e := (Module.finBasisOfFinrankEq k (LinearMap.range P.mulVecLin) hr).equivFun
  have fixed (x : LinearMap.range P.mulVecLin) : P.mulVecLin.rangeRestrict x = x := by
    obtain ⟨_, x, rfl⟩ := x
    exact Subtype.ext (by simp [hP])
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ P.mulVecLin.rangeRestrict), ?_, ?_⟩ <;>
    rw [← LinearMap.toMatrix'_comp] <;> ext a b
  · simp
  · simp [fixed, one_apply, Pi.single_apply]

theorem trace_eq_rank {P : Matrix n n k} (hP : P * P = P) : P.trace = P.rank := by
  obtain ⟨A, B, h, h'⟩ := exists_splitting hP rfl
  conv_lhs => rw [← h, trace_mul_comm, h']
  simp

omit [DecidableEq n] in
theorem trace_quotient {r g : ℕ} {A : Matrix n (Fin r) k} {B : Matrix (Fin r) n k} (h : B * A = 1)
    {F : Matrix (Fin g) n k} {G : Matrix n (Fin g) k} (hG : F * G = 1)
    {L : Matrix (Fin g) (Fin g) k} (hL : F * (A * B) = L * F) : L.trace = (F * A).rank := by
  have left : L * (F * A) = F * A := by
    rw [← Matrix.mul_assoc, ← hL]
    simp [Matrix.mul_assoc, h]
  have right : F * A * (B * G) = L := by
    simpa [Matrix.mul_assoc, hG] using congr($hL * G)
  rw [trace_eq_rank (by simpa only [Matrix.mul_assoc L, right] using congr($left * (B * G)))]
  exact congrArg _ (le_antisymm (right ▸ rank_mul_le_left _ _) (left ▸ rank_mul_le_left _ _))

theorem rank_ne_zero {A : Matrix m n k} (h : A ≠ 0) : A.rank ≠ 0 := by
  rw [rank, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact toLin'.map_ne_zero_iff.2 h

theorem exists_conjugate_ne_zero {Z : Matrix n n k} (hZ : ∀ c : k, Z ≠ c • 1) {ξ η : n → k}
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (h : ξ ⬝ᵥ η = 0) :
    ∃ M : Matrix n n k, ξ ⬝ᵥ (M * Z * M⁻¹) *ᵥ η ≠ 0 := by
  obtain ⟨b, hb⟩ : ∃ b, LinearIndependent k ![b, toLin' Z b] := by
    by_contra! H
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent H
    exact hZ c (by simpa using congr(LinearMap.toMatrix' $hc))
  obtain ⟨η', hη'⟩ : ∃ η', ξ ⬝ᵥ η' ≠ 0 := not_forall.1 (mt (dotProduct_eq_zero ξ) hξ)
  have pair : LinearIndependent k ![η, η'] := (LinearIndependent.pair_iff' hη).2 fun a ha =>
    hη' (by simp [← ha, h])
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    (hb.linearCombinationEquiv.symm ≪≫ₗ pair.linearCombinationEquiv)
  have image (j : Fin 2) : e (![b, toLin' Z b] j) = ![η, η'] j := by
    have := (he (hb.linearCombinationEquiv (Finsupp.single j 1))).symm
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearIndependent.linearCombinationEquiv_apply_coe] at this
    simpa using this
  refine ⟨LinearMap.toMatrix' e, ?_⟩
  rw [inv_eq_right_inv (B := LinearMap.toMatrix' e.symm) (by simp [← LinearMap.toMatrix'_comp])]
  have first : e.symm η = b := e.symm_apply_eq.2 (image 0).symm
  have second : e (Z *ᵥ b) = η' := image 1
  simpa [← mulVec_mulVec, first, second]

end MainClauses.AnabelianReciprocity.ProP.Count.Relations

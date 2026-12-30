import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BlockTriangular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF.Op ArtinAllFields.Cx

variable {K : Type} [Field K] [NumberField K] {a b : ℕ}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem isClosed_blockTriangular₂ : IsClosed {M : Mat K (a + b) (a + b) | BlockTriangular M (side a b)} := by
  have : {M : Mat K (a + b) (a + b) | BlockTriangular M (side a b)} =
      ⋂ i, ⋂ j, ⋂ (_ : side a b j < side a b i), {M | M i j = 0} := by
    ext M; simp [BlockTriangular]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const

theorem blockTriangular_of_near {T : Set (Pl K)} {U : Set (SquareMatrix₁₃ (a + b) K)} (hU : ∀ l ∈ U, BlockTriangular l (side a b))
    {y : Mat K (a + b) (a + b)} (h : Near T U y) : BlockTriangular (idem T • y) (side a b) := by
  refine closure_minimal ?_ isClosed_blockTriangular₂ h
  rintro _ ⟨l, hl, rfl⟩ i j hij
  simp [hU l hl hij]

variable (k : Type) [Field k] [Algebra k K]

def blockTriangularSubspace : Submodule k (SquareMatrix₁₃ (a + b) K) where
  carrier := {x | BlockTriangular x (side a b)}
  add_mem' := fun hx hy => hx.add hy
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx i j h => by simp [hx h]

theorem above_le (E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) : above k E ≤ blockTriangularSubspace k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, -, w, -, rfl⟩
  exact blockTriangular_tri l w

theorem tri_zero_mem_above (E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) (w : Matrix (Fin a) (Fin b) K) : tri 0 w ∈ above k E :=
  Submodule.subset_span ⟨0, Set.mem_insert _ _, w, Set.mem_univ _, rfl⟩

variable {k}

theorem blockTriangular_of_has {p j : ℕ} {U : Submodule k (SquareMatrix₁₃ (a + b) K)} (hU : U ≤ blockTriangularSubspace k) {y : Mat K (a + b) (a + b)}
    (h : Has p j U y) : BlockTriangular (idem (wild (p * j) K)ᶜ • y) (side a b) :=
  blockTriangular_of_near (fun l hl => hU hl) h

theorem blockTriangular_of_kills {j : ℕ} {U : Submodule k (SquareMatrix₁₃ (a + b) K)} (hU : ∀ w, tri 0 w ∈ U) {y : Mat K (a + b) (a + b)}
    (h : Kills j U y) : BlockTriangular (idem (wild j K) • (idem (wild j K) • (y - 1) + 1)⁻¹) (side a b) := by
  refine blockTriangular_of_near ?_ h
  intro ξ hξ i i' hii
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i'
  rcases i with r | r <;> rcases i' with c | c <;> simp only [side_inl, side_inr] at hii <;> (try exact absurd hii (by decide))
  by_contra hq
  have h1 := hξ _ (hU (Matrix.single c r (ξ (finSumFinEquiv (Sum.inr r)) (finSumFinEquiv (Sum.inl c)))⁻¹))
  rw [tri_zero_single, trace_mul_single] at h1
  simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h1
  rw [mul_inv_cancel₀ hq, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap] at h1
  simp at h1
  exact (Module.finrank_pos (R := ℚ) (M := K)).ne' h1

section inv
variable {N : ℕ}

theorem isUnit_of_ev {x : Af K} {J : Set (Pl K)} (hJ : J.Finite) (h1 : ∀ w ∉ J, ArtinSoluble.Z.K.Ad.ev w x = 1)
    (h0 : ∀ w, ArtinSoluble.Z.K.Ad.ev w x ≠ 0) : IsUnit x := by
  let u : Af K := RestrictedProduct.mk (fun w => (ArtinSoluble.Z.K.Ad.ev w x)⁻¹) (by
    filter_upwards [hJ.compl_mem_cofinite] with w hw
    rw [h1 w hw, inv_one]; exact one_mem _)
  have hxu : x * u = 1 := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (h0 w)
  exact ⟨⟨x, u, hxu, (mul_comm u x).trans hxu⟩, rfl⟩

theorem wild_finite {j : ℕ} (hj : j ≠ 0) : (wild j K).Finite := by
  have hI : Ideal.span {(j : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hj
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  show v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hv

theorem wild_sub_mul_left (p j : ℕ) : wild j K ⊆ wild (p * j) K := fun v hv => by
  show ((p * j : ℕ) : 𝓞 K) ∈ v.asIdeal
  push_cast; exact Ideal.mul_mem_left _ _ hv

theorem wild_sub_mul_right (p j : ℕ) : wild p K ⊆ wild (p * j) K := fun v hv => by
  show ((p * j : ℕ) : 𝓞 K) ∈ v.asIdeal
  push_cast; exact Ideal.mul_mem_right _ _ hv

theorem blockTriangular_of_inv {J : Set (Pl K)} (hJ : J.Finite) {y : Mat K (a + b) (a + b)}
    (hdet : ∀ w ∈ J, ArtinSoluble.Z.K.Ad.ev w y.det ≠ 0)
    (h : BlockTriangular (idem J • (idem J • (y - 1) + 1)⁻¹) (side a b)) : BlockTriangular (idem J • y) (side a b) := by
  set y' := idem J • (y - 1) + 1 with hy'
  have hmap : ∀ w, y'.map (ArtinSoluble.Z.K.Ad.ev w) = if w ∈ J then y.map (ArtinSoluble.Z.K.Ad.ev w) else 1 := by
    intro w; ext i k
    by_cases hw : w ∈ J <;> simp [y', ArtinSoluble.Z.K.Ad.ev_idem, hw, Matrix.one_apply] <;> split_ifs <;> simp
  have hdet' : IsUnit y'.det := by
    refine isUnit_of_ev hJ (fun w hw => ?_) (fun w => ?_)
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, if_neg hw, det_one]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
      split_ifs with hw
      · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdet w hw
      · simp
  have hx : y' * y'⁻¹ = 1 := mul_nonsing_inv _ hdet'
  intro i k hik
  refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, map_zero]
  split_ifs with hw
  · rw [one_mul]
    have hYX : y.map (ArtinSoluble.Z.K.Ad.ev w) * y'⁻¹.map (ArtinSoluble.Z.K.Ad.ev w) = 1 := by
      have h2 := congrArg (fun M => M.map (ArtinSoluble.Z.K.Ad.ev w)) hx
      simpa [Matrix.map_mul, hmap, hw] using h2
    have hX : BlockTriangular (y'⁻¹.map (ArtinSoluble.Z.K.Ad.ev w)) (side a b) := by
      intro i' k' h'
      have := congrArg (ArtinSoluble.Z.K.Ad.ev w) (h h')
      simpa [Matrix.smul_apply, ArtinSoluble.Z.K.Ad.ev_idem, hw] using this
    letI := invertibleOfIsUnitDet _ (isUnit_det_of_left_inverse hYX)
    have := blockTriangular_inv_of_blockTriangular hX hik
    rw [inv_eq_left_inv hYX] at this
    simpa using this
  · simp
end inv

theorem blockTriangular_of_support {p j : ℕ} (hj : j ≠ 0) {s : List (MatrixSiteVertex k K (a + b))} (hs : ∀ v ∈ s, ∃ E, v.2 = above k E)
    {y : Mat K (a + b) (a + b)} (hy : y ∈ supp p j ∅ s) (hd : y ∈ dom p j K (a + b)) :
    BlockTriangular (idem (wild (p * j) K)ᶜ • y) (side a b) ∧ BlockTriangular (idem (wild j K) • y) (side a b) := by
  refine ⟨blockTriangular_of_has (iSup₂_le fun v hv => ?_) hy.1, blockTriangular_of_inv (wild_finite hj) (fun w hw => hd.1 w (wild_sub_mul_left p j hw))
    (blockTriangular_of_kills (fun w => ?_) hy.2.1)⟩
  · obtain ⟨E, hE⟩ := hs v hv; rw [hE]; exact above_le k E
  · simp only [Submodule.mem_iInf]
    intro v hv
    obtain ⟨E, hE⟩ := hs v hv; rw [hE]; exact tri_zero_mem_above k E w

end ArtinAllFieldsProofs.BoxDecompositionLift

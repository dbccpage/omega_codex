import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g h : ℕ}

def conjFirstBlock {R : Type} [Field R] (a b : Mat g R) : (Mat g R × Mat h R) →ₗ[R] (Mat g R × Mat h R) where
  toFun x := (a * x.1 * b, x.2)
  map_add' x y := Prod.ext (by simp [mul_add, add_mul]) (by simp)
  map_smul' c x := Prod.ext (by simp) (by simp)

@[simp] theorem conjFirstBlock_apply {R : Type} [Field R] (a b : Mat g R) (x : Mat g R × Mat h R) :
    conjFirstBlock a b x = (a * x.1 * b, x.2) := rfl

theorem ratToRealMatrix_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem ratToRealMatrix_one : toR (1 : Mat g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem intToRatMatrix_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intToRatMatrix_one : toQ (1 : Mat g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem isLie_map_conjFirstBlock (a b : Mat g ℚ) (hba : b * a = 1) (𝔥 : Pair g h) (h𝔥 : IsLie 𝔥) :
    IsLie (𝔥.map (conjFirstBlock a b)) := by
  have k : ∀ Z : Mat g ℚ, b * (a * Z) = Z := fun Z => by rw [← mul_assoc, hba, one_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine Submodule.mem_map.2 ⟨x * y - y * x, h𝔥 x hx y hy, Prod.ext ?_ ?_⟩
  · simp only [conjFirstBlock_apply, Prod.fst_sub, Prod.fst_mul, mul_sub, sub_mul, mul_assoc, k]
  · simp only [conjFirstBlock_apply, Prod.snd_sub, Prod.snd_mul]

theorem realSpan_map_conjFirstBlock (a b : Mat g ℚ) (𝔥 : Pair g h) :
    rspan (𝔥.map (conjFirstBlock a b)) = (rspan 𝔥).map (conjFirstBlock (toR a) (toR b)) := by
  rw [rspan, rspan, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr' fun x => by simp only [conjFirstBlock_apply, ratToRealMatrix_mul]

theorem movingFibre_fibre (l2 : SiegelZilberPink.L2) (α β : Mat g ℚ) (hα : α ∈ symplecticGroup (Fin g) ℚ)
    (hβ : β ∈ symplecticGroup (Fin g) ℚ) (hαβ : α * β = 1) (hβα : β * α = 1) (𝔥 : Pair g h) (s : Pt h) :
    fibre (𝔥.map (conjFirstBlock α β)) s = rationalSiegelAction α '' fibre 𝔥 s := by
  obtain ⟨-, -, hone, hQ⟩ := l2 g
  have hRαβ : toR α * toR β = 1 := by rw [← ratToRealMatrix_mul, hαβ, ratToRealMatrix_one]
  have hRβα : toR β * toR α = 1 := by rw [← ratToRealMatrix_mul, hβα, ratToRealMatrix_one]
  have hcx : ∀ τ ∈ siegel g, cx (rationalSiegelAction α τ) = toR α * cx τ * toR β := fun τ hτ => by
    rw [← Matrix.inv_eq_right_inv hRαβ]; exact ((hQ α hα).2 τ hτ).2.1
  have key : ∀ Z : Mat g ℝ, toR β * (toR α * Z * toR β) * toR α = Z := fun Z => by
    rw [← mul_assoc, ← mul_assoc, hRβα, one_mul, mul_assoc, hRβα, mul_one]
  have hinj : ∀ x y : Mat g ℝ × Mat h ℝ, conjFirstBlock (toR α) (toR β) x = conjFirstBlock (toR α) (toR β) y → x = y :=
    fun x y e => by
      rw [conjFirstBlock_apply, conjFirstBlock_apply, Prod.mk.injEq] at e
      exact Prod.ext (by rw [← key x.1, e.1, key]) e.2
  ext τ'
  simp only [fibre, Set.mem_ofPred_eq, Set.mem_image, realSpan_map_conjFirstBlock]
  constructor
  · rintro ⟨hτ', hm⟩
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hm
    have hβτ := (hQ β hβ).2 τ' hτ'
    have hback : rationalSiegelAction α (rationalSiegelAction β τ') = τ' := by rw [← hβτ.2.2 α hα, hαβ, (hone τ').1]
    have hx' : x = (cx (rationalSiegelAction β τ'), cx s) := hinj _ _ (by
      rw [hxe]
      exact Prod.ext (show cx τ' = toR α * cx (rationalSiegelAction β τ') * toR β by rw [← hcx _ hβτ.1, hback]) rfl)
    refine ⟨rationalSiegelAction β τ', ⟨hβτ.1, ?_⟩, hback⟩
    rw [← hx']
    exact hx
  · rintro ⟨τ, ⟨hτ, hm⟩, rfl⟩
    exact ⟨((hQ α hα).2 τ hτ).1, Submodule.mem_map.2 ⟨_, hm, by rw [hcx τ hτ]; rfl⟩⟩

theorem up_mem_symplecticGroup (γ : Sp g) (γ' : Sp h) : up γ.1 γ'.1 ∈ symplecticGroup (Fin (g + h)) ℤ := by
  rw [_root_.SymplecticGroup.mem_iff, up, AbelianUniformBounds.P.MarkedBlockSum.J_eq_blockSum finSumFinEquiv ℤ, AbelianUniformBounds.P.MarkedBlockSum.blockSum_transpose, AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul,
    AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul, _root_.SymplecticGroup.mem_iff.1 γ.2, _root_.SymplecticGroup.mem_iff.1 γ'.2]

theorem symplecticBlockSum_eq_fromBlocks (M : Mat g ℂ) (M' : Mat h ℂ) : up M M' = fromBlocks
    (AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv M.toBlocks₁₁ M'.toBlocks₁₁)
    (AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv M.toBlocks₁₂ M'.toBlocks₁₂)
    (AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv M.toBlocks₂₁ M'.toBlocks₂₁)
    (AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv M.toBlocks₂₂ M'.toBlocks₂₂) := by
  have e := AbelianUniformBounds.P.MarkedBlockSum.blockSum_fromBlocks finSumFinEquiv M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    M'.toBlocks₁₁ M'.toBlocks₁₂ M'.toBlocks₂₁ M'.toBlocks₂₂
  rw [fromBlocks_toBlocks, fromBlocks_toBlocks] at e
  exact e

theorem inv_blockSum (X : Pt g) (Y : Pt h) (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv X Y)⁻¹ = AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv X⁻¹ Y⁻¹ :=
  Matrix.inv_eq_right_inv (by
    rw [AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul, Matrix.mul_nonsing_inv _ hX.isUnit, Matrix.mul_nonsing_inv _ hY.isUnit, AbelianUniformBounds.P.MarkedBlockSum.blockSum_one])

theorem act_blockSum_block (l2 : SiegelZilberPink.L2) (γ : Sp g) (γ' : Sp h) (τ : Pt g) (hτ : τ ∈ siegel g) (s : Pt h) (hs : s ∈ siegel h) :
    act (up γ.1 γ'.1) (blk τ s) = blk (act γ.1 τ) (act γ'.1 s) := by
  have d1 : (den γ.1 τ).det ≠ 0 := (((l2 g).2.1 γ).2 τ hτ).1
  have d2 : (den γ'.1 s).det ≠ 0 := (((l2 h).2.1 γ').2 s hs).1
  have hm : (up γ.1 γ'.1).map (Int.cast : ℤ → ℂ) = up (γ.1.map (Int.cast : ℤ → ℂ)) (γ'.1.map (Int.cast : ℤ → ℂ)) :=
    AbelianUniformBounds.P.MarkedBlockSum.blockSum_map _ _ _ _ Int.cast_zero
  simp only [den] at d1 d2
  simp only [act, den, blk, hm, symplecticBlockSum_eq_fromBlocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul, AbelianUniformBounds.P.MarkedBlockSum.blockSum_add]
  rw [inv_blockSum _ _ d1 d2, AbelianUniformBounds.P.MarkedBlockSum.blockSum_mul]

theorem fibreSymplecticTranslation_holds (l2 : SiegelZilberPink.L2) : AndrePinkZannierTheory.FibreSymplecticTranslation := by
  intro g h γ
  obtain ⟨hact, hsp, -, -⟩ := l2 g
  have u1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have u2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hαβ : toQ γ.1 * toQ (γ⁻¹).1 = 1 := by rw [← intToRatMatrix_mul, u1, intToRatMatrix_one]
  have hβα : toQ (γ⁻¹).1 * toQ γ.1 = 1 := by rw [← intToRatMatrix_mul, u2, intToRatMatrix_one]
  refine ⟨fun 𝔥 h𝔥 => ⟨𝔥.map (conjFirstBlock (toQ γ.1) (toQ (γ⁻¹).1)), isLie_map_conjFirstBlock _ _ hβα 𝔥 h𝔥, fun s => ?_⟩,
    fun γ' => ⟨⟨up γ.1 γ'.1, up_mem_symplecticGroup γ γ'⟩, fun τ hτ s hs => act_blockSum_block l2 γ γ' τ hτ s hs⟩⟩
  rw [movingFibre_fibre l2 _ _ (hsp γ).1 (hsp γ⁻¹).1 hαβ hβα 𝔥 s, show act γ.1 = rationalSiegelAction (toQ γ.1) from funext (hact γ.1)]

end AndrePinkZannierTheory.P

import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.ForMathlib.Compatibility.Statements
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel

def baseFrame₃ : Matrix RankFourIndex (Fin 2) ℂ := fromRows (-1) 1

def zetaPt (M : Matrix RankFourIndex RankFourIndex ℂ) (s : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(M.toBlocks₁₁ * diagonal (fun i => (Real.exp (s i) : ℂ))) + M.toBlocks₁₂) * M.toBlocks₁₁ᴴ

theorem sqrtEx (Y : Matrix (Fin 2) (Fin 2) ℂ) (h : Y.PosDef) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P * Pᴴ = Y ∧ P.det ≠ 0 := by
  have h0 : 0 ≤ Y := h.posSemidef.nonneg
  refine ⟨CFC.sqrt Y, ?_, ?_⟩
  · have hs : IsSelfAdjoint (CFC.sqrt Y) := (CFC.sqrt_nonneg Y).isSelfAdjoint
    rw [show (CFC.sqrt Y)ᴴ = CFC.sqrt Y from hs]
    exact CFC.sqrt_mul_sqrt_self Y h0
  · intro hd
    have e := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self Y h0)
    rw [Matrix.det_mul, hd, zero_mul] at e
    exact h.det_pos.ne' (by rw [← e])

theorem splitForm_eq_fromBlocks : Sfm ℂ = fromBlocks 0 1 1 0 := rfl

theorem blk_rel (P Q R : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : fromBlocks P Q 0 R * Sfm ℂ * (fromBlocks P Q 0 R)ᴴ = Sfm ℂ) :
    P * Rᴴ = 1 ∧ Q * Pᴴ + P * Qᴴ = 0 := by
  rw [splitForm_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at hM
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, conjTranspose_zero] at hM
  rw [fromBlocks_inj] at hM
  exact ⟨hM.2.1, hM.1⟩

theorem blk_eq (M : Matrix RankFourIndex RankFourIndex ℂ) (h : M.toBlocks₂₁ = 0) :
    M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
  rw [← h, fromBlocks_toBlocks]

theorem diag_split (f : RankFourIndex → ℂ) :
    diagonal f = fromBlocks (diagonal fun i => f (Sum.inl i)) 0 0 (diagonal fun i => f (Sum.inr i)) := by
  rw [fromBlocks_diagonal]; congr 1; funext i; rcases i with i | i <;> rfl

theorem conjTranspose_mul_eq_one_of_mul_conjTranspose₂ {P R : Matrix (Fin 2) (Fin 2) ℂ} (h : P * Rᴴ = 1) : Pᴴ * R = 1 := by
  have h' : Rᴴ * P = 1 := mul_eq_one_comm.1 h
  have := congrArg conjTranspose h'
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] at this

theorem det_ne_of_mul {P R : Matrix (Fin 2) (Fin 2) ℂ} (h : P * R = 1) : P.det ≠ 0 := by
  intro hd; have := congrArg det h; rw [det_mul, hd, zero_mul, det_one] at this; exact zero_ne_one this

theorem borel_diagonal_mul_baseFrame (M : Matrix RankFourIndex RankFourIndex ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (t : RankFourIndex → ℝ) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det ≠ 0 ∧ M * diagonal (fun i => (Real.exp (t i) : ℂ)) * baseFrame₃ =
      fromRows (zetaPt M (fun i => t (Sum.inl i) - t (Sum.inr i))) 1 * h := by
  have hMe := blk_eq M h21
  obtain ⟨h1, -⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  have h3 := conjTranspose_mul_eq_one_of_mul_conjTranspose₂ h1
  set P := M.toBlocks₁₁
  set Q := M.toBlocks₁₂
  set R := M.toBlocks₂₂
  refine ⟨R * diagonal (fun i => (Real.exp (t (Sum.inr i)) : ℂ)), ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (Real.exp_pos _).ne')
    exact det_ne_of_mul (mul_eq_one_comm.1 h3)
  have hD : diagonal (fun i => (Real.exp (t (Sum.inl i) - t (Sum.inr i)) : ℂ)) *
      diagonal (fun i => (Real.exp (t (Sum.inr i)) : ℂ)) = diagonal (fun i => (Real.exp (t (Sum.inl i)) : ℂ)) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
  conv_lhs => rw [hMe, diag_split, fromBlocks_multiply, baseFrame₃, fromBlocks_mul_fromRows]
  rw [zetaPt, fromRows_mul, Matrix.one_mul]
  congr 1
  · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_one]
    rw [Matrix.mul_assoc _ Pᴴ, ← Matrix.mul_assoc Pᴴ, h3, Matrix.one_mul, Matrix.add_mul, Matrix.neg_mul,
      Matrix.mul_assoc P, hD]
  · simp

theorem neg_zetaPt_add_conjTranspose₂ (M : Matrix RankFourIndex RankFourIndex ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (s : Fin 2 → ℝ) :
    -(zetaPt M s + (zetaPt M s)ᴴ) = M.toBlocks₁₁ * diagonal (fun i => ((2 * Real.exp (s i) : ℝ) : ℂ)) * M.toBlocks₁₁ᴴ := by
  have hMe := blk_eq M h21
  obtain ⟨-, h2⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  set P := M.toBlocks₁₁
  set Q := M.toBlocks₁₂
  have hd : (diagonal fun i => (Real.exp (s i) : ℂ))ᴴ = diagonal fun i => (Real.exp (s i) : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  have h2' : Q * Pᴴ = -(P * Qᴴ) := eq_neg_of_add_eq_zero_left h2
  have hd2 : diagonal (fun i => ((2 * Real.exp (s i) : ℝ) : ℂ)) = diagonal (fun i => (Real.exp (s i) : ℂ)) +
      diagonal (fun i => (Real.exp (s i) : ℂ)) := by
    rw [diagonal_add]; congr 1; funext i; push_cast; ring
  rw [zetaPt, conjTranspose_mul, conjTranspose_add, conjTranspose_neg, conjTranspose_mul, hd,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, h2', hd2,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]; abel

theorem zetaPt_mem_domain (M : Matrix RankFourIndex RankFourIndex ℂ) (h21 : M.toBlocks₂₁ = 0) (hM : M * Sfm ℂ * Mᴴ = Sfm ℂ) (s : Fin 2 → ℝ) :
    (-(zetaPt M s + (zetaPt M s)ᴴ)).PosDef := by
  have hMe := blk_eq M h21
  obtain ⟨h1, -⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (hMe ▸ hM)
  have hP : M.toBlocks₁₁.det ≠ 0 := det_ne_of_mul h1
  rw [neg_zetaPt_add_conjTranspose₂ M h21 hM s]
  refine PosDef.mul_mul_conjTranspose_same (posDef_diagonal_iff.2 fun i => ?_) ?_
  · exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.exp (s i))
  · exact vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hP))

theorem splitForm_mul_baseFrame : Sfm ℂ * baseFrame₃ = -baseFrame₃ := by
  rw [splitForm_eq_fromBlocks, baseFrame₃, fromBlocks_mul_fromRows, fromRows_neg]; simp

theorem k_base (k : Matrix RankFourIndex RankFourIndex ℂ) (hk : k * kᴴ = 1) (hS : k * Sfm ℂ * kᴴ = Sfm ℂ) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det ≠ 0 ∧ k * baseFrame₃ = baseFrame₃ * h := by
  have hk' : kᴴ * k = 1 := mul_eq_one_comm.1 hk
  have hc : k * Sfm ℂ = Sfm ℂ * k := by
    calc k * Sfm ℂ = k * Sfm ℂ * (kᴴ * k) := by rw [hk', Matrix.mul_one]
      _ = (k * Sfm ℂ * kᴴ) * k := by simp only [Matrix.mul_assoc]
      _ = Sfm ℂ * k := by rw [hS]
  have e : k * baseFrame₃ = fromRows (k * baseFrame₃).toRows₁ (k * baseFrame₃).toRows₂ := (fromRows_toRows _).symm
  have h4 : Sfm ℂ * (k * baseFrame₃) = -(k * baseFrame₃) := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, splitForm_mul_baseFrame, Matrix.mul_neg]
  rw [e, splitForm_eq_fromBlocks, fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff] at h4
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero] at h4
  set A := (k * baseFrame₃).toRows₁
  set B := (k * baseFrame₃).toRows₂
  refine ⟨B, ?_, ?_⟩
  · intro hd
    obtain ⟨v, hv, hBv⟩ := exists_mulVec_eq_zero_iff.2 hd
    have h5 : (k * baseFrame₃) *ᵥ v = 0 := by
      rw [e, fromRows_mulVec, hBv, h4.2, neg_mulVec, hBv, neg_zero]; funext i; rcases i with i | i <;> rfl
    have h6 : baseFrame₃ *ᵥ v = 0 := by
      rw [← Matrix.one_mul baseFrame₃, ← hk', Matrix.mul_assoc, ← mulVec_mulVec, h5, mulVec_zero]
    apply hv; funext i
    have := congrFun h6 (Sum.inr i)
    simpa [baseFrame₃, fromRows_mulVec] using this
  · rw [e, baseFrame₃, fromRows_mul, h4.2]; simp

theorem frameForm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromRows A B)ᴴ * Sfm ℂ * fromRows A B = Aᴴ * B + Bᴴ * A := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, splitForm_eq_fromBlocks, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]

theorem low_det (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) : Z.toRows₂.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hZ.dotProduct_mulVec_pos hx
  have hZe : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  have hf : (fromRows Z.toRows₁ Z.toRows₂)ᴴ * Sfm ℂ * fromRows Z.toRows₁ Z.toRows₂ =
      Z.toRows₁ᴴ * Z.toRows₂ + Z.toRows₂ᴴ * Z.toRows₁ := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, splitForm_eq_fromBlocks, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp [add_comm]
  have h2 : star x ⬝ᵥ ((Z.toRows₁ᴴ * Z.toRows₂ + Z.toRows₂ᴴ * Z.toRows₁) *ᵥ x) =
      star (Z.toRows₁ *ᵥ x) ⬝ᵥ (Z.toRows₂ *ᵥ x) + star (Z.toRows₂ *ᵥ x) ⬝ᵥ (Z.toRows₁ *ᵥ x) := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Z.toRows₁ᴴ,
      dotProduct_mulVec (star x) Z.toRows₂ᴴ, star_mulVec, star_mulVec]
  rw [hZe, hf, neg_mulVec, dotProduct_neg, h2, hz] at h1
  simp at h1

theorem secFrame (Z : Matrix RankFourIndex (Fin 2) ℂ) (hZ : (-(Zᴴ * Sfm ℂ * Z)).PosDef) :
    ∃ g : Matrix RankFourIndex RankFourIndex ℂ, g.det ≠ 0 ∧ g * Sfm ℂ * gᴴ = Sfm ℂ ∧
      ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det ≠ 0 ∧ g * baseFrame₃ = Z * h := by
  have hd := low_det Z hZ
  have hu : IsUnit Z.toRows₂.det := isUnit_iff_ne_zero.2 hd
  set ζ := Z.toRows₁ * Z.toRows₂⁻¹ with hζ
  have e0 : Z = fromRows Z.toRows₁ Z.toRows₂ := (fromRows_toRows Z).symm
  have e1 : Z * Z.toRows₂⁻¹ = fromRows ζ 1 := by
    calc Z * Z.toRows₂⁻¹ = fromRows Z.toRows₁ Z.toRows₂ * Z.toRows₂⁻¹ := by rw [← e0]
      _ = _ := by rw [fromRows_mul, Matrix.mul_nonsing_inv _ hu]
  have hY : (-(ζ + ζᴴ)).PosDef := by
    have hi : IsUnit (Z.toRows₂⁻¹).det := isUnit_nonsing_inv_det _ hu
    have h1 := hZ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hi))
    have h2 : (Z.toRows₂⁻¹)ᴴ * -(Zᴴ * Sfm ℂ * Z) * Z.toRows₂⁻¹ =
        -((Z * Z.toRows₂⁻¹)ᴴ * Sfm ℂ * (Z * Z.toRows₂⁻¹)) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [h2, e1, frameForm] at h1
    simpa [add_comm] using h1
  have hc : (0 : ℂ) < ((1 / 2 : ℝ) : ℂ) := Complex.zero_lt_real.2 (by norm_num)
  obtain ⟨P, hP, hPd⟩ := sqrtEx _ (hY.smul hc)
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hPd
  have hPHu : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hPu.star
  set B : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (ζ - ζᴴ) with hBd
  have hPR : P * ((Pᴴ)⁻¹)ᴴ = 1 := by
    rw [conjTranspose_nonsing_inv, conjTranspose_conjTranspose, mul_nonsing_inv _ hPu]
  have hRP : (Pᴴ)⁻¹ * Pᴴ = 1 := nonsing_inv_mul _ hPHu
  have hPR' : Pᴴ * (Pᴴ)⁻¹ = 1 := mul_nonsing_inv _ hPHu
  have hB : B * (Pᴴ)⁻¹ * Pᴴ + P * (B * (Pᴴ)⁻¹)ᴴ = 0 := by
    rw [Matrix.mul_assoc, hRP, Matrix.mul_one, conjTranspose_mul, ← Matrix.mul_assoc, hPR, Matrix.one_mul, hBd]
    ext i j; simp [Matrix.sub_apply]; ring
  refine ⟨fromBlocks P (B * (Pᴴ)⁻¹) 0 (Pᴴ)⁻¹, ?_, ?_, Z.toRows₂⁻¹ * (Pᴴ)⁻¹, ?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hPd (isUnit_nonsing_inv_det _ hPHu).ne_zero
  · rw [splitForm_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, conjTranspose_zero]
    exact ⟨hB, hPR, hRP, trivial⟩
  · rw [det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ hu).ne_zero (isUnit_nonsing_inv_det _ hPHu).ne_zero
  · rw [baseFrame₃, fromBlocks_mul_fromRows, ← Matrix.mul_assoc, e1, fromRows_mul]
    simp only [Matrix.mul_neg, Matrix.mul_one, zero_add, neg_zero, Matrix.one_mul]
    congr 1
    have hz : ζ = -(P * Pᴴ) + B := by
      rw [hP, hBd]; ext i j; simp [Matrix.sub_apply]; ring
    rw [hz, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hPR', Matrix.mul_one]

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def gdet (Z : Frame₃ F) (L : Matrix RankFourIndex (Fin 2) F) : ℝ :=
  ∏ w : InfinitePlace F, ((L.map w.embedding)ᴴ * majorantMatrix₂ (Z w) * L.map w.embedding).det.re
def TermGeGramDeterminant (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Z : Frame₃ F, IsNeg Z → ∀ L, IsSemi L → c * gdet Z L * petF Z ≤ ‖planeFramePairing₂ L Z‖ ^ 2
def EpsteinOrbitSummability₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k → ∀ Z₀ : Frame₃ F, IsNeg Z₀ →
    (∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), 0 < gdet Z₀ (q.out.1.val * L)) ∧
    Summable fun q : Γ ⧸ subspaceStabilizer Γ (spanL L) => (gdet Z₀ (q.out.1.val * L) ^ (k / 2))⁻¹
def GramDeterminantMonotone (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Z₀ Z : Frame₃ F) (ρ : ℝ), IsNeg Z₀ → IsNeg Z → 1 ≤ ρ → (∀ w v, majorantNormSq₂ (Z₀ w) v ≤ ρ * majorantNormSq₂ (Z w) v) →
    ∀ L, IsSemi L → gdet Z₀ L ≤ ρ ^ (2 * Fintype.card (InfinitePlace F)) * gdet Z L
def TermsDominateBasePoint (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ c C : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧ ∀ ζ : PlacewiseMatrixTwo F, InDom ζ →
    (∀ w, (-(ζ w + (ζ w)ᴴ) - (c : ℂ) • 1).PosSemidef ∧ ∀ i j, ‖(ζ w - (ζ w)ᴴ) i j‖ ≤ C) →
    ∀ L, IsSemi L → κ * ‖planeFramePairing₂ L (standardFrame₂ fun _ => -1)‖ ≤ ‖planeFramePairing₂ L (standardFrame₂ ζ)‖
def TermsCosetInvariant (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    (∀ γ : Γ, ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ Z, planeFramePairing₂ ((γ * s).1.val * L) Z ^ k = planeFramePairing₂ (γ.1.val * L) Z ^ k) ∧
    ∀ γ ∈ Γ, ∀ (M : Matrix RankFourIndex (Fin 2) F) Z, planeFramePairing₂ (γ.val * M) (actF γ.val Z) = planeFramePairing₂ M Z
def TDecArcU (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∃ c₁ > 0, ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ k f, IsHermitianModularForm Γ k f → HasModerateGrowth₂ Λ k f → VanishesAtCusps Γ k f →
    ∀ (Zf : ℂ → Frame₃ F) (c : ℝ) (γ : Γ), IsArc Zf c γ.1.val → γ ≠ 1 →
    ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ), IsUni g → 1 ≤ T →
      (∀ v, (γ.1.val - 1) *ᵥ v ∈ cuspSubspace₂ g one) →
      ∃ C c' y₀ : ℝ, ∀ u : ℂ, y₀ ≤ u.im → |u.re| ≤ 1 →
        ‖f (actF (leviMatrix₂ g one T) (Zf u))‖ ^ 2 * petF (Zf u) ^ k ≤
          C * u.im ^ c' * Real.exp (-c₁ * (T : ℝ) ^ 2 * u.im)
def TDiscS (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Zf : ℂ → Frame₃ F) (c : ℝ), DifferentiableOn ℂ Zf {u | c < u.im} → (∀ u, c < u.im → IsNeg (Zf u)) →
    ∀ u₀ : ℂ, c < u₀.im → ∃ C > 0, ∀ u : ℂ, u₀.im ≤ u.im → |u.re - u₀.re| ≤ 1 → ∀ w v,
      C⁻¹ * (u.im - c)⁻¹ * majorantNormSq₂ (Zf u₀ w) v ≤ majorantNormSq₂ (Zf u w) v ∧ majorantNormSq₂ (Zf u w) v ≤ C * (u.im - c) * majorantNormSq₂ (Zf u₀ w) v
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace AccretiveTermComparison

abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

theorem re_nonneg_of_accretive₂ {R : M2} (h : (R + Rᴴ).PosSemidef) (u : Fin 2 → ℂ) :
    0 ≤ (star u ⬝ᵥ (R *ᵥ u)).re := by
  have h1 : 0 ≤ (star u ⬝ᵥ ((R + Rᴴ) *ᵥ u)).re := h.re_dotProduct_nonneg u
  have h2 : (star u ⬝ᵥ (Rᴴ *ᵥ u)).re = (star u ⬝ᵥ (R *ᵥ u)).re := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, conjTranspose_apply]
    ring
  rw [add_mulVec, dotProduct_add, Complex.add_re, h2] at h1
  linarith

theorem det_one_add_vec (x y : Fin 2 → ℂ) : (1 + vecMulVec x y : M2).det = 1 + y ⬝ᵥ x := by
  simp [det_fin_two, vecMulVec_apply, dotProduct, Fin.sum_univ_two]
  ring

theorem rank_one (P Q : M2) (u : Fin 2 → ℂ) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) :
    ‖P.det‖ ≤ ‖(P + vecMulVec u (star u) * Q).det‖ := by
  by_cases h0 : P.det = 0
  · simp [h0]
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 h0
  obtain ⟨R, hR⟩ : ∃ R, R = Q * P⁻¹ := ⟨_, rfl⟩
  have hPi : P⁻¹ * P = 1 := nonsing_inv_mul _ hu
  have hPi' : P * P⁻¹ = 1 := mul_nonsing_inv _ hu
  have hacc : (R + Rᴴ).PosSemidef := by
    have := h.conjTranspose_mul_mul_same P⁻¹
    have e : (P⁻¹)ᴴ * (Pᴴ * Q + Qᴴ * P) * P⁻¹ = R + Rᴴ := by
      have hc : (P⁻¹)ᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPi', conjTranspose_one]
      rw [hR, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · rw [← Matrix.mul_assoc (P⁻¹)ᴴ, hc, Matrix.one_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, hPi', Matrix.mul_one]
    rwa [e] at this
  have e : P + vecMulVec u (star u) * Q = (1 + vecMulVec u (star u ᵥ* R)) * P := by
    have hq : R * P = Q := by rw [hR, Matrix.mul_assoc, hPi, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, vecMulVec_mul, vecMul_vecMul, hq]
  rw [e, det_mul, det_one_add_vec, norm_mul, ← dotProduct_mulVec]
  have h1 : 1 ≤ ‖1 + star u ⬝ᵥ (R *ᵥ u)‖ := by
    have := re_nonneg_of_accretive₂ hacc u
    have h2 := Complex.abs_re_le_norm (1 + star u ⬝ᵥ (R *ᵥ u))
    rw [Complex.add_re, Complex.one_re] at h2
    linarith [le_abs_self (1 + (star u ⬝ᵥ (R *ᵥ u)).re)]
  nlinarith [norm_nonneg P.det]

theorem herm_step (P Q : M2) (u : Fin 2 → ℂ) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) :
    ((P + vecMulVec u (star u) * Q)ᴴ * Q + Qᴴ * (P + vecMulVec u (star u) * Q)).PosSemidef := by
  have hU : (vecMulVec u (star u))ᴴ = vecMulVec u (star u) :=
    (posSemidef_vecMulVec_self_star u).1
  have hp := (posSemidef_vecMulVec_self_star u).conjTranspose_mul_mul_same Q
  have e : (P + vecMulVec u (star u) * Q)ᴴ * Q + Qᴴ * (P + vecMulVec u (star u) * Q) =
      (Pᴴ * Q + Qᴴ * P) + (Qᴴ * vecMulVec u (star u) * Q + Qᴴ * vecMulVec u (star u) * Q) := by
    rw [conjTranspose_add, conjTranspose_mul, hU, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc Qᴴ (vecMulVec u (star u)) Q]
    abel
  rw [e]
  exact h.add (hp.add hp)

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem posSemidef_factor {D : M2} (hD : D.PosSemidef) : ∃ B : M2, D = Bᴴ * B := by
  obtain ⟨B, h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨B, h⟩

theorem det_mono_acc (P Q D : M2) (h : (Pᴴ * Q + Qᴴ * P).PosSemidef) (hD : D.PosSemidef) :
    ‖P.det‖ ≤ ‖(P + D * Q).det‖ := by
  obtain ⟨B, rfl⟩ := posSemidef_factor hD
  let u : Fin 2 → Fin 2 → ℂ := fun k i => star (B k i)
  have e : Bᴴ * B = vecMulVec (u 0) (star (u 0)) + vecMulVec (u 1) (star (u 1)) := by
    ext i j
    simp [u, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, conjTranspose_apply]
  have e2 : P + Bᴴ * B * Q = (P + vecMulVec (u 0) (star (u 0)) * Q) + vecMulVec (u 1) (star (u 1)) * Q := by
    rw [e, Matrix.add_mul, add_assoc]
  rw [e2]
  exact (rank_one P Q (u 0) h).trans (rank_one _ Q (u 1) (herm_step P Q (u 0) h))

theorem star_mul_vec (A B : M2) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem re_star_dot (x : Fin 2 → ℂ) : (star x ⬝ᵥ x).re = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]

theorem entry_bound {R : M2} {c : ℝ} (hc : 0 < c)
    (h : (R + Rᴴ - (c : ℂ) • (Rᴴ * R)).PosSemidef) (i j : Fin 2) : ‖R i j‖ ≤ 2 / c := by
  have hd := (Complex.nonneg_iff.mp (h.diag_nonneg (i := j))).1
  have e : ((R + Rᴴ - (c : ℂ) • (Rᴴ * R)) j j).re = 2 * (R j j).re - c * (‖R 0 j‖ ^ 2 + ‖R 1 j‖ ^ 2) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd' : 0 ≤ 2 * (R j j).re - c * (‖R 0 j‖ ^ 2 + ‖R 1 j‖ ^ 2) := by
    have h0 : (0 : ℂ).re ≤ ((R + Rᴴ - (c : ℂ) • (Rᴴ * R)) j j).re := hd
    rw [e] at h0
    simpa using h0
  have hN : ∀ i, ‖R i j‖ ^ 2 ≤ ‖R 0 j‖ ^ 2 + ‖R 1 j‖ ^ 2 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg ‖R 1 j‖]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg ‖R 0 j‖]
  have hre : (R j j).re ≤ ‖R j j‖ := Complex.re_le_norm _
  have hp0 := norm_nonneg (R j j)
  have h2c : 0 < 2 / c := by positivity
  have hcc : c * (2 / c) = 2 := by field_simp
  have hp : ‖R j j‖ ≤ 2 / c := by
    by_contra hcon
    push Not at hcon
    have h1 : c * ‖R j j‖ ^ 2 ≤ 2 * ‖R j j‖ := by nlinarith [hN j]
    have h3 : 2 < c * ‖R j j‖ := by nlinarith
    nlinarith
  have hfin : ‖R i j‖ ^ 2 ≤ (2 / c) ^ 2 := by
    have h1 : c * (‖R 0 j‖ ^ 2 + ‖R 1 j‖ ^ 2) ≤ c * (2 / c * (2 / c)) := by
      have : c * (2 / c * (2 / c)) = 2 * (2 / c) := by rw [← mul_assoc, hcc]
      rw [this]; nlinarith
    have h2 := le_of_mul_le_mul_left h1 hc
    nlinarith [hN i]
  exact (sq_le_sq₀ (norm_nonneg _) h2c.le).1 hfin

theorem det_one_add_le (T : M2) (τ : ℝ) (hT : ∀ i j, ‖T i j‖ ≤ τ) :
    ‖(1 + T).det‖ ≤ (1 + τ) ^ 2 + τ ^ 2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (hT 0 0)
  have a00 : ‖(1 + T) 0 0‖ ≤ 1 + τ := by
    have := norm_add_le (1 : ℂ) (T 0 0)
    rw [norm_one] at this
    simpa [Matrix.add_apply] using this.trans (by linarith [hT 0 0])
  have a11 : ‖(1 + T) 1 1‖ ≤ 1 + τ := by
    have := norm_add_le (1 : ℂ) (T 1 1)
    rw [norm_one] at this
    simpa [Matrix.add_apply] using this.trans (by linarith [hT 1 1])
  have a01 : ‖(1 + T) 0 1‖ ≤ τ := by simpa [Matrix.add_apply] using hT 0 1
  have a10 : ‖(1 + T) 1 0‖ ≤ τ := by simpa [Matrix.add_apply] using hT 1 0
  rw [det_fin_two]
  calc _ ≤ ‖(1 + T) 0 0 * (1 + T) 1 1‖ + ‖(1 + T) 0 1 * (1 + T) 1 0‖ := norm_sub_le _ _
    _ ≤ (1 + τ) * (1 + τ) + τ * τ := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = _ := by ring

theorem cmp_bdd {c t : ℝ} (hc : 0 < c) (M b E₁ : M2)
    (hG : (Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b)).PosSemidef) (ht : ∀ i j, ‖E₁ i j‖ ≤ t) :
    ‖(M + E₁ * b).det‖ ≤ ((1 + 4 * t / c) ^ 2 + (4 * t / c) ^ 2) * ‖M.det‖ := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (ht 0 0)
  by_cases h0 : M.det = 0
  · obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have hbv : b *ᵥ v = 0 := by
      have h1 := hG.re_dotProduct_nonneg v
      rw [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        star_mul_vec, star_mul_vec, star_mul_vec, hMv] at h1
      simp only [star_zero, zero_dotProduct, dotProduct_zero, add_zero, zero_sub] at h1
      have h2 : 0 ≤ -(c * (‖(b *ᵥ v) 0‖ ^ 2 + ‖(b *ᵥ v) 1‖ ^ 2)) := by
        have e := re_star_dot (b *ᵥ v)
        generalize b *ᵥ v = x at h1 e ⊢
        simp only [smul_eq_mul, map_neg, RCLike.re_to_complex, Complex.neg_re, Complex.re_ofReal_mul, e] at h1
        exact h1
      have h3 : ‖(b *ᵥ v) 0‖ ^ 2 + ‖(b *ᵥ v) 1‖ ^ 2 ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have z0 : ‖(b *ᵥ v) 0‖ = 0 := by nlinarith [sq_nonneg ‖(b *ᵥ v) 0‖, sq_nonneg ‖(b *ᵥ v) 1‖, norm_nonneg ((b *ᵥ v) 0)]
      have z1 : ‖(b *ᵥ v) 1‖ = 0 := by nlinarith [sq_nonneg ‖(b *ᵥ v) 0‖, sq_nonneg ‖(b *ᵥ v) 1‖, norm_nonneg ((b *ᵥ v) 1)]
      ext i
      fin_cases i
      · simpa using z0
      · simpa using z1
    have hz : (M + E₁ * b) *ᵥ v = 0 := by
      rw [add_mulVec, ← mulVec_mulVec, hMv, hbv]
      simp
    have hd : (M + E₁ * b).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨v, hv, hz⟩
    simp [hd, h0]
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 h0
  obtain ⟨R, hR⟩ : ∃ R, R = b * M⁻¹ := ⟨_, rfl⟩
  have hMi : M⁻¹ * M = 1 := nonsing_inv_mul _ hu
  have hMi' : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have hc' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hMi', conjTranspose_one]
  have hRG : (R + Rᴴ - (c : ℂ) • (Rᴴ * R)).PosSemidef := by
    have h1 := hG.conjTranspose_mul_mul_same M⁻¹
    have e : (M⁻¹)ᴴ * (Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b)) * M⁻¹ = R + Rᴴ - (c : ℂ) • (Rᴴ * R) := by
      have e1 : (M⁻¹)ᴴ * (Mᴴ * b) * M⁻¹ = R := by
        rw [← Matrix.mul_assoc (M⁻¹)ᴴ, hc', Matrix.one_mul, hR]
      have e2 : (M⁻¹)ᴴ * (bᴴ * M) * M⁻¹ = Rᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hMi', Matrix.mul_one, hR, conjTranspose_mul]
      have e3 : (M⁻¹)ᴴ * (bᴴ * b) * M⁻¹ = Rᴴ * R := by
        rw [hR, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, e1, e2,
        Matrix.mul_smul, Matrix.smul_mul, e3]
    rwa [e] at h1
  have hRb := entry_bound hc hRG
  have hT : ∀ i j, ‖(E₁ * R) i j‖ ≤ 4 * t / c := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : ‖E₁ i 0 * R 0 j‖ ≤ t * (2 / c) := by
      rw [norm_mul]; exact mul_le_mul (ht _ _) (hRb _ _) (norm_nonneg _) ht0
    have h2 : ‖E₁ i 1 * R 1 j‖ ≤ t * (2 / c) := by
      rw [norm_mul]; exact mul_le_mul (ht _ _) (hRb _ _) (norm_nonneg _) ht0
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ t * (2 / c) + t * (2 / c) := add_le_add h1 h2
      _ = 4 * t / c := by ring
  have e : M + E₁ * b = (1 + E₁ * R) * M := by
    have hq : R * M = b := by rw [hR, Matrix.mul_assoc, hMi, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hq]
  rw [e, det_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (det_one_add_le _ _ hT) (norm_nonneg _)

end AccretiveTermComparison
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace AccretiveTermComparison

def comparisonConstant₂ (c C : ℝ) : ℝ :=
  (1 + 4 * (|C| / 2 + 1 + c / 2) / c) ^ 2 + (4 * (|C| / 2 + 1 + c / 2) / c) ^ 2

theorem comparisonConstant_pos (c C : ℝ) (hc : 0 < c) : 0 < comparisonConstant₂ c C := by
  have : 0 < 4 * (|C| / 2 + 1 + c / 2) / c := by positivity
  unfold comparisonConstant₂
  positivity

theorem place_bd {c C : ℝ} (hc : 0 < c) (a b ζ : M2) (hH : (aᴴ * b + bᴴ * a).PosSemidef)
    (hY : (-(ζ + ζᴴ) - (c : ℂ) • 1).PosSemidef) (hX : ∀ i j, ‖(ζ - ζᴴ) i j‖ ≤ C) :
    ‖(a + b).det‖ ≤ comparisonConstant₂ c C * ‖(a - ζ * b).det‖ := by
  obtain ⟨E, hE⟩ : ∃ E : M2, E = (1 / 2 : ℂ) • (ζ - ζᴴ) - ((c / 2 : ℝ) : ℂ) • 1 := ⟨_, rfl⟩
  have hEE : Eᴴ + E = -((c : ℂ) • 1) := by
    ext i j
    have s1 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have s2 : star (((c / 2 : ℝ)) : ℂ) = ((c / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    have s3 : star ((1 : M2) j i) = (1 : M2) i j := by rw [← conjTranspose_apply, conjTranspose_one]
    rw [hE]
    simp only [Matrix.add_apply, conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, star_sub, star_mul', star_star, s1, s2, s3]
    push_cast
    ring
  obtain ⟨M, hM⟩ : ∃ M, M = a - E * b := ⟨_, rfl⟩
  have hMG : Mᴴ * b + bᴴ * M - (c : ℂ) • (bᴴ * b) = aᴴ * b + bᴴ * a := by
    have h1 : bᴴ * Eᴴ * b + bᴴ * E * b = -((c : ℂ) • (bᴴ * b)) := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, hEE]
      simp
    have h2 : (c : ℂ) • (bᴴ * b) = -(bᴴ * Eᴴ * b + bᴴ * E * b) := by rw [h1, neg_neg]
    rw [hM, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, h2,
      ← Matrix.mul_assoc bᴴ E b]
    abel
  have hMH : (Mᴴ * b + bᴴ * M).PosSemidef := by
    have e : Mᴴ * b + bᴴ * M = (aᴴ * b + bᴴ * a) + (c : ℂ) • (bᴴ * b) := by rw [← hMG]; abel
    rw [e]
    exact hH.add ((posSemidef_conjTranspose_mul_self b).smul (by exact_mod_cast hc.le))
  have hD : ((1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1)).PosSemidef :=
    hY.smul (by
      have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hstep := det_mono_acc M b _ hMH hD
  have e1 : M + ((1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1)) * b = a - ζ * b := by
    have : (1 / 2 : ℂ) • (-(ζ + ζᴴ) - (c : ℂ) • 1) = E - ζ := by
      ext i j
      rw [hE]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply,
        smul_eq_mul]
      push_cast
      ring
    rw [this, hM, Matrix.sub_mul]
    abel
  rw [e1] at hstep
  have ht : ∀ i j, ‖(E + 1) i j‖ ≤ |C| / 2 + 1 + c / 2 := by
    intro i j
    have e2 : (E + 1) i j = (1 / 2 : ℂ) * (ζ - ζᴴ) i j + (1 - ((c / 2 : ℝ) : ℂ)) * (1 : M2) i j := by
      rw [hE]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h1 : ‖(1 : M2) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h2 : ‖(1 - ((c / 2 : ℝ) : ℂ))‖ ≤ 1 + c / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h3]
    have h4 := (hX i j).trans (le_abs_self C)
    have h5 : ‖(1 - ((c / 2 : ℝ) : ℂ))‖ * ‖(1 : M2) i j‖ ≤ (1 + c / 2) * 1 :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    linarith
  have hcmp := cmp_bdd hc M b (E + 1) (by rw [hMG]; exact hH) ht
  have e3 : M + (E + 1) * b = a + b := by
    rw [hM, Matrix.add_mul, Matrix.one_mul]
    abel
  rw [e3] at hcmp
  refine hcmp.trans ?_
  exact mul_le_mul_of_nonneg_left hstep (comparisonConstant_pos c C hc).le

theorem pair_std (L : Matrix RankFourIndex (Fin 2) ℂ) (ζ : M2) :
    (fromCols L (fromRows ζ 1)).det = (L.toRows₁ - ζ * L.toRows₂).det := by
  have : fromCols L (fromRows ζ 1) = fromBlocks L.toRows₁ ζ L.toRows₂ 1 := by
    ext (i | i) (j | j) <;> simp [toRows₁, toRows₂]
  rw [this, det_fromBlocks_one₂₂]

theorem gram_rows (L : Matrix RankFourIndex (Fin 2) ℂ) :
    Lᴴ * Sfm ℂ * L = (L.toRows₁)ᴴ * L.toRows₂ + (L.toRows₂)ᴴ * L.toRows₁ := by
  have hS : Sfm ℂ * L = fromRows L.toRows₂ L.toRows₁ := by
    ext (i | i) j <;> simp [Sfm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toRows₁, toRows₂]
  rw [Matrix.mul_assoc, hS]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, toRows₁, toRows₂, conjTranspose_apply]

end AccretiveTermComparison

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem term_domination : TermsDominateBasePoint F := by
  intro c C hc
  have hK := AccretiveTermComparison.comparisonConstant_pos c C hc
  refine ⟨(AccretiveTermComparison.comparisonConstant₂ c C ^ Fintype.card (InfinitePlace F))⁻¹, by positivity, fun ζ _ hz L hL => ?_⟩
  simp only [planeFramePairing₂, norm_prod]
  rw [inv_mul_le_iff₀ (by positivity)]
  have key : ∀ w : InfinitePlace F, ‖(fromCols (L.map w.embedding) (standardFrame₂ (fun _ => -1) w)).det‖ ≤
      AccretiveTermComparison.comparisonConstant₂ c C * ‖(fromCols (L.map w.embedding) (standardFrame₂ ζ w)).det‖ := by
    intro w
    have hG := hL.2 w
    rw [AccretiveTermComparison.gram_rows] at hG
    have := AccretiveTermComparison.place_bd hc _ _ (ζ w) hG (hz w).1 (hz w).2
    show ‖(fromCols (L.map w.embedding) (fromRows (-1) 1)).det‖ ≤
      AccretiveTermComparison.comparisonConstant₂ c C * ‖(fromCols (L.map w.embedding) (fromRows (ζ w) 1)).det‖
    rw [AccretiveTermComparison.pair_std, AccretiveTermComparison.pair_std]
    simpa [sub_eq_add_neg] using this
  calc _ ≤ ∏ w : InfinitePlace F, AccretiveTermComparison.comparisonConstant₂ c C * ‖(fromCols (L.map w.embedding) (standardFrame₂ ζ w)).det‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => key w
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem fromCols_chg (A B : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols A (B * h) = fromCols A B * fromBlocks 1 0 0 h := by
  rw [fromCols_mul_fromBlocks]; simp

theorem fromCols_rmul (A B : Matrix RankFourIndex (Fin 2) ℂ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols (A * a) B = fromCols A B * fromBlocks a 0 0 1 := by
  rw [fromCols_mul_fromBlocks]; simp

theorem planePairing_changeFrame (L : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) :
    planeFramePairing₂ L (changeFrame₃ Z h) = detProd h * planeFramePairing₂ L Z := by
  simp only [planeFramePairing₂, detProd, changeFrame₃, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [fromCols_chg, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, mul_comm]

theorem det_map_emb (w : InfinitePlace F) {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m F) :
    (a.map w.embedding).det = w.embedding a.det := by
  rw [RingHom.map_det]; rfl

def placeEmbeddingProduct (x : F) : ℂ := ∏ w : InfinitePlace F, w.embedding x

theorem planePairing_mul_right (L : Matrix RankFourIndex (Fin 2) F) (a : Matrix (Fin 2) (Fin 2) F) (Z : Frame₃ F) :
    planeFramePairing₂ (L * a) Z = placeEmbeddingProduct a.det * planeFramePairing₂ L Z := by
  simp only [planeFramePairing₂, placeEmbeddingProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, fromCols_rmul, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm,
    det_map_emb]

theorem fromCols_lmul (g : Matrix RankFourIndex RankFourIndex ℂ) (A B : Matrix RankFourIndex (Fin 2) ℂ) :
    fromCols (g * A) (g * B) = g * fromCols A B := by
  ext i (j | j) <;> simp [mul_apply, fromCols]

theorem planePairing_act (g : Matrix RankFourIndex RankFourIndex F) (M : Matrix RankFourIndex (Fin 2) F) (Z : Frame₃ F) :
    planeFramePairing₂ (g * M) (actF g Z) = placeEmbeddingProduct g.det * planeFramePairing₂ M Z := by
  simp only [planeFramePairing₂, placeEmbeddingProduct, actF, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.map_mul, fromCols_lmul, det_mul, det_map_emb]

theorem eisensteinSeries_changeFrame (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F) :
    poincareEisenstein Γ L k (changeFrame₃ Z h) = (detProd h ^ k)⁻¹ * poincareEisenstein Γ L k Z := by
  simp only [poincareEisenstein, planePairing_changeFrame, mul_pow, mul_inv]
  exact tsum_mul_left

theorem eisensteinSeries_homogeneous (Γ : Subgroup (GL RankFourIndex F)) (L : Matrix RankFourIndex (Fin 2) F) (k : ℕ) (Z : Frame₃ F) (h : PlacewiseMatrixTwo F)
    (hh : detProd h ≠ 0) : detProd h ^ k * poincareEisenstein Γ L k (changeFrame₃ Z h) = poincareEisenstein Γ L k Z := by
  rw [eisensteinSeries_changeFrame, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh), one_mul]

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stab_coeff {Γ : Subgroup (GL RankFourIndex F)} (L : Matrix RankFourIndex (Fin 2) F) (s : Γ)
    (hs : s ∈ subspaceStabilizer Γ (spanL L)) : ∃ A : Matrix (Fin 2) (Fin 2) F, s.1.val * L = L * A := by
  have hcol : ∀ j : Fin 2, ∃ a : Fin 2 → F, L *ᵥ a = s.1.val *ᵥ (L *ᵥ Pi.single j 1) := by
    intro j
    have hm : s.1.val *ᵥ (L *ᵥ Pi.single j 1) ∈ spanL L := (hs _).2 ⟨Pi.single j 1, rfl⟩
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, ha⟩
  choose a ha using hcol
  refine ⟨(Matrix.of fun i j => a j i), ?_⟩
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha j]
  congr 1
  ext i
  simp

def PUnit (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, γ.val.det = 1) ∧ ∀ L, IsSemi L → ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ A : Matrix (Fin 2) (Fin 2) F,
      s.1.val * L = L * A → ∀ k, Even k → placeEmbeddingProduct A.det ^ k = 1

theorem planePairing_pow_mul_stabilizer {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {k : ℕ}
    (hS : ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ A : Matrix (Fin 2) (Fin 2) F, s.1.val * L = L * A → placeEmbeddingProduct A.det ^ k = 1)
    (x s : Γ) (hs : s ∈ subspaceStabilizer Γ (spanL L)) (Z : Frame₃ F) :
    planeFramePairing₂ ((x * s).1.val * L) Z ^ k = planeFramePairing₂ (x.1.val * L) Z ^ k := by
  obtain ⟨A, hA⟩ := stab_coeff L s hs
  have e : (x * s).1.val * L = x.1.val * L * A := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hA, Matrix.mul_assoc]
  rw [e, planePairing_mul_right, mul_pow, hS s hs A hA, one_mul]

theorem eisensteinSeries_act_invariant {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {k : ℕ}
    (hD : ∀ γ ∈ Γ, γ.val.det = 1)
    (hS : ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ A : Matrix (Fin 2) (Fin 2) F, s.1.val * L = L * A → placeEmbeddingProduct A.det ^ k = 1)
    (g : Γ) (Z : Frame₃ F) : poincareEisenstein Γ L k (actF g.1.val Z) = poincareEisenstein Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L),
      planeFramePairing₂ (q.out.1.val * L) (actF g.1.val Z) ^ k = planeFramePairing₂ ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabilizer Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabilizer Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabilizer Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, planePairing_pow_mul_stabilizer hS _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, planePairing_act, hD g.1 g.2]
    simp only [placeEmbeddingProduct, map_one, Finset.prod_const_one, one_mul]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabilizer Γ (spanL L)) g⁻¹)
    (fun q => ((planeFramePairing₂ ((Quotient.out q).1.val * L) Z) ^ k)⁻¹)
  simp only [MulAction.toPerm_apply] at key
  unfold poincareEisenstein
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology Metric
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm

theorem fderiv_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) (z : E) (r M : ℝ)
    (hr : 0 < r) (hd : ∀ x ∈ ball z r, DifferentiableAt ℂ f x) (hM : ∀ x ∈ ball z r, ‖f x‖ ≤ M)
    (x : E) (hx : x ∈ ball z (r / 2)) : ‖fderiv ℂ f x‖ ≤ 4 * M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_ball_self hr))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R : ℝ := r / (4 * ‖v‖) with hR
  have hR0 : 0 < R := by positivity
  have hin : ∀ t : ℂ, ‖t‖ ≤ R → x + t • v ∈ ball z r := by
    intro t ht
    rw [mem_ball] at hx ⊢
    have h1 : ‖t • v‖ ≤ r / 4 := by
      rw [norm_smul]
      calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
        _ = r / 4 := by rw [hR]; field_simp
    calc dist (x + t • v) z ≤ dist x z + ‖t • v‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖x + t • v - z‖ = ‖(x - z) + t • v‖ := by abel_nf
            _ ≤ ‖x - z‖ + ‖t • v‖ := norm_add_le _ _
      _ < r := by linarith
  set g : ℂ → ℂ := fun t => f (x + t • v)
  have hgd : ∀ t : ℂ, ‖t‖ ≤ R → HasDerivAt g (fderiv ℂ f (x + t • v) v) t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hd _ (hin t ht)).hasFDerivAt.comp_hasDerivAt t hl
  have hcl : DiffContOnCl ℂ g (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hR0.ne']
    intro t ht
    exact (hgd t (by simpa using ht)).differentiableAt.differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hcl
    (fun t ht => hM _ (hin t (by simp at ht; linarith)))
  have h0 : deriv g 0 = fderiv ℂ f x v := by simpa using (hgd 0 (by simp [hR0.le])).deriv
  rw [h0] at hC
  calc ‖fderiv ℂ f x v‖ ≤ M / R := hC
    _ = 4 * M / r * ‖v‖ := by rw [hR]; field_simp

theorem hol_tsum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) (U : Set E)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hloc : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ x ∈ ball z r, ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) U := by
  intro z hz
  obtain ⟨r, hr, hU, u, hu, hb⟩ := hloc z hz
  have hd : ∀ i, ∀ x ∈ ball z r, DifferentiableAt ℂ (f i) x := fun i x hx =>
    (hf i x (hU hx)).differentiableAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hU)
  have hs : (ball z (r / 2)) ⊆ ball z r := ball_subset_ball (by linarith)
  have key := hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := fun i x => fderiv ℂ (f i) x)
    (u := fun i => 4 * u i / r) (hu.mul_left 4 |>.div_const r) isOpen_ball
    (convex_ball z (r / 2)).isPreconnected
    (fun i x hx => (hd i x (hs hx)).hasFDerivAt)
    (fun i x hx => fderiv_bound (f i) z r (u i) hr (hd i) (hb i) x hx) (mem_ball_self (by linarith))
    (Summable.of_norm_bounded hu fun i => hb i z (mem_ball_self hr)) (mem_ball_self (by linarith))
  exact key.differentiableAt.differentiableWithinAt

theorem hol_tsum' {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) (U : Set E)
    (hloc : ∀ z ∈ U, ∃ r > 0, ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ x ∈ ball z r, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) U := by
  intro z hz
  obtain ⟨r, hr, u, hu, hb⟩ := hloc z hz
  have hs : (ball z (r / 2)) ⊆ ball z r := ball_subset_ball (by linarith)
  have key := hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := fun i x => fderiv ℂ (f i) x)
    (u := fun i => 4 * u i / r) (hu.mul_left 4 |>.div_const r) isOpen_ball
    (convex_ball z (r / 2)).isPreconnected
    (fun i x hx => (hb i x (hs hx)).1.hasFDerivAt)
    (fun i x hx => fderiv_bound (f i) z r (u i) hr (fun y hy => (hb i y hy).1) (fun y hy => (hb i y hy).2) x hx)
    (mem_ball_self (by linarith))
    (Summable.of_norm_bounded hu fun i => (hb i z (mem_ball_self hr)).2) (mem_ball_self (by linarith))
  exact key.differentiableAt.differentiableWithinAt

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def TermsLocallySummableBound (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ Z : Frame₃ F, IsNeg Z → ∃ U ∈ 𝓝 Z, ∃ u : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ, Summable u ∧
      ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), ∀ Z' ∈ U,
        planeFramePairing₂ (q.out.1.val * L) Z' ≠ 0 ∧ ‖((planeFramePairing₂ (q.out.1.val * L) Z') ^ k)⁻¹‖ ≤ u q

def PGrowth (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  TSiegA F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∃ C c : ℝ, ∀ Z, IsNeg Z → ∀ H : ℝ, 1 ≤ H → (∀ v ∈ Λ, v ≠ 0 → 1 ≤ H * nrmF Z v) →
      (∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k ≤ C * H ^ c

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem entry_diff (w : InfinitePlace F) (i : RankFourIndex) (j : Fin 2) :
    Differentiable ℂ fun Z : Frame₃ F => Z w i j := by
  have h1 : Differentiable ℂ fun Z : Frame₃ F => (Z w : RankFourIndex → Fin 2 → ℂ) := differentiable_apply w
  have h2 : Differentiable ℂ fun x : RankFourIndex → Fin 2 → ℂ => x i j := by fun_prop
  exact h2.comp h1

theorem differentiable_planePairing (M : Matrix RankFourIndex (Fin 2) F) : Differentiable ℂ (planeFramePairing₂ M) := by
  have he : ∀ (w : InfinitePlace F) (i : RankFourIndex) (j : Fin 2 ⊕ Fin 2),
      Differentiable ℂ fun Z : Frame₃ F => fromCols (M.map w.embedding) (Z w) i j := by
    intro w i j
    rcases j with j | j
    · simp only [fromCols_apply_inl]; exact differentiable_const _
    · simp only [fromCols_apply_inr]; exact entry_diff w i j
  unfold planeFramePairing₂
  simp only [Matrix.det_apply]
  fun_prop

theorem eis_hol {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {k : ℕ}
    (hC : ∀ Z : Frame₃ F, IsNeg Z → ∃ U ∈ 𝓝 Z, ∃ u : Γ ⧸ subspaceStabilizer Γ (spanL L) → ℝ,
      Summable u ∧ ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L), ∀ Z' ∈ U,
        planeFramePairing₂ (q.out.1.val * L) Z' ≠ 0 ∧ ‖((planeFramePairing₂ (q.out.1.val * L) Z') ^ k)⁻¹‖ ≤ u q) :
    DifferentiableOn ℂ (poincareEisenstein Γ L k) {Z | IsNeg Z} := by
  refine hol_tsum' (fun (q : Γ ⧸ subspaceStabilizer Γ (spanL L)) (Z : Frame₃ F) => ((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹)
    {Z | IsNeg Z} ?_
  intro Z hZ
  obtain ⟨U, hU, u, hu, hb⟩ := hC Z hZ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, u, hu, fun q x hx => ⟨?_, (hb q x (hball hx)).2⟩⟩
  exact ((differentiable_planePairing _).differentiableAt.pow k).inv (pow_ne_zero _ (hb q x (hball hx)).1)

end

theorem eisenstein_moderateGrowth_of_unit (hU : PUnit F) (hC : TermsLocallySummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth₂ F := by
  intro hS Γ Λ n hA L hL k hk
  obtain ⟨hD, hSt⟩ := hU Γ Λ n hA
  have hS' := fun s hs A hA' => hSt L hL s hs A hA' k hk.1
  have hC' := hC Γ Λ n hA L hL k hk
  refine ⟨⟨eis_hol hC', fun Z h _ hh => eisensteinSeries_homogeneous Γ L k Z h hh, fun γ hγ Z _ => eisensteinSeries_act_invariant hD hS' ⟨γ, hγ⟩ Z⟩, ?_⟩
  obtain ⟨C, c, hCc⟩ := hG hS Γ Λ n hA L hL k hk
  refine ⟨C, c, fun Z hZ H hH hv => ?_⟩
  obtain ⟨U, hU', u, hu, hb⟩ := hC' Z hZ
  have hsum : Summable fun q : Γ ⧸ subspaceStabilizer Γ (spanL L) => ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q Z (mem_of_mem_nhds hU')).2) hu
  have h1 : ‖poincareEisenstein Γ L k Z‖ ≤ ∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    norm_tsum_le_tsum_norm hsum
  have hp : 0 ≤ petF Z ^ k := hk.1.pow_nonneg _
  calc ‖poincareEisenstein Γ L k Z‖ ^ 2 * petF Z ^ k
      ≤ (∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k := by
        gcongr
    _ ≤ C * H ^ c := hCc Z hZ H hH hv

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conj_emb (w : InfinitePlace F) (x : F) : w.embedding (cmConj F x) = conj (w.embedding x) :=
  IsCMField.complexEmbedding_complexConj (K := F) w.embedding x

theorem eq_one_of_int (x : F) (n : ℕ) (hn : 3 ≤ n) (hi : IsIntegral ℤ ((x - 1) / n))
    (hx : ∀ w : InfinitePlace F, ‖w.embedding x‖ = 1) : x = 1 := by
  by_contra hne
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hy : (x - 1) / n ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) hn0
  let a : 𝓞 F := ⟨(x - 1) / n, hi⟩
  have ha : a ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hlt : ∀ z : InfinitePlace F, z (a : F) < 1 := by
    intro z
    rw [← InfinitePlace.norm_embedding_eq]
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have e : z.embedding (a : F) = (z.embedding x - 1) / n := by
      show z.embedding ((x - 1) / n) = _
      simp [map_div₀]
    rw [e, norm_div, Complex.norm_natCast, div_lt_one (by linarith)]
    calc ‖z.embedding x - 1‖ ≤ ‖z.embedding x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hx z, norm_one]; norm_num
      _ < n := by linarith
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact absurd (InfinitePlace.one_le_of_lt_one (w := w) ha (fun z _ => hlt z)) (not_le.2 (hlt w))

theorem det_splitForm_ne_zero : (Sfm F).det ≠ 0 := by
  have h : Sfm F * Sfm F = 1 := by
    simp [Sfm, fromBlocks_multiply, fromBlocks_one]
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this

theorem norm_emb_of_conj_mul (u : F) (h : cmConj F u * u = 1) (w : InfinitePlace F) :
    ‖w.embedding u‖ = 1 := by
  have h1 : w.embedding u * conj (w.embedding u) = 1 := by
    rw [← conj_emb, ← map_mul, mul_comm, h, map_one]
  rw [Complex.mul_conj'] at h1
  have h2 : ‖w.embedding u‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (w.embedding u)]

def LatticeDetIntegrality (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n →
    (∀ γ ∈ Γ, IsIntegral ℤ ((γ.val.det - 1) / n)) ∧ ∀ L, IsSemi L → ∀ s ∈ subspaceStabilizer Γ (spanL L),
      ∀ A : Matrix (Fin 2) (Fin 2) F, s.1.val * L = L * A →
        IsIntegral ℤ A.det ∧ IsIntegral ℤ A.det⁻¹ ∧ IsIntegral ℤ ((A.det - 1) / n)

theorem det_one_of {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ} (hA : Arith Γ Λ n)
    (hI : ∀ γ ∈ Γ, IsIntegral ℤ ((γ.val.det - 1) / n)) (γ : GL RankFourIndex F) (hγ : γ ∈ Γ) : γ.val.det = 1 := by
  have hu := congrArg Matrix.det (hA.uni γ hγ)
  have e : (γ.val.map (cmConj F)).det = cmConj F γ.val.det := by rw [RingHom.map_det]; rfl
  rw [det_mul, det_mul, det_transpose, e] at hu
  have hc : cmConj F γ.val.det * γ.val.det = 1 := by
    have := det_splitForm_ne_zero (F := F)
    have h2 : (cmConj F γ.val.det * γ.val.det) * (Sfm F).det = 1 * (Sfm F).det := by
      linear_combination hu
    exact mul_right_cancel₀ this h2
  exact eq_one_of_int _ n (by have := hA.ten; omega) (hI γ hγ) (norm_emb_of_conj_mul _ hc)

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem placeEmbeddingProduct_sq_of_real (u : F) (hc : cmConj F u = u) :
    placeEmbeddingProduct u ^ 2 = ((∏ w : InfinitePlace F, w u ^ InfinitePlace.mult w : ℝ) : ℂ) := by
  simp only [IsTotallyComplex.mult_eq, placeEmbeddingProduct, ← Finset.prod_pow]
  push_cast
  refine Finset.prod_congr rfl fun w _ => ?_
  have h1 : conj (w.embedding u) = w.embedding u := by rw [← conj_emb, hc]
  rw [← InfinitePlace.norm_embedding_eq, ← Complex.mul_conj', h1, sq]

theorem placeEmbeddingProduct_pow_unit (u : F) (hu : IsIntegral ℤ u) (hu' : IsIntegral ℤ u⁻¹) (hu0 : u ≠ 0)
    (hc : cmConj F u = u) (k : ℕ) (hk : Even k) : placeEmbeddingProduct u ^ k = 1 := by
  let a : 𝓞 F := ⟨u, hu⟩
  let b : 𝓞 F := ⟨u⁻¹, hu'⟩
  have hab : a * b = 1 := Subtype.ext (by show u * u⁻¹ = (1 : F); exact mul_inv_cancel₀ hu0)
  have hunit : IsUnit a := isUnit_iff_exists_inv.2 ⟨b, hab⟩
  have hN0 := NumberField.Units.norm F hunit.unit
  have hN : |Algebra.norm ℚ u| = 1 := by
    rw [IsUnit.unit_spec] at hN0
    exact hN0
  have hsq : placeEmbeddingProduct u ^ 2 = 1 := by
    rw [placeEmbeddingProduct_sq_of_real u hc, InfinitePlace.prod_eq_abs_norm, hN]
    simp
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, hsq, one_pow]

theorem int_conj {x : F} (hx : IsIntegral ℤ x) : IsIntegral ℤ (cmConj F x) :=
  hx.map (cmConj F).toIntAlgHom

theorem real_of_int (u : F) (n : ℕ) (hn : 3 ≤ n) (hu0 : u ≠ 0) (hu' : IsIntegral ℤ u⁻¹)
    (h1 : IsIntegral ℤ ((u - 1) / n)) : cmConj F u = u := by
  have hc0 : cmConj F u ≠ 0 := (map_ne_zero _).2 hu0
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hζ : u / cmConj F u = 1 := by
    refine eq_one_of_int _ n hn ?_ fun w => ?_
    · have e : (u / cmConj F u - 1) / n = ((u - 1) / n - cmConj F ((u - 1) / n)) * cmConj F u⁻¹ := by
        simp only [map_div₀, map_sub, map_one, map_natCast, map_inv₀]
        field_simp
        ring
      rw [e]
      exact (h1.sub (int_conj h1)).mul (int_conj hu')
    · rw [map_div₀, conj_emb, norm_div, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.2 ((map_ne_zero _).2 hu0))
  exact ((div_eq_one_iff_eq hc0).1 hζ).symm

theorem det_ne_of_stab {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} (hL : IsSemi L) (s : Γ)
    (A : Matrix (Fin 2) (Fin 2) F) (hsA : s.1.val * L = L * A) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : s.1.val *ᵥ (L *ᵥ v) = 0 := by
    rw [mulVec_mulVec, hsA, ← mulVec_mulVec, hAv, mulVec_zero]
  have h2 : L *ᵥ v = 0 := by
    have := congrArg (fun x => (s.1⁻¹).val *ᵥ x) h1
    simp only [mulVec_mulVec, mulVec_zero] at this
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
  exact hv (hL.1 (by rw [h2, mulVec_zero]))

theorem unit_of_int (hI : LatticeDetIntegrality F) : PUnit F := by
  intro Γ Λ n hA
  obtain ⟨hD, hS⟩ := hI Γ Λ n hA
  have hn : 3 ≤ n := by have := hA.ten; omega
  refine ⟨det_one_of hA hD, fun L hL s _ A hsA k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS L hL s ‹_› A hsA
  have hne := det_ne_of_stab hL s A hsA
  exact placeEmbeddingProduct_pow_unit _ h1 h2 hne (real_of_int _ n hn hne h2 h3) k hk

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def detSet (M : Submodule (𝓞 F) (ι → F)) : Set F :=
  {d | ∃ R : ι → ι → F, (∀ j, R j ∈ M) ∧ d = (Matrix.of R).det}

theorem det_of_eq (R : ι → ι → F) : (Matrix.of R).det = Matrix.detRowAlternating R := rfl

theorem smul_ofInt (c : 𝓞 F) (v : ι → F) : c • v = (c : F) • v := by
  ext i
  simp only [Pi.smul_apply]
  rw [Algebra.smul_def]
  rfl

theorem detSpan_fg (M : Submodule (𝓞 F) (ι → F)) (hM : M.FG) :
    (Submodule.span (𝓞 F) (detSet M)).FG := by
  classical
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hM
  have hgM : ∀ a, g a ∈ M := fun a => hg ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨(Finset.univ : Finset (ι → Fin m)).image (fun r => (Matrix.of fun j => g (r j)).det), ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro d hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hd
    obtain ⟨r, rfl⟩ := hd
    exact Submodule.subset_span ⟨_, fun j => hgM (r j), rfl⟩
  · rw [Submodule.span_le]
    rintro d ⟨R, hR, rfl⟩
    have hc : ∀ j, ∃ c : Fin m → 𝓞 F, ∑ a, c a • g a = R j := fun j =>
      (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).1 (hg ▸ hR j)
    choose c hc using hc
    have hR' : R = fun j => ∑ a, (c j a : F) • g a := by
      funext j; rw [← hc j]; simp only [smul_ofInt]
    have e : (Matrix.of R).det =
        ∑ r : ι → Fin m, (∏ j, (c j (r j) : F)) * (Matrix.of fun j => g (r j)).det := by
      rw [det_of_eq, hR']
      have key := (Matrix.detRowAlternating (n := ι) (R := F)).toMultilinearMap.map_sum
        (fun j a => (c j a : F) • g a)
      simp only [AlternatingMap.coe_multilinearMap] at key
      rw [key]
      refine Finset.sum_congr rfl fun r _ => ?_
      have k2 := (Matrix.detRowAlternating (n := ι) (R := F)).toMultilinearMap.map_smul_univ
        (fun j => (c j (r j) : F)) (fun j => g (r j))
      simp only [AlternatingMap.coe_multilinearMap, smul_eq_mul] at k2
      rw [k2]; rfl
    rw [e]
    refine Submodule.sum_mem _ fun r _ => ?_
    have e2 : (∏ j, (c j (r j) : F)) * (Matrix.of fun j => g (r j)).det =
        (∏ j, c j (r j)) • (Matrix.of fun j => g (r j)).det := by
      rw [Algebra.smul_def]; simp
    rw [e2]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp

theorem int_of_span {N : Submodule (𝓞 F) F} (hN : N.FG) (hN0 : N ≠ ⊥) (x : F)
    (hx : ∀ d ∈ N, x * d ∈ N) : IsIntegral ℤ x := by
  have h1 : IsIntegral (𝓞 F) x := isIntegral_of_smul_mem_submodule N hN0 hN x hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact y.2

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem of_mulVec (R : ι → ι → F) (B : Matrix ι ι F) :
    (Matrix.of fun j => B *ᵥ R j) = Matrix.of R * Bᵀ := by
  ext j i; simp [mulVec, dotProduct, mul_apply, mul_comm]

theorem detSpan_mul {M : Submodule (𝓞 F) (ι → F)} (x : F)
    (hx : ∀ d ∈ detSet M, x * d ∈ Submodule.span (𝓞 F) (detSet M)) :
    ∀ d ∈ Submodule.span (𝓞 F) (detSet M), x * d ∈ Submodule.span (𝓞 F) (detSet M) := by
  intro d hd
  have h : Submodule.span (𝓞 F) (detSet M) ≤
      (Submodule.span (𝓞 F) (detSet M)).comap (LinearMap.mulLeft (𝓞 F) x) := Submodule.span_le.2 hx
  exact h hd

theorem detSpan_ne (M : Submodule (𝓞 F) (ι → F)) (R0 : ι → ι → F) (hR0 : ∀ j, R0 j ∈ M)
    (h0 : (Matrix.of R0).det ≠ 0) : Submodule.span (𝓞 F) (detSet M) ≠ ⊥ := by
  intro h
  have hm : (Matrix.of R0).det ∈ Submodule.span (𝓞 F) (detSet M) := Submodule.subset_span ⟨R0, hR0, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact h0 hm

theorem det_int (M : Submodule (𝓞 F) (ι → F)) (hM : M.FG) (R0 : ι → ι → F) (hR0 : ∀ j, R0 j ∈ M)
    (h0 : (Matrix.of R0).det ≠ 0) (B : Matrix ι ι F) (hB : ∀ v ∈ M, B *ᵥ v ∈ M) : IsIntegral ℤ B.det := by
  refine int_of_span (detSpan_fg M hM) (detSpan_ne M R0 hR0 h0) _ (detSpan_mul _ ?_)
  rintro d ⟨R, hR, rfl⟩
  refine Submodule.subset_span ⟨fun j => B *ᵥ R j, fun j => hB _ (hR j), ?_⟩
  rw [of_mulVec, det_mul, det_transpose, mul_comm]

theorem det_cong (M : Submodule (𝓞 F) (ι → F)) (hM : M.FG) (R0 : ι → ι → F) (hR0 : ∀ j, R0 j ∈ M)
    (h0 : (Matrix.of R0).det ≠ 0) (n : ℕ) (hn : 0 < n) (T : Matrix ι ι F)
    (hT : ∀ v ∈ M, ∃ v' ∈ M, T *ᵥ v - v = n • v') : IsIntegral ℤ ((T.det - 1) / n) := by
  classical
  refine int_of_span (detSpan_fg M hM) (detSpan_ne M R0 hR0 h0) _ (detSpan_mul _ ?_)
  rintro d ⟨R, hR, rfl⟩
  have hU : ∀ j, ∃ u ∈ M, T *ᵥ R j - R j = n • u := fun j => hT _ (hR j)
  choose U hUM hU using hU
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set f := (Matrix.detRowAlternating (n := ι) (R := F)).toMultilinearMap with hf
  have hrows : (fun j => T *ᵥ R j) = R + fun j => (n : F) • U j := by
    funext j
    rw [Pi.add_apply, Nat.cast_smul_eq_nsmul F, ← hU j]
    abel
  have e1 : T.det * (Matrix.of R).det = f (R + fun j => (n : F) • U j) := by
    rw [← hrows]
    show T.det * (Matrix.of R).det = (Matrix.of fun j => T *ᵥ R j).det
    rw [of_mulVec, det_mul, det_transpose, mul_comm]
  have e2 : f (R + fun j => (n : F) • U j) =
      ∑ s : Finset ι, f (s.piecewise R fun j => (n : F) • U j) := f.map_add_univ _ _
  have e3 : ∀ s : Finset ι, f (s.piecewise R fun j => (n : F) • U j) =
      (n : F) ^ (sᶜ).card * f (s.piecewise R U) := by
    intro s
    have h : (s.piecewise R fun j => (n : F) • U j) =
        fun j => (if j ∈ s then 1 else (n : F)) • s.piecewise R U j := by
      funext j; by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
    rw [h, f.map_smul_univ, smul_eq_mul]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    rw [Finset.compl_eq_univ_sdiff, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum := e1.trans (e2.trans (Finset.sum_congr rfl fun s _ => e3 s))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)] at hsum
  simp only [Finset.compl_univ, Finset.card_empty, pow_zero, one_mul, Finset.piecewise_univ] at hsum
  have hd : (Matrix.of R).det = f R := rfl
  have e4 : (T.det - 1) / n * (Matrix.of R).det =
      ∑ s ∈ Finset.univ.erase Finset.univ, (n : F) ^ ((sᶜ).card - 1) * f (s.piecewise R U) := by
    rw [div_mul_eq_mul_div, sub_mul, hsum, one_mul, ← hd, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hc : (sᶜ).card ≠ 0 := by
      rw [Ne, Finset.card_eq_zero, Finset.compl_eq_empty_iff]
      exact Finset.ne_of_mem_erase hs
    obtain ⟨c, hc'⟩ : ∃ c, (sᶜ).card = c + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hc).symm⟩
    rw [hc', Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [e4]
  refine Submodule.sum_mem _ fun s _ => ?_
  have e5 : (n : F) ^ ((sᶜ).card - 1) * f (s.piecewise R U) =
      ((n : 𝓞 F) ^ ((sᶜ).card - 1)) • (Matrix.of (s.piecewise R U)).det := by
    rw [Algebra.smul_def, map_pow, map_natCast]
    rfl
  rw [e5]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun j => ?_, rfl⟩)
  by_cases hj : j ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hj]; exact hR j
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]; exact hUM j

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F]

theorem exists_basis_rows {ι : Type} [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F))
    (hsp : Submodule.span F (M : Set (ι → F)) = ⊤) :
    ∃ R0 : ι → ι → F, (∀ j, R0 j ∈ M) ∧ (Matrix.of R0).det ≠ 0 := by
  obtain ⟨b, hbM, hbsp, hli⟩ := exists_linearIndependent F (M : Set (ι → F))
  rw [hsp] at hbsp
  have hsp' : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → ι → F)) := by
    rw [Subtype.range_coe, hbsp]
  let e : b ≃ ι := (Module.Basis.mk hli hsp').indexEquiv (Pi.basisFun F ι)
  refine ⟨fun j => (e.symm j : ι → F), fun j => hbM (e.symm j).2, ?_⟩
  have hli' : LinearIndependent F (Matrix.of fun j => (e.symm j : ι → F)).row :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli'
  exact hli'.ne_zero

theorem latDet_gen : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F)), M.FG →
    Submodule.span F (M : Set (ι → F)) = ⊤ → ∀ B : Matrix ι ι F, (∀ v ∈ M, B *ᵥ v ∈ M) →
      ∀ n : ℕ, 0 < n → IsIntegral ℤ B.det ∧ IsIntegral ℤ (((1 + (n : F) • B).det - 1) / n) := by
  intro ι _ _ M hM hsp B hB n hn
  obtain ⟨R0, hR0, h0⟩ := exists_basis_rows M hsp
  refine ⟨det_int M hM R0 hR0 h0 B hB, det_cong M hM R0 hR0 h0 n hn _ fun v hv => ⟨B *ᵥ v, hB v hv, ?_⟩⟩
  rw [add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_left, Nat.cast_smul_eq_nsmul]

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology Metric
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem termsCosetInvariant_of_unit (hU : PUnit F) : TermsCosetInvariant F := by
  intro Γ Λ n hA L hL k hk
  obtain ⟨hD, hS⟩ := hU Γ Λ n hA
  refine ⟨fun γ s hs Z => planePairing_pow_mul_stabilizer (fun s hs A hA' => hS L hL s hs A hA' k hk.1) γ s hs Z,
    fun γ hγ M Z => ?_⟩
  rw [planePairing_act, hD γ hγ]
  simp only [placeEmbeddingProduct, map_one, Finset.prod_const_one, one_mul]

theorem eisensteinSeries_act_of_cosetInvariant {Γ : Subgroup (GL RankFourIndex F)} {L : Matrix RankFourIndex (Fin 2) F} {k : ℕ}
    (hP : ∀ γ ∈ Γ, ∀ (M : Matrix RankFourIndex (Fin 2) F) Z, planeFramePairing₂ (γ.val * M) (actF γ.val Z) = planeFramePairing₂ M Z)
    (hT : ∀ γ : Γ, ∀ s ∈ subspaceStabilizer Γ (spanL L), ∀ Z, planeFramePairing₂ ((γ * s).1.val * L) Z ^ k = planeFramePairing₂ (γ.1.val * L) Z ^ k)
    (g : Γ) (Z : Frame₃ F) : poincareEisenstein Γ L k (actF g.1.val Z) = poincareEisenstein Γ L k Z := by
  have h1 : ∀ q : Γ ⧸ subspaceStabilizer Γ (spanL L),
      planeFramePairing₂ (q.out.1.val * L) (actF g.1.val Z) ^ k =
        planeFramePairing₂ ((Quotient.out (g⁻¹ • q : Γ ⧸ subspaceStabilizer Γ (spanL L))).1.val * L) Z ^ k := by
    intro q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (subspaceStabilizer Γ (spanL L)) (g⁻¹ * q.out)
    have e1 : g⁻¹ • q = (QuotientGroup.mk (g⁻¹ * q.out) : Γ ⧸ subspaceStabilizer Γ (spanL L)) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [e1, hs, hT _ _ s.2]
    have e2 : g.1.val * ((g⁻¹ * q.out).1.val * L) = q.out.1.val * L := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc,
        mul_inv_cancel, one_mul]
    rw [← e2, hP g.1 g.2]
  have key := Equiv.tsum_eq (MulAction.toPerm (α := Γ) (β := Γ ⧸ subspaceStabilizer Γ (spanL L)) g⁻¹)
    (fun q => ((planeFramePairing₂ ((Quotient.out q).1.val * L) Z) ^ k)⁻¹)
  simp only [MulAction.toPerm_apply] at key
  unfold poincareEisenstein
  rw [← key]
  exact tsum_congr fun q => by rw [h1 q]

theorem eisenstein_moderateGrowth_of_cosetInvariant (hE : TermsCosetInvariant F) (hC : TermsLocallySummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth₂ F := by
  intro hS Γ Λ n hA L hL k hk
  obtain ⟨hT, hP⟩ := hE Γ Λ n hA L hL k hk
  have hC' := hC Γ Λ n hA L hL k hk
  refine ⟨⟨eis_hol hC', fun Z h _ hh => eisensteinSeries_homogeneous Γ L k Z h hh,
    fun γ hγ Z _ => eisensteinSeries_act_of_cosetInvariant hP hT ⟨γ, hγ⟩ Z⟩, ?_⟩
  obtain ⟨C, c, hCc⟩ := hG hS Γ Λ n hA L hL k hk
  refine ⟨C, c, fun Z hZ H hH hv => ?_⟩
  obtain ⟨U, hU', u, hu, hb⟩ := hC' Z hZ
  have hsum : Summable fun q : Γ ⧸ subspaceStabilizer Γ (spanL L) => ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => (hb q Z (mem_of_mem_nhds hU')).2) hu
  have h1 : ‖poincareEisenstein Γ L k Z‖ ≤ ∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖ :=
    norm_tsum_le_tsum_norm hsum
  have hp : 0 ≤ petF Z ^ k := hk.1.pow_nonneg _
  calc ‖poincareEisenstein Γ L k Z‖ ^ 2 * petF Z ^ k
      ≤ (∑' q : Γ ⧸ subspaceStabilizer Γ (spanL L), ‖((planeFramePairing₂ (q.out.1.val * L) Z) ^ k)⁻¹‖) ^ 2 * petF Z ^ k := by
        gcongr
    _ ≤ C * H ^ c := hCc Z hZ H hH hv

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField
noncomputable section
namespace UniformisedCompactification.EisensteinHermitianForm
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem termsCosetInvariant_of_integrality (hI : LatticeDetIntegrality F) : TermsCosetInvariant F := termsCosetInvariant_of_unit (unit_of_int hI)

theorem eisenstein_moderateGrowth_of_integrality (hI : LatticeDetIntegrality F) (hC : TermsLocallySummableBound F) (hG : PGrowth F) : EisensteinModerateGrowth₂ F :=
  eisenstein_moderateGrowth_of_unit (unit_of_int hI) hC hG

end UniformisedCompactification.EisensteinHermitianForm
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UniformisedCompactification
namespace AccretiveTermComparison
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def LatDet (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F)), M.FG →
    Submodule.span F (M : Set (ι → F)) = ⊤ → ∀ B : Matrix ι ι F, (∀ v ∈ M, B *ᵥ v ∈ M) →
    ∀ n : ℕ, 0 < n → IsIntegral ℤ B.det ∧ IsIntegral ℤ (((1 + (n : F) • B).det - 1) / n)

theorem ringOfIntegers_smul_eq_algebraMap_mul (d : 𝓞 F) (x : F) : d • x = algebraMap (𝓞 F) F d * x := Algebra.smul_def _ _

theorem exists_mul_mem {ι : Type} (M : Submodule (𝓞 F) (ι → F))
    (hs : Submodule.span F (M : Set (ι → F)) = ⊤) (v : ι → F) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ d • v ∈ M := by
  have hv : v ∈ Submodule.span F (M : Set (ι → F)) := by rw [hs]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨e, he, hey⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    rw [smul_add]
    refine M.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact M.smul_mem _ hdx
    · rw [mul_smul]; exact M.smul_mem _ hey
  | smul a x _ hx =>
    obtain ⟨d, hd, hdx⟩ := hx
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqF : algebraMap (𝓞 F) F q ≠ 0 := by
      simpa using hq0
    refine ⟨q * d, mul_ne_zero hq0 hd, ?_⟩
    have e : (q * d) • ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) • x) = p • (d • x) := by
      ext i
      simp only [Pi.smul_apply, ringOfIntegers_smul_eq_algebraMap_mul, smul_eq_mul, map_mul]
      field_simp
    rw [e]
    exact M.smul_mem _ hdx

def planeCoordinateLattice (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (L : Matrix RankFourIndex (Fin 2) F) : Submodule (𝓞 F) (Fin 2 → F) :=
  Λ.comap (L.mulVecLin.restrictScalars (𝓞 F))

theorem planeCoordinateLattice_fg {Λ : Submodule (𝓞 F) (RankFourIndex → F)} (hf : Λ.FG) {L : Matrix RankFourIndex (Fin 2) F}
    (hL : Function.Injective L.mulVec) : (planeCoordinateLattice Λ L).FG := by
  have hle : (planeCoordinateLattice Λ L).map (L.mulVecLin.restrictScalars (𝓞 F)) ≤ Λ := Submodule.map_comap_le _ _
  have h1 : ((planeCoordinateLattice Λ L).map (L.mulVecLin.restrictScalars (𝓞 F))).FG := by
    exact Submodule.FG.of_le hf hle
  exact Submodule.fg_of_fg_map_injective _ hL h1

theorem span_planeCoordinateLattice {Λ : Submodule (𝓞 F) (RankFourIndex → F)}
    (hs : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) (L : Matrix RankFourIndex (Fin 2) F) :
    Submodule.span F (planeCoordinateLattice Λ L : Set (Fin 2 → F)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨d, hd, hm⟩ := exists_mul_mem Λ hs (L *ᵥ a)
  have hdF : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd
  have h1 : d • a ∈ planeCoordinateLattice Λ L := by
    show L *ᵥ (d • a) ∈ Λ
    have : L *ᵥ (d • a) = d • (L *ᵥ a) := by
      ext i
      simp only [Pi.smul_apply, ringOfIntegers_smul_eq_algebraMap_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rwa [this]
  have e : a = (algebraMap (𝓞 F) F d)⁻¹ • (d • a) := by
    ext i
    simp only [Pi.smul_apply, ringOfIntegers_smul_eq_algebraMap_mul, smul_eq_mul]
    field_simp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

theorem core_lat (hG : LatDet F) {ι : Type} [Fintype ι] [DecidableEq ι] (M : Submodule (𝓞 F) (ι → F))
    (hf : M.FG) (hp : Submodule.span F (M : Set (ι → F)) = ⊤) (T : Matrix ι ι F) (n : ℕ) (hn : 0 < n)
    (hlev : ∀ v ∈ M, ∃ v' ∈ M, T *ᵥ v - v = n • v') :
    IsIntegral ℤ T.det ∧ IsIntegral ℤ ((T.det - 1) / n) := by
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨B, hBd⟩ : ∃ B : Matrix ι ι F, B = (n : F)⁻¹ • (T - 1) := ⟨_, rfl⟩
  have hB : ∀ v ∈ M, B *ᵥ v ∈ M := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hlev v hv
    have : B *ᵥ v = v' := by
      rw [hBd, smul_mulVec, sub_mulVec, one_mulVec, e]
      ext i
      simp [hn0]
    rwa [this]
  have hT : ∀ v ∈ M, T *ᵥ v ∈ M := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hlev v hv
    have : T *ᵥ v = v + n • v' := by rw [← e]; abel
    rw [this]
    exact M.add_mem hv (nsmul_mem hv' n)
  have hTB : 1 + (n : F) • B = T := by
    rw [hBd, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    abel
  have h2 := (hG ι M hf hp B hB n hn).2
  rw [hTB] at h2
  exact ⟨(hG ι M hf hp T hT 1 one_pos).1, h2⟩

theorem lat_aux (hG : LatDet F) {Γ : Subgroup (GL RankFourIndex F)} {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {n : ℕ}
    (hA : Arith Γ Λ n) {L : Matrix RankFourIndex (Fin 2) F} (hL : Function.Injective L.mulVec) (s : GL RankFourIndex F)
    (hs : s ∈ Γ) (A : Matrix (Fin 2) (Fin 2) F) (hsA : s.val * L = L * A) :
    IsIntegral ℤ A.det ∧ IsIntegral ℤ ((A.det - 1) / n) := by
  have hn : 0 < n := by have := hA.ten; omega
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine core_lat hG (planeCoordinateLattice Λ L) (planeCoordinateLattice_fg hA.fg hL) (span_planeCoordinateLattice hA.span L) A n hn fun v hv => ?_
  obtain ⟨v', hv', e⟩ := hA.lev s hs (L *ᵥ v) hv
  have hLA : L *ᵥ (A *ᵥ v) = s.val *ᵥ (L *ᵥ v) := by rw [mulVec_mulVec, mulVec_mulVec, hsA]
  refine ⟨(n : F)⁻¹ • (A *ᵥ v - v), ?_, ?_⟩
  · show L *ᵥ ((n : F)⁻¹ • (A *ᵥ v - v)) ∈ Λ
    have : L *ᵥ ((n : F)⁻¹ • (A *ᵥ v - v)) = v' := by
      rw [mulVec_smul, mulVec_sub, hLA, e]
      ext i
      simp [hn0]
    rwa [this]
  · generalize A *ᵥ v - v = x
    ext i
    simp [hn0]

theorem latticeDetIntegrality_of_latDet (hG : LatDet F) : EisensteinHermitianForm.LatticeDetIntegrality F := by
  intro Γ Λ n hA
  have hn : 0 < n := by have := hA.ten; omega
  refine ⟨fun γ hγ => (core_lat hG Λ hA.fg hA.span γ.val n hn (hA.lev γ hγ)).2, fun L hL s hs A hsA => ?_⟩
  obtain ⟨h1, h2⟩ := lat_aux hG hA hL.1 s.1 s.2 A hsA
  obtain ⟨A', hA'⟩ := EisensteinHermitianForm.stab_coeff L s⁻¹ (inv_mem hs)
  obtain ⟨h3, -⟩ := lat_aux hG hA hL.1 (s⁻¹).1 (s⁻¹).2 A' hA'
  have hone : A * A' = 1 := by
    have e : L * (A * A') = L := by
      have e1 : s.1.val * (s⁻¹).1.val = 1 := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
        simp
      rw [← Matrix.mul_assoc, ← hsA, Matrix.mul_assoc, ← hA', ← Matrix.mul_assoc, e1, Matrix.one_mul]
    refine Matrix.ext_of_mulVec_single fun j => hL.1 ?_
    show L *ᵥ _ = L *ᵥ _
    rw [mulVec_mulVec, e, one_mulVec]
  have hdet : A.det * A'.det = 1 := by rw [← det_mul, hone, det_one]
  have hinv : A.det⁻¹ = A'.det := (eq_inv_of_mul_eq_one_right hdet).symm
  exact ⟨h1, by rwa [hinv], h2⟩

end AccretiveTermComparison
end UniformisedCompactification
end
end
section
open NumberField
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem latDetA : AccretiveTermComparison.LatDet F := fun ι _ _ M hf hs B hB n hn => EisensteinHermitianForm.latDet_gen ι M hf hs B hB n hn

theorem eisensteinHermitianForm_pInt_holds : EisensteinHermitianForm.LatticeDetIntegrality F := AccretiveTermComparison.latticeDetIntegrality_of_latDet latDetA

theorem termsCosetInvariant_holds : TermsCosetInvariant F := EisensteinHermitianForm.termsCosetInvariant_of_integrality eisensteinHermitianForm_pInt_holds

end UniformisedCompactification
end
end
section
open NumberField
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem eisenstein_moderateGrowth_of_analytic (hC : EisensteinHermitianForm.TermsLocallySummableBound F) (hG : EisensteinHermitianForm.PGrowth F) : EisensteinModerateGrowth₂ F :=
  EisensteinHermitianForm.eisenstein_moderateGrowth_of_integrality eisensteinHermitianForm_pInt_holds hC hG

end UniformisedCompactification
end
end

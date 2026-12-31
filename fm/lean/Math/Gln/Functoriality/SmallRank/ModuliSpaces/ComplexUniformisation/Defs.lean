import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.LinearAlgebra.HermitianForms.LandherrRankFourStatement
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate
noncomputable section
namespace MiddleDegreeVanishing
section grp
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def GUa : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) where
  carrier := {g | ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ, g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, hμ⟩ ⟨ν, hν⟩
    refine ⟨μ * ν, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    simp [mul_comm]
  inv_mem' := by
    rintro a ⟨μ, hμ⟩
    refine ⟨μ⁻¹, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.val) * (a⁻¹).val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    calc _ = (((μ⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • ((μ : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) •
          ((a⁻¹).valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a⁻¹).val) := by
          rw [smul_smul, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
      _ = _ := by rw [e]
def GUq : Subgroup (GL (UnitaryLift.EvenUnitaryIndex 2) F) where
  carrier := {g | ∃ c : ℚ, 0 < c ∧ g.valᴴ * UnitaryLift.EvenFormMatrix 2 F * g.val = (c : F) • UnitaryLift.EvenFormMatrix 2 F}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨μ, h0, hμ⟩ ⟨ν, h1, hν⟩
    refine ⟨μ * ν, mul_pos h0 h1, ?_⟩
    rw [Units.val_mul, conjTranspose_mul, show b.valᴴ * a.valᴴ * UnitaryLift.EvenFormMatrix 2 F * (a.val * b.val) =
      b.valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix 2 F * a.val) * b.val by simp only [Matrix.mul_assoc], hμ, Matrix.mul_smul,
      Matrix.smul_mul, hν, smul_smul]
    push_cast; ring_nf
  inv_mem' := by
    rintro a ⟨μ, h0, hμ⟩
    refine ⟨μ⁻¹, inv_pos.2 h0, ?_⟩
    have e : (a⁻¹).valᴴ * (a.valᴴ * UnitaryLift.EvenFormMatrix 2 F * a.val) * (a⁻¹).val = UnitaryLift.EvenFormMatrix 2 F := by
      have h1 : (a⁻¹).valᴴ * a.valᴴ = 1 := by
        rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
      have h2 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc _ = ((a⁻¹).valᴴ * a.valᴴ) * UnitaryLift.EvenFormMatrix 2 F * (a.val * (a⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hμ, Matrix.mul_smul, Matrix.smul_mul] at e
    have hμ' : (μ : F) ≠ 0 := by exact_mod_cast h0.ne'
    calc _ = ((μ⁻¹ : ℚ) : F) • (μ : F) • ((a⁻¹).valᴴ * UnitaryLift.EvenFormMatrix 2 F * (a⁻¹).val) := by
          rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ hμ', one_smul]
      _ = _ := by rw [e]
end grp
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification UniformisedCompactification.MajorantStandardSequence

def realQuadraticForm (M : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem majorant_eq_realQuadraticForm (z : Matrix RankFourIndex (Fin 2) ℂ) (x : RankFourIndex → ℂ) : majorantNormSq₂ z x = realQuadraticForm (majorantMatrix₂ z) x := rfl

theorem majorantMatrix_mul_right₃ (z : Matrix RankFourIndex (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) (hd : h.det ≠ 0) :
    majorantMatrix₂ (z * h) = majorantMatrix₂ z := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hu' : IsUnit hᴴ.det := by
    rw [det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hd)
  have e : (z * h)ᴴ * Sfm ℂ * (z * h) = hᴴ * (zᴴ * Sfm ℂ * z) * h := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold majorantMatrix₂
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.nonsing_inv_mul_cancel_left _ _ hu']

theorem majorantMatrix_isometry_mul (g : Matrix RankFourIndex RankFourIndex ℂ) (z : Matrix RankFourIndex (Fin 2) ℂ) (hg : gᴴ * Sfm ℂ * g = Sfm ℂ) :
    gᴴ * majorantMatrix₂ (g * z) * g = majorantMatrix₂ z := by
  have e : (g * z)ᴴ * Sfm ℂ * (g * z) = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul]
    calc zᴴ * gᴴ * Sfm ℂ * (g * z) = zᴴ * (gᴴ * Sfm ℂ * g) * z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hg]
  unfold majorantMatrix₂
  rw [e, Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  rw [conjTranspose_mul]
  calc gᴴ * (Sfm ℂ * (g * z) * (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * gᴴ) * Sfm ℂ) * g
      = (gᴴ * Sfm ℂ * g) * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * (gᴴ * Sfm ℂ * g) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg]

theorem realQuadraticForm_mulVec (M : Matrix RankFourIndex RankFourIndex ℂ) (g : Matrix RankFourIndex RankFourIndex ℂ) (x : RankFourIndex → ℂ) :
    realQuadraticForm M (g *ᵥ x) = realQuadraticForm (gᴴ * M * g) x := by
  unfold realQuadraticForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) gᴴ, star_mulVec]

theorem realQuadraticForm_parallelogram (M : Matrix RankFourIndex RankFourIndex ℂ) (a b : RankFourIndex → ℂ) :
    realQuadraticForm M (a + b) + realQuadraticForm M (a - b) = 2 * realQuadraticForm M a + 2 * realQuadraticForm M b := by
  unfold realQuadraticForm
  simp only [star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Complex.add_re, Complex.sub_re]
  ring

theorem realQuadraticForm_smul (M : Matrix RankFourIndex RankFourIndex ℂ) (t : ℝ) (x : RankFourIndex → ℂ) :
    realQuadraticForm M ((t : ℂ) • x) = t ^ 2 * realQuadraticForm M x := by
  unfold realQuadraticForm
  simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

theorem majorant_standardFrame_expand (ζ : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(ζ + ζᴴ)).PosDef) (b u : Fin 2 → ℂ) :
    majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Sum.elim ((-(ζ + ζᴴ)) *ᵥ u - ζᴴ *ᵥ b) b) =
      quadFormTwo (-(ζ + ζᴴ)) (b + u) + quadFormTwo (-(ζ + ζᴴ)) u := by
  rw [majorantNormSq_fromRows_eq_re_add ζ hQ]
  set Y := -(ζ + ζᴴ) with hY
  have hh : Yᴴ = Y := hQ.isHermitian
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have e1 : Y *ᵥ u - ζᴴ *ᵥ b + ζᴴ *ᵥ b = Y *ᵥ u := by abel
  have e2 : quadFormTwo Y⁻¹ (Y *ᵥ u) = quadFormTwo Y u := by
    unfold quadFormTwo
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec, star_mulVec, hh, ← dotProduct_mulVec]
  have e3 : star b ⬝ᵥ (ζᴴ *ᵥ b) + star (ζᴴ *ᵥ b) ⬝ᵥ b = -(star b ⬝ᵥ (Y *ᵥ b)) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hY, neg_mulVec, dotProduct_neg,
      neg_neg, add_mulVec, dotProduct_add, add_comm]
  have e4 : star (Y *ᵥ u) ⬝ᵥ b = star u ⬝ᵥ (Y *ᵥ b) := by
    rw [star_mulVec, hh, ← dotProduct_mulVec]
  rw [e1, e2]
  unfold quadFormTwo
  simp only [star_sub, sub_dotProduct, dotProduct_sub, star_add, add_dotProduct, dotProduct_add,
    mulVec_add, e4, Complex.add_re, Complex.sub_re]
  have e5 := congrArg Complex.re e3
  simp only [Complex.add_re, Complex.neg_re] at e5
  linarith

theorem quadraticForm_nonneg_of_posDef {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosDef) (x : Fin 2 → ℂ) : 0 ≤ quadFormTwo Y x := by
  by_cases hx : x = 0
  · simp [hx, quadFormTwo]
  · exact (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1.le

theorem quadraticForm_pos_of_posDef {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.PosDef) {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < quadFormTwo Y x := (Complex.pos_iff.mp (hY.dotProduct_mulVec_pos hx)).1

theorem majorant_pos₃ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) {x : RankFourIndex → ℂ} (hx : x ≠ 0) :
    0 < majorantNormSq₂ z x := by
  obtain ⟨e1, hY⟩ := frame_split z hz
  have hd := neg_low_det z hz
  set ζ := z.toRows₁ * z.toRows₂⁻¹ with hζ
  have hm : majorantNormSq₂ z x = majorantNormSq₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) x := by
    unfold majorantNormSq₂
    rw [show majorantMatrix₂ z = majorantMatrix₂ (fromRows ζ (1 : Matrix (Fin 2) (Fin 2) ℂ)) by
      conv_lhs => rw [e1]
      exact majorantMatrix_mul_right₃ _ _ hd]
  set Y := -(ζ + ζᴴ) with hYd
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  set a : Fin 2 → ℂ := fun i => x (Sum.inl i) with ha
  set b : Fin 2 → ℂ := fun i => x (Sum.inr i) with hb
  have hxe : x = Sum.elim a b := by
    funext i; cases i <;> rfl
  set u := Y⁻¹ *ᵥ (a + ζᴴ *ᵥ b) with hu'
  have hau : a = Y *ᵥ u - ζᴴ *ᵥ b := by
    rw [hu', mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]; abel
  rw [hm, hxe, hau, hYd, majorant_standardFrame_expand ζ hY b u, ← hYd]
  by_cases h0 : u = 0
  · have hb0 : b ≠ 0 := by
      intro hb0
      apply hx
      have : a = 0 := by rw [hau, h0, hb0]; simp
      rw [hxe, this, hb0]
      funext i; cases i <;> rfl
    have := quadraticForm_pos_of_posDef hY (x := b + u) (by simpa [h0] using hb0)
    have := quadraticForm_nonneg_of_posDef hY u
    linarith
  · have := quadraticForm_pos_of_posDef hY h0
    have := quadraticForm_nonneg_of_posDef hY (b + u)
    linarith

theorem majorant_nonneg₄ (z : Matrix RankFourIndex (Fin 2) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (x : RankFourIndex → ℂ) :
    0 ≤ majorantNormSq₂ z x := by
  by_cases hx : x = 0
  · simp [hx, majorantNormSq₂]
  · exact (majorant_pos₃ z hz hx).le


end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS)
open _root_.UnitaryShimuraModels.AbS
noncomputable section
namespace MiddleDegreeVanishing
structure UnitarySimilitudeSetting (F : Type) [Field F] [NumberField F] [IsCMField F] : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : MiddleDegreeVanishing.SG.Dat k
  eO : D.O ≃+* 𝓞 F
  orderEquiv_star : ∀ b, ((eO (star b) : 𝓞 F) : F) = star ((eO b : 𝓞 F) : F)
  eV : D.V ≃+ (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  eV_lin : ∀ (b : D.O) y, eV (b • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (eO b : F) • eV y
  eG : D.G ≃* GUa F
  groupEquiv_smul : ∀ (δ : D.G) y, eV (δ • y) = ((eG δ).1.val *ᵥ eV y)
  ξ : F
  ξ_star : star ξ = -ξ
  ξ_im : ∀ w : InfinitePlace F, 0 < (w.embedding ξ).im
  χ : AutomorphicRepresentationsGL.FiniteAdeles₄ F →+ UnitaryShimuraModels.RatModInt
  χ_rat : ∀ a : F, χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = ((Algebra.trace ℚ F a : ℚ) : UnitaryShimuraModels.RatModInt)
  χ_int : ∀ z : AutomorphicRepresentationsGL.FiniteAdeles₄ F, (∀ v, Valued.v (z v) ≤ 1) → χ z = 0
  ψ_eq : ∀ y y', D.ψ y y' = χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ξ * (star (eV y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ eV y')))
  Λ_open : IsOpen (eV '' (D.Λ : Set D.V))
  Λ_cpt : IsCompact (eV '' (D.Λ : Set D.V))
  sC : 𝓞 k →+* ℂ
  sC_inj : Function.Injective sC
  emb : D.I ≃ (F →+* ℂ)
  emb_eq : ∀ j (b : D.O), sC (D.τ j b) = emb j ((eO b : 𝓞 F) : F)
attribute [instance] UnitarySimilitudeSetting.fk UnitarySimilitudeSetting.nk
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def rationalToAdelicVector₂ (y : UnitaryLift.EvenUnitaryIndex 2 → F) : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F := fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (y i)
def archimedeanEmbeddingVector₂ (y : UnitaryLift.EvenUnitaryIndex 2 → F) : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ := fun w i => w.embedding (y i)
def FrameComplexStructure₄ (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
  I • ((2 : ℂ) • (Z w * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) - 1)
def IsUniformisedBy₄ (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) : Prop :=
  ∃ (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : _) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)),
    UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v)) ∧
    (∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y) ∈ c.D.Λ) ∧ (∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector₂ y) = z) ∧
    ∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))).1 = (e.symm (jR (archimedeanEmbeddingVector₂ y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1
abbrev rationalToAdelicGL₆ (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ
def PtOf (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (S : MiddleDegreeVanishing.SG.Sh i c.sC) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F)
    (y : Sp ℂ ⟶ S.X) : Prop := y ≫ S.f = 𝟙 _ ∧
  ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ), MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o ∧ IsUniformisedBy₄ c p Z x ∧ y ≫ S.c = S.pt (RingHom.id ℂ) o
def UnitarySettingExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], UnitaryLift.Unr F →
  (∃ a : 𝓞 F, (a : F) + star (a : F) = 1 ∧ ∃ m : ℤ, (a : F) * star (a : F) = m) → Nonempty (UnitarySimilitudeSetting F)
def UniformisationExists₃ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC),
  UnitaryLift.Unr F → ∃ Z x, UniformisedCompactification.IsNeg Z ∧ IsUniformisedBy₄ c p Z x
def UniformisationSurjective₄ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F),
  UniformisedCompactification.IsNeg Z → ∃ p, IsUniformisedBy₄ c p Z x
def UnIff : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (Z Z' : UniformisedCompactification.Frame₃ F) (x x' : GUa F) (δ : c.D.G), UniformisedCompactification.IsNeg Z → UniformisedCompactification.IsNeg Z' → IsUniformisedBy₄ c p Z x → IsUniformisedBy₄ c p' Z' x' →
  (MiddleDegreeVanishing.SG.Rel δ p p' ↔ ∃ γ ∈ GUq F, (∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) ∧
    x'.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1)
def UniformisationHolomorphicLifts : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ S.X) (σ₀ : T →ₐ[ℂ] ℂ),
  y ≫ S.f = specMapOfRingHom₂ (algebraMap ℂ T) → UnitaryLift.Unr F → ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (x : GUa F) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F),
    DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (v z) ∧ PtOf c i S (v z) x (specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y)
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MatrixMoebiusCocycle
def complexMoebiusMap (G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (G.toBlocks₁₁ * z + G.toBlocks₁₂) * (G.toBlocks₂₁ * z + G.toBlocks₂₂)⁻¹
def automorphyFactor (G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  G.toBlocks₂₁ * z + G.toBlocks₂₂
abbrev stackedBlocks (N M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ := fromRows N M
theorem mul_rows (G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) :
    G * stackedBlocks z 1 = stackedBlocks (G.toBlocks₁₁ * z + G.toBlocks₁₂) (automorphyFactor G z) := by
  conv_lhs => rw [← fromBlocks_toBlocks G]
  rw [fromBlocks_mul_fromRows]; simp [automorphyFactor]
theorem form_rows (N M : Matrix (Fin 2) (Fin 2) ℂ) :
    (stackedBlocks N M)ᴴ * UniformisedCompactification.Sfm ℂ * stackedBlocks N M = Nᴴ * M + Mᴴ * N := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, UniformisedCompactification.Sfm, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [add_comm]
theorem form_std (z : Matrix (Fin 2) (Fin 2) ℂ) : (stackedBlocks z 1)ᴴ * UniformisedCompactification.Sfm ℂ * stackedBlocks z 1 = zᴴ + z := by
  rw [form_rows]; simp
theorem rows_mul (N M h : Matrix (Fin 2) (Fin 2) ℂ) : stackedBlocks N M * h = stackedBlocks (N * h) (M * h) := by
  exact fromRows_mul N M h
open scoped ComplexOrder in
theorem neg_rows (N M : Matrix (Fin 2) (Fin 2) ℂ) (hQ : (-(Nᴴ * M + Mᴴ * N)).PosDef) :
    M.det ≠ 0 ∧ (-(N * M⁻¹ + (N * M⁻¹)ᴴ)).PosDef := by
  have hd : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := hQ.dotProduct_mulVec_pos hv
    rw [neg_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMv, mulVec_zero, zero_add, dotProduct_neg,
      dotProduct_mulVec, ← star_mulVec, hMv, star_zero, zero_dotProduct, neg_zero] at this
    exact lt_irrefl _ this
  refine ⟨hd, ?_⟩
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
  have hinj : Function.Injective (M⁻¹).mulVec := by
    intro a b hab
    have := congrArg (M.mulVec) hab
    simpa only [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] using this
  have h1 : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have e2 : (M⁻¹)ᴴ * (-(Nᴴ * M + Mᴴ * N)) * M⁻¹ =
      -((M⁻¹)ᴴ * Nᴴ * (M * M⁻¹) + ((M⁻¹)ᴴ * Mᴴ) * N * M⁻¹) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [h1, h2, Matrix.mul_one, Matrix.one_mul, ← conjTranspose_mul, add_comm ((N * M⁻¹)ᴴ) (N * M⁻¹)] at e2
  rw [← e2]
  exact hQ.conjTranspose_mul_mul_same hinj
open scoped ComplexOrder in
theorem neg_step (G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (c : ℝ) (hc : 0 < c)
    (hG : Gᴴ * UniformisedCompactification.Sfm ℂ * G = (c : ℂ) • UniformisedCompactification.Sfm ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) (hz : (-(z + zᴴ)).PosDef) :
    (automorphyFactor G z).det ≠ 0 ∧ (-(complexMoebiusMap G z + (complexMoebiusMap G z)ᴴ)).PosDef := by
  have hW : (G.toBlocks₁₁ * z + G.toBlocks₁₂)ᴴ * automorphyFactor G z + (automorphyFactor G z)ᴴ * (G.toBlocks₁₁ * z + G.toBlocks₁₂) =
      (c : ℂ) • (zᴴ + z) := by
    rw [← form_rows, ← mul_rows, ← form_std, conjTranspose_mul]
    calc _ = (stackedBlocks z 1)ᴴ * (Gᴴ * UniformisedCompactification.Sfm ℂ * G) * stackedBlocks z 1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hG, Matrix.mul_smul, Matrix.smul_mul]
  refine neg_rows _ _ ?_
  rw [hW, ← smul_neg, add_comm]
  exact hz.smul (show (0 : ℂ) < (c : ℂ) by exact_mod_cast hc)
theorem rows_split (N M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det ≠ 0) : stackedBlocks N M = stackedBlocks (N * M⁻¹) 1 * M := by
  rw [rows_mul, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.mul_one, Matrix.one_mul]
theorem blocks_mul_complexMoebiusMap (G H : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) (hH : (automorphyFactor H z).det ≠ 0) :
    (G * H).toBlocks₁₁ * z + (G * H).toBlocks₁₂ = (G.toBlocks₁₁ * complexMoebiusMap H z + G.toBlocks₁₂) * automorphyFactor H z ∧
      automorphyFactor (G * H) z = automorphyFactor G (complexMoebiusMap H z) * automorphyFactor H z := by
  have e : (G * H) * stackedBlocks z 1 = G * (H * stackedBlocks z 1) := Matrix.mul_assoc _ _ _
  rw [mul_rows, mul_rows, rows_split _ _ hH, ← Matrix.mul_assoc, mul_rows, rows_mul] at e
  exact fromRows_inj e
theorem complexMoebiusMap_mul₂ (G H : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z : Matrix (Fin 2) (Fin 2) ℂ) (hH : (automorphyFactor H z).det ≠ 0) :
    complexMoebiusMap (G * H) z = complexMoebiusMap G (complexMoebiusMap H z) := by
  obtain ⟨e1, e2⟩ := blocks_mul_complexMoebiusMap G H z hH
  show _ * (automorphyFactor (G * H) z)⁻¹ = _
  rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (automorphyFactor H z),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hH), Matrix.one_mul]; rfl
theorem rows_iff (G : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (z z' h : Matrix (Fin 2) (Fin 2) ℂ) (hG : (automorphyFactor G z).det ≠ 0) :
    stackedBlocks z' 1 = G * stackedBlocks z 1 * h ↔ h = (automorphyFactor G z)⁻¹ ∧ z' = complexMoebiusMap G z := by
  rw [mul_rows, rows_mul]
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    have hh : h = (automorphyFactor G z)⁻¹ := (Matrix.inv_eq_right_inv e2.symm).symm
    exact ⟨hh, by rw [e1, hh]; rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG)]; rfl
end MatrixMoebiusCocycle
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem embStar (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
theorem mapConjTranspose (φ : F →+* ℂ) {m n : Type} (A : Matrix m n F) : (A.map φ)ᴴ = Aᴴ.map φ := by
  ext i j; simp [conjTranspose_apply, embStar]
theorem formMatrix_map (φ : F →+* ℂ) : (UniformisedCompactification.Sfm F).map φ = UniformisedCompactification.Sfm ℂ := by
  simp [UniformisedCompactification.Sfm, fromBlocks_map]
theorem formMap (φ : F →+* ℂ) {g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {c : ℚ} (hc : gᴴ * UnitaryLift.EvenFormMatrix 2 F * g = (c : F) • UnitaryLift.EvenFormMatrix 2 F) :
    (g.map φ)ᴴ * UniformisedCompactification.Sfm ℂ * g.map φ = (c : ℂ) • UniformisedCompactification.Sfm ℂ := by
  rw [mapConjTranspose, ← formMatrix_map φ, ← Matrix.map_mul, ← Matrix.map_mul]
  change (gᴴ * UnitaryLift.EvenFormMatrix 2 F * g).map φ = _
  rw [hc]; ext a b; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ratCast]; rfl
theorem frameComplexStructure_changeFrame₂ (Z : UniformisedCompactification.Frame₃ F) (h : UniformisedCompactification.PlacewiseMatrixTwo F) (w : InfinitePlace F) (hh : IsUnit (h w).det) :
    FrameComplexStructure₄ (UniformisedCompactification.changeFrame₃ Z h) w = FrameComplexStructure₄ Z w := by
  simp only [FrameComplexStructure₄, UniformisedCompactification.changeFrame₃]
  congr 3
  set A := Z w
  set H := h w
  have u1 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hh
  have u2 : (Hᴴ)⁻¹ * Hᴴ = 1 := Matrix.nonsing_inv_mul _ (by rw [det_conjTranspose]; exact hh.star)
  rw [conjTranspose_mul, show Hᴴ * Aᴴ * UniformisedCompactification.Sfm ℂ * (A * H) = Hᴴ * (Aᴴ * UniformisedCompactification.Sfm ℂ * A) * H by
    simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    show A * H * (H⁻¹ * ((Aᴴ * UniformisedCompactification.Sfm ℂ * A)⁻¹ * (Hᴴ)⁻¹)) * (Hᴴ * Aᴴ) * UniformisedCompactification.Sfm ℂ =
      A * (H * H⁻¹) * (Aᴴ * UniformisedCompactification.Sfm ℂ * A)⁻¹ * ((Hᴴ)⁻¹ * Hᴴ) * Aᴴ * UniformisedCompactification.Sfm ℂ by simp only [Matrix.mul_assoc],
    u1, u2, Matrix.mul_one, Matrix.mul_one]
theorem complexStructure_smul_eq_conj (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) {g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {c : ℚ} (hc0 : c ≠ 0)
    (hc : gᴴ * UnitaryLift.EvenFormMatrix 2 F * g = (c : F) • UnitaryLift.EvenFormMatrix 2 F) (hg : IsUnit (g.map w.embedding).det)
    (hM : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) :
    FrameComplexStructure₄ (UniformisedCompactification.actF g Z) w = g.map w.embedding * FrameComplexStructure₄ Z w * (g.map w.embedding)⁻¹ := by
  simp only [FrameComplexStructure₄, UniformisedCompactification.actF]
  set G := g.map w.embedding
  set A := Z w
  set S := UniformisedCompactification.Sfm ℂ
  set M := Aᴴ * S * A
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hg
  have e1 : (G * A)ᴴ * S * (G * A) = (c : ℂ) • M := by
    rw [conjTranspose_mul, show Aᴴ * Gᴴ * S * (G * A) = Aᴴ * (Gᴴ * S * G) * A by simp only [Matrix.mul_assoc],
      formMap _ hc, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Gᴴ * S = (c : ℂ) • (S * G⁻¹) := by
    calc Gᴴ * S = (Gᴴ * S * G) * G⁻¹ := by rw [Matrix.mul_assoc _ G, hGG, Matrix.mul_one]
      _ = _ := by rw [formMap _ hc, Matrix.smul_mul]
  have e3 : ((c : ℂ) • M)⁻¹ = (c : ℂ)⁻¹ • M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, Matrix.nonsing_inv_mul _ hM])
  have key : G * A * ((c : ℂ) • M)⁻¹ * (G * A)ᴴ * S = G * (A * M⁻¹ * Aᴴ * S) * G⁻¹ := by
    rw [e3, conjTranspose_mul]
    calc _ = (c : ℂ)⁻¹ • (G * A * M⁻¹ * Aᴴ * (Gᴴ * S)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul]; simp only [Matrix.mul_assoc]
  rw [e1, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hGG]
theorem isUnitForm {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) :
    IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det := by
  have := (hZ w).det_pos.ne'
  rw [det_neg, Fintype.card_fin] at this
  exact isUnit_iff_ne_zero.2 fun h => this (by rw [h, mul_zero])
theorem negAct {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ GUq F) {h : UniformisedCompactification.PlacewiseMatrixTwo F}
    (hh : ∀ w, IsUnit (h w).det) : UniformisedCompactification.IsNeg (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) h) := by
  obtain ⟨c, hc0, hc⟩ := hγ
  intro w
  simp only [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF]
  rw [conjTranspose_mul, conjTranspose_mul, show (h w)ᴴ * ((Z w)ᴴ * (γ.val.map w.embedding)ᴴ) * UniformisedCompactification.Sfm ℂ *
    (γ.val.map w.embedding * Z w * h w) = (h w)ᴴ * ((Z w)ᴴ * ((γ.val.map w.embedding)ᴴ * UniformisedCompactification.Sfm ℂ *
    γ.val.map w.embedding) * Z w) * h w by simp only [Matrix.mul_assoc], formMap _ hc, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, show -((h w)ᴴ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) * h w) =
    (h w)ᴴ * -((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) * h w by simp]
  exact ((hZ w).conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (hh w)))).smul
    (by rw [← Complex.ofReal_ratCast]; exact Complex.zero_lt_real.2 (by exact_mod_cast hc0))
end «un-hol»
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
open scoped Classical ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace «un-hol»
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ}
def ComplexificationAtPlace₂ (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    Fin g → ℂ :=
  jR (Pi.single w u) - I • jR (Pi.single w (I • u))
variable (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F)
theorem placeProjection_add₂ (u v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) : ComplexificationAtPlace₂ jR w (u + v) = ComplexificationAtPlace₂ jR w u + ComplexificationAtPlace₂ jR w v := by
  simp only [ComplexificationAtPlace₂, smul_add, Pi.single_add, map_add]; abel
theorem singleSmul (a : ℂ) (v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    jR (Pi.single w (a • v)) = (a.re : ℂ) • jR (Pi.single w v) + (a.im : ℂ) • jR (Pi.single w (I • v)) := by
  have e : a • v = a.re • v + a.im • (I • v) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im a]
    ring
  rw [e, Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul, Complex.coe_smul,
    Complex.coe_smul]
theorem placeProjection_smul₂ (a : ℂ) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) : ComplexificationAtPlace₂ jR w (a • u) = a • ComplexificationAtPlace₂ jR w u := by
  simp only [ComplexificationAtPlace₂]
  rw [smul_comm I a u, singleSmul jR w a u, singleSmul jR w a (I • u), smul_smul I I, I_mul_I, neg_one_smul,
    Pi.single_neg, map_neg]
  ext r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination (jR (Pi.single w u) r - I * jR (Pi.single w (I • u)) r) * Complex.re_add_im a +
    (↑a.im * jR (Pi.single w (I • u)) r) * I_sq
theorem singleJ (Z : UniformisedCompactification.Frame₃ F) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    (fun w' => FrameComplexStructure₄ Z w' *ᵥ (Pi.single w u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) w') = Pi.single w (FrameComplexStructure₄ Z w *ᵥ u) := by
  ext w' k
  by_cases h : w' = w
  · subst h; simp
  · simp [h]
theorem frameComplexStructure_mul_frame (Z : UniformisedCompactification.Frame₃ F) (hM : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) : FrameComplexStructure₄ Z w * Z w = I • Z w := by
  simp only [FrameComplexStructure₄]
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    show Z w * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w =
      Z w * (((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hM, Matrix.mul_one, two_smul, add_sub_cancel_right]
theorem frameComplexStructure_mul_self (Z : UniformisedCompactification.Frame₃ F) (hM : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) : FrameComplexStructure₄ Z w * FrameComplexStructure₄ Z w = -1 := by
  set Pj := Z w * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ
  have hP : Pj * Pj = Pj := by
    rw [show Pj * Pj = Z w * (((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)) *
      ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ by simp only [Pj, Matrix.mul_assoc],
      Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  show I • ((2 : ℂ) • Pj - 1) * (I • ((2 : ℂ) • Pj - 1)) = -1
  rw [smul_mul_smul_comm, I_mul_I]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP, Matrix.one_mul,
    Matrix.mul_one]
  module
variable {jR w}
theorem kerFwd {Z : UniformisedCompactification.Frame₃ F} (cx : ∀ u, jR (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • jR u)) {u : UnitaryLift.EvenUnitaryIndex 2 → ℂ}
    (h : FrameComplexStructure₄ Z w *ᵥ u = I • u) : ComplexificationAtPlace₂ jR w u = 0 := by
  have e := cx (Pi.single w u)
  rw [singleJ, h] at e
  simp only [ComplexificationAtPlace₂]
  rw [e, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, sub_self]
theorem frameComplexStructure_mulVec_of_ker {Z : UniformisedCompactification.Frame₃ F} (cx : ∀ u, jR (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • jR u)) (inj : Function.Injective jR)
    (hM : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) {u : UnitaryLift.EvenUnitaryIndex 2 → ℂ} (h : ComplexificationAtPlace₂ jR w u = 0) : FrameComplexStructure₄ Z w *ᵥ u = I • u := by
  set J := FrameComplexStructure₄ Z w
  have hJ2 : ∀ v, J *ᵥ (J *ᵥ v) = -v := fun v => by rw [mulVec_mulVec, frameComplexStructure_mul_self w Z hM, neg_mulVec, one_mulVec]
  have cxs : ∀ v, jR (Pi.single w (J *ᵥ v)) = -(I • jR (Pi.single w v)) := fun v => by rw [← singleJ]; exact cx _
  have hPJ : ComplexificationAtPlace₂ jR w (J *ᵥ u) = -(I • ComplexificationAtPlace₂ jR w u) := by
    simp only [ComplexificationAtPlace₂]
    rw [cxs, ← Matrix.mulVec_smul, cxs]
    simp only [smul_sub, smul_neg, smul_smul, I_mul_I, neg_one_smul]; abel
  set um := u + I • (J *ᵥ u)
  have hPm : ComplexificationAtPlace₂ jR w um = 0 := by rw [placeProjection_add₂, placeProjection_smul₂, hPJ, h]; simp
  have hJm : J *ᵥ um = -(I • um) := by
    rw [mulVec_add, mulVec_smul, hJ2]
    simp only [um, smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_add, neg_neg]; abel
  have e : I • um = -(J *ᵥ um) := by rw [hJm, neg_neg]
  simp only [ComplexificationAtPlace₂] at hPm
  rw [e, Pi.single_neg, map_neg, cxs, neg_neg, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_eq_zero] at hPm
  have h1 := hPm.resolve_left two_ne_zero
  rw [← map_zero jR] at h1
  have h0 : um = 0 := by simpa using congrFun (inj h1) w
  have hu : u = -(I • (J *ᵥ u)) := by rw [← add_eq_zero_iff_eq_neg]; exact h0
  conv_lhs => rw [hu]
  rw [mulVec_neg, mulVec_smul, hJ2, smul_neg, neg_neg]
theorem exists_mulVec_of_eigenvector {Z : UniformisedCompactification.Frame₃ F} {u : UnitaryLift.EvenUnitaryIndex 2 → ℂ}
    (h : FrameComplexStructure₄ Z w *ᵥ u = I • u) : ∃ a, u = Z w *ᵥ a := by
  refine ⟨(((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u, ?_⟩
  simp only [FrameComplexStructure₄, smul_mulVec, sub_mulVec, one_mulVec] at h
  have h2 := smul_right_injective _ I_ne_zero h
  have h3 : (2 : ℂ) • ((Z w * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ) *ᵥ u) = (2 : ℂ) • u := by
    rw [two_smul (R := ℂ) u]; exact sub_eq_iff_eq_add.1 h2
  refine (smul_right_injective _ two_ne_zero h3).symm.trans ?_
  rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
end
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ}
def frameTopBlock₂ (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => Z w (Sum.inl a) b
def frameBottomBlock₂ (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => Z w (Sum.inr a) b
theorem formZero (v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) (hv : ∀ a, v (Sum.inr a) = 0) : star v ⬝ᵥ (UniformisedCompactification.Sfm ℂ *ᵥ v) = 0 := by
  simp [dotProduct, mulVec, UniformisedCompactification.Sfm, Fintype.sum_sum_type, hv]
theorem isoZero {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) {b : Fin 2 → ℂ}
    (hb : ∀ a, (Z w *ᵥ b) (Sum.inr a) = 0) : b = 0 := by
  by_contra hb0
  have h1 := (hZ w).dotProduct_mulVec_pos hb0
  rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    formZero _ hb, neg_zero] at h1
  exact lt_irrefl _ h1
theorem botUnit {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) : IsUnit (frameBottomBlock₂ Z w).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (frameBottomBlock₂ Z w).mulVecLin
  refine (injective_iff_map_eq_zero _).2 fun b hb => isoZero hZ w fun a => ?_
  have := congrFun hb a
  simpa [frameBottomBlock₂, mulVec, dotProduct] using this
theorem chgBot {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) :
    UniformisedCompactification.changeFrame₃ Z (fun w => (frameBottomBlock₂ Z w)⁻¹) w = fromRows (frameTopBlock₂ Z w * (frameBottomBlock₂ Z w)⁻¹) 1 := by
  have e : Z w = fromRows (frameTopBlock₂ Z w) (frameBottomBlock₂ Z w) := by ext (a | a) b <;> rfl
  simp only [UniformisedCompactification.changeFrame₃]
  rw [e, fromRows_mul, Matrix.mul_nonsing_inv _ (botUnit hZ w)]
def PwM (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F) : Matrix (Fin g) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
  Matrix.of fun r k => ComplexificationAtPlace₂ jR w (Pi.single k 1) r
variable (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (w : InfinitePlace F)
theorem pwM (v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) : ComplexificationAtPlace₂ jR w v = PwM jR w *ᵥ v := by
  let L : (UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℂ] (Fin g → ℂ) := ⟨⟨ComplexificationAtPlace₂ jR w, placeProjection_add₂ jR w⟩, placeProjection_smul₂ jR w⟩
  have hs : ∀ k, L (Pi.single k (v k)) = v k • ComplexificationAtPlace₂ jR w (Pi.single k 1) := fun k => by
    show ComplexificationAtPlace₂ jR w _ = _
    rw [← placeProjection_smul₂]; congr 1; ext j; by_cases hj : j = k <;> simp [hj]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [show ComplexificationAtPlace₂ jR w (∑ k, Pi.single k (v k)) = L (∑ k, Pi.single k (v k)) from rfl, map_sum]
  ext r
  simp only [Finset.sum_apply, hs, mulVec, dotProduct, PwM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
def LeftColumnBlock₂ : Matrix (Fin g) (Fin 2) ℂ := Matrix.of fun r j => PwM jR w r (Sum.inl j)
def RightColumnBlock₂ : Matrix (Fin g) (Fin 2) ℂ := Matrix.of fun r j => PwM jR w r (Sum.inr j)
variable {jR w}
theorem graphEq {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (cx : ∀ u, jR (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • jR u)) :
    LeftColumnBlock₂ jR w * (frameTopBlock₂ Z w * (frameBottomBlock₂ Z w)⁻¹) + RightColumnBlock₂ jR w = 0 := by
  have key : ∀ k, PwM jR w *ᵥ (fromRows (frameTopBlock₂ Z w * (frameBottomBlock₂ Z w)⁻¹) 1 *ᵥ Pi.single k 1) = 0 := fun k => by
    rw [← chgBot hZ w, ← pwM]
    apply kerFwd cx
    simp only [UniformisedCompactification.changeFrame₃]
    rw [← mulVec_mulVec, mulVec_mulVec _ (FrameComplexStructure₄ Z w), frameComplexStructure_mul_frame w Z (isUnitForm hZ w), smul_mulVec]
  have hM0 : PwM jR w * fromRows (frameTopBlock₂ Z w * (frameBottomBlock₂ Z w)⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext r k
    have := congrFun (key k) r
    rw [mulVec_mulVec, mulVec_single_one] at this
    exact this
  rwa [show PwM jR w = fromCols (LeftColumnBlock₂ jR w) (RightColumnBlock₂ jR w) by ext r (j | j) <;> rfl, fromCols_mul_fromRows,
    Matrix.mul_one] at hM0
theorem mulVec_injective_of_negative_frame {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (cx : ∀ u, jR (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • jR u))
    (inj : Function.Injective jR) : Function.Injective (LeftColumnBlock₂ jR w).mulVec := by
  change Function.Injective (LeftColumnBlock₂ jR w).mulVecLin
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  let v : UnitaryLift.EvenUnitaryIndex 2 → ℂ := Sum.elim a 0
  have e : PwM jR w *ᵥ v = LeftColumnBlock₂ jR w *ᵥ a := by
    ext r; simp [v, mulVec, dotProduct, Fintype.sum_sum_type, LeftColumnBlock₂]
  have h1 : ComplexificationAtPlace₂ jR w v = 0 := by rw [pwM, e]; exact ha
  obtain ⟨b, hb⟩ := exists_mulVec_of_eigenvector (frameComplexStructure_mulVec_of_ker cx inj (isUnitForm hZ w) h1)
  have hb0 : b = 0 := isoZero hZ w fun k => by rw [← hb]; rfl
  have hv : v = 0 := by rw [hb, hb0, mulVec_zero]
  ext j; simpa [v] using congrFun hv (Sum.inl j)
theorem graphSolve {Ml Mr : Matrix (Fin g) (Fin 2) ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ} (R : Matrix (Fin 2) (Fin g) ℂ)
    (h : Ml * A + Mr = 0) (hu : IsUnit (R * Ml).det) : A = -((R * Ml)⁻¹ * (R * Mr)) := by
  rw [show Mr = -(Ml * A) from (neg_eq_of_add_eq_zero_right h).symm, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc R Ml A, ← Matrix.mul_assoc (R * Ml)⁻¹ (R * Ml) A, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
theorem gramUnit {M : Matrix (Fin g) (Fin 2) ℂ} (h : Function.Injective M.mulVec) : IsUnit (Mᴴ * M).det :=
  isUnit_iff_ne_zero.2 (Matrix.PosDef.conjTranspose_mul_self M h).det_pos.ne'
end
section
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g n : ℕ}
theorem placeProjectionMatrix_differentiableOn {s : Set (Fin n → ℂ)} {jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => jR z u) s) (w : InfinitePlace F) (a : Fin g) (b : UnitaryLift.EvenUnitaryIndex 2) :
    DifferentiableOn ℂ (fun z => PwM (jR z) w a b) s := by
  simp only [PwM, Matrix.of_apply, ComplexificationAtPlace₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ((differentiableOn_pi.1 (hol _)) a).sub (((differentiableOn_pi.1 (hol _)) a).const_mul I)
theorem detHol {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) : DifferentiableOn ℂ (fun z => (M z).det) s := by
  simp only [Matrix.det_fin_two]
  exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
theorem invHol {s : Set (Fin n → ℂ)} {M : (Fin n → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun z => M z a b) s) (hu : ∀ z ∈ s, (M z).det ≠ 0) (a b : Fin 2) :
    DifferentiableOn ℂ (fun z => (M z)⁻¹ a b) s := by
  have hd := (detHol hM).inv hu
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b
  · exact hd.mul (hM 1 1)
  · exact hd.mul (hM 0 1).neg
  · exact hd.mul (hM 1 0).neg
  · exact hd.mul (hM 0 0)
theorem frameHol {r : ℝ} (hr : 0 < r) {jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin g → ℂ)}
    (hol : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 r))
    (inj : ∀ z ∈ Metric.ball 0 r, Function.Injective (jR z)) {Zf : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F}
    (neg : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (Zf z))
    (cx : ∀ z ∈ Metric.ball 0 r, ∀ u, jR z (fun w => FrameComplexStructure₄ (Zf z) w *ᵥ u w) = -(I • jR z u)) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧
      DifferentiableOn ℂ (fun z => UniformisedCompactification.changeFrame₃ (Zf z) fun w => (frameBottomBlock₂ (Zf z) w)⁻¹) (Metric.ball 0 r') := by
  have h0 : (0 : Fin n → ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  let R : InfinitePlace F → Matrix (Fin 2) (Fin g) ℂ := fun w => (LeftColumnBlock₂ (jR 0) w)ᴴ
  let Q : (Fin n → ℂ) → InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ := fun z w => R w * LeftColumnBlock₂ (jR z) w
  have hQ : ∀ w a b, DifferentiableOn ℂ (fun z => Q z w a b) (Metric.ball 0 r) := fun w a b => by
    simp only [Q, Matrix.mul_apply, LeftColumnBlock₂, Matrix.of_apply]
    exact DifferentiableOn.fun_sum fun k _ => (placeProjectionMatrix_differentiableOn hol w k _).const_mul _
  have hf : ContinuousOn (fun z => ∏ w, (Q z w).det) (Metric.ball 0 r) :=
    continuousOn_finsetProd _ fun w _ => (detHol (hQ w)).continuousOn
  have hf0 : ∏ w, (Q 0 w).det ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => (gramUnit (mulVec_injective_of_negative_frame (neg 0 h0) (cx 0 h0) (inj 0 h0))).ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hf.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton) 0 ⟨h0, hf0⟩
  refine ⟨min ε r, lt_min hε hr, min_le_right _ _, ?_⟩
  have hsub : Metric.ball (0 : Fin n → ℂ) (min ε r) ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_right _ _)
  have hu : ∀ z ∈ Metric.ball 0 (min ε r), ∀ w, (Q z w).det ≠ 0 := fun z hz w =>
    Finset.prod_ne_zero_iff.1 (hball (Metric.ball_subset_ball (min_le_left _ _) hz)).2 w (Finset.mem_univ _)
  let Af : (Fin n → ℂ) → InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ := fun z w => -((Q z w)⁻¹ * (R w * RightColumnBlock₂ (jR z) w))
  have hA : ∀ w a b, DifferentiableOn ℂ (fun z => Af z w a b) (Metric.ball 0 (min ε r)) := fun w a b => by
    simp only [Af, Matrix.neg_apply, Matrix.mul_apply]
    refine (DifferentiableOn.fun_sum fun k _ => ?_).neg
    refine (invHol (fun a b => (hQ w a b).mono hsub) (fun z hz => hu z hz w) a k).mul ?_
    exact (DifferentiableOn.fun_sum fun l _ => ((placeProjectionMatrix_differentiableOn hol w l _).const_mul _).mono hsub)
  have hB : DifferentiableOn ℂ (fun z => (fun w => fromRows (Af z w) (1 : Matrix (Fin 2) (Fin 2) ℂ) : UniformisedCompactification.Frame₃ F))
      (Metric.ball 0 (min ε r)) := by
    letI : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedAddCommGroup
    letI : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedSpace
    let L : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → Fin 2 → ℂ) →L[ℂ] UniformisedCompactification.Frame₃ F := LinearMap.toContinuousLinearMap
      (LinearMap.pi fun w => (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ LinearMap.proj w)
    let gf : (Fin n → ℂ) → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → Fin 2 → ℂ :=
      fun z w i j => fromRows (Af z w) (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    have hpi : DifferentiableOn ℂ gf (Metric.ball 0 (min ε r)) := by
      refine differentiableOn_pi.2 fun w => differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
      rcases i with a | a
      · exact hA w a j
      · exact differentiableOn_const _
    exact (L.differentiable.comp_differentiableOn hpi).congr fun z _ => rfl
  refine hB.congr fun z hz => ?_
  funext w
  rw [chgBot (neg z (hsub hz)) w, graphSolve (R w) (graphEq (neg z (hsub hz)) (cx z (hsub hz)))
    (isUnit_iff_ne_zero.2 (hu z hz w))]
end
end «un-hol»
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace RationalStabilizerTriviality
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem discriminant_ne_zero₆ {k : Type} [Field k] [NumberField k] (D : MiddleDegreeVanishing.SG.Dat k) : D.dis ≠ 0 := by
  unfold MiddleDegreeVanishing.SG.Dat.dis
  refine mul_ne_zero (by exact_mod_cast D.dZ_ne_zero) (Finset.prod_ne_zero_iff.2 fun j _ =>
    Finset.prod_ne_zero_iff.2 fun j' hj' => sub_ne_zero.2 fun h => ?_)
  exact (Finset.mem_erase.1 hj').1 (D.sep h).symm
theorem isUnit_discriminant₆ (c : UnitarySimilitudeSetting F) : IsUnit (c.sC c.D.dis) :=
  isUnit_iff_ne_zero.2 fun h => discriminant_ne_zero₆ c.D (c.sC_inj (h.trans (map_zero _).symm))
theorem over_one {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {s₀ : 𝓞 k →+* ℂ}
    (S : MiddleDegreeVanishing.SG.Sh i s₀) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S.X) (hy : y ≫ S.c = S.pt (RingHom.id ℂ) o) :
    y ≫ S.f = 𝟙 _ := by
  show y ≫ S.c ≫ S.π = _
  rw [← Category.assoc, hy, S.pt_over]
  simp
theorem pt_ex (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
    (S : MiddleDegreeVanishing.SG.Sh i c.sC) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) (hZ : UniformisedCompactification.IsNeg Z) : ∃ y, PtOf c i S Z x y := by
  obtain ⟨p, hp⟩ := us F c Z x hZ
  obtain ⟨o, ho⟩ := en _ c.D ℂ c.sC i p
  have hadm : o.Adm c.sC := ((lc _ c.D ℂ c.sC i (isUnit_discriminant₆ c)).1 o).2 ⟨p, ho⟩
  obtain ⟨y, hy⟩ := (S.adm (RingHom.id ℂ) o Function.injective_id).2 (by simpa using hadm)
  exact ⟨y, over_one S o y hy, p, o, ho, hp, hy⟩
theorem pt_eq_iff (ui : UnIff) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D) (S : MiddleDegreeVanishing.SG.Sh i c.sC)
    {Z Z' : UniformisedCompactification.Frame₃ F} {x x' : GUa F} {y y' : Sp ℂ ⟶ S.X} (hZ : UniformisedCompactification.IsNeg Z) (hZ' : UniformisedCompactification.IsNeg Z')
    (h : PtOf c i S Z x y) (h' : PtOf c i S Z' x' y') : y = y' ↔ ∃ γ ∈ GUq F,
      (∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ Z' = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) hh) ∧
      ∃ k ∈ (i.K).map c.eG.toMonoidHom, x'.1 = rationalToAdelicGL₆ γ * x.1 * k.1 := by
  obtain ⟨_, p, o, ho, hp, hy⟩ := h
  obtain ⟨_, p', o', ho', hp', hy'⟩ := h'
  have := S.cl
  have e1 : y = y' ↔ o.Iso o' := by
    rw [← S.pt_iff (RingHom.id ℂ), ← hy, ← hy']
    exact (cancel_mono S.c).symm
  rw [e1, (lc _ c.D ℂ c.sC i (isUnit_discriminant₆ c)).2.2 p p' o o' ho ho']
  constructor
  · rintro ⟨a, ha, hr⟩
    obtain ⟨γ, hγ, hf, hx⟩ := (ui F c p p' Z Z' x x' a hZ hZ' hp hp').1 hr
    exact ⟨γ, hγ, hf, c.eG a, ⟨a, ha, rfl⟩, hx⟩
  · rintro ⟨γ, hγ, hf, k, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, (ui F c p p' Z Z' x x' a hZ hZ' hp hp').2 ⟨γ, hγ, hf, hx⟩⟩
instance nontrivialFiniteAdeles : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (AutomorphyLiftingStatement.Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (DefiniteUnitaryGroup.ev v).toRingHom.domain_nontrivial
theorem eq_one_of_rationalToAdelicGL_eq_one {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (h : rationalToAdelicGL₆ γ = 1) : γ = 1 := by
  ext a b
  have := congrArg (fun g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val a b) h
  simp only [rationalToAdelicGL₆, Matrix.GeneralLinearGroup.map_apply, Units.val_one] at this
  apply (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective
  rw [this]; simp [Matrix.one_apply]
theorem fix_one (ui : UnIff) (us : UniformisationSurjective₄) (rc : MiddleDegreeVanishing.SG.RelCalc) (c : UnitarySimilitudeSetting F) (i : MiddleDegreeVanishing.SG.Lev c.D)
    {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (x : GUa F) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ GUq F)
    (hf : ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z) hh) {k : GUa F}
    (hk : k ∈ (i.K).map c.eG.toMonoidHom) (hx : x.1 = rationalToAdelicGL₆ γ * x.1 * k.1) : γ = 1 := by
  obtain ⟨p, hp⟩ := us F c Z x hZ
  obtain ⟨a, ha, rfl⟩ := hk
  have hr := (ui F c p p Z Z x x a hZ hZ hp hp).2 ⟨γ, hγ, hf, hx⟩
  have e := (rc _ c.D ℂ c.sC).2.2.2.2.2 i a p ha hr
  subst e
  apply eq_one_of_rationalToAdelicGL_eq_one
  simpa using hx
end RationalStabilizerTriviality
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable (z : Matrix RankFourIndex (Fin 2) ℂ)
def planeOrthogonalProjection : Matrix RankFourIndex RankFourIndex ℂ := z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ
def planeComplexStructure : Matrix RankFourIndex RankFourIndex ℂ := I • ((2 : ℂ) • planeOrthogonalProjection z - 1)
theorem frameComplexStructure_eq_planeComplexStructure {F : Type} [Field F] [NumberField F] [IsCMField F] (Z : Frame₃ F) (w : InfinitePlace F) :
    FrameComplexStructure₄ Z w = planeComplexStructure (Z w) := rfl
theorem Sfm_herm : (Sfm ℂ)ᴴ = Sfm ℂ := by
  rw [Sfm, fromBlocks_conjTranspose]; simp
variable {z}
theorem planeOrthogonalProjection_mul_self (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : planeOrthogonalProjection z * planeOrthogonalProjection z = planeOrthogonalProjection z := by
  unfold planeOrthogonalProjection
  calc z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * (z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ)
      = z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hN, Matrix.mul_one]
theorem planeOrthogonalProjection_selfAdjoint : (planeOrthogonalProjection z)ᴴ * Sfm ℂ = Sfm ℂ * planeOrthogonalProjection z := by
  have hN : (zᴴ * Sfm ℂ * z)ᴴ = zᴴ * Sfm ℂ * z := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Sfm_herm, Matrix.mul_assoc]
  have hinv : ((zᴴ * Sfm ℂ * z)⁻¹)ᴴ = (zᴴ * Sfm ℂ * z)⁻¹ := by rw [conjTranspose_nonsing_inv, hN]
  unfold planeOrthogonalProjection
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Sfm_herm]
  rw [hinv]
  simp only [Matrix.mul_assoc]
theorem two_sub_sq (hN : IsUnit (zᴴ * Sfm ℂ * z).det) :
    ((2 : ℂ) • planeOrthogonalProjection z - 1) * ((2 : ℂ) • planeOrthogonalProjection z - 1) = 1 := by
  have h := planeOrthogonalProjection_mul_self hN
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, h, Matrix.mul_one, Matrix.one_mul, mul_one]
  module
theorem planeComplexStructure_sq (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : planeComplexStructure z * planeComplexStructure z = -1 := by
  unfold planeComplexStructure
  rw [smul_mul_smul_comm, two_sub_sq hN, I_mul_I, neg_one_smul]
theorem planeComplexStructure_adj : (planeComplexStructure z)ᴴ * Sfm ℂ = I • majorantMatrix₂ z := by
  unfold planeComplexStructure majorantMatrix₂
  have e : Sfm ℂ * planeOrthogonalProjection z = Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ := by
    unfold planeOrthogonalProjection; simp only [Matrix.mul_assoc]
  have s1 : star I = -I := by simp
  have s2 : star (2 : ℂ) = 2 := by simp
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.smul_mul, planeOrthogonalProjection_selfAdjoint, Matrix.one_mul, e, s1, s2]
  module
theorem planeComplexStructure_isom (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : (planeComplexStructure z)ᴴ * Sfm ℂ * planeComplexStructure z = Sfm ℂ := by
  rw [planeComplexStructure_adj]
  unfold planeComplexStructure majorantMatrix₂
  have e : Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ = Sfm ℂ * planeOrthogonalProjection z := by
    unfold planeOrthogonalProjection; simp only [Matrix.mul_assoc]
  have hP := planeOrthogonalProjection_mul_self hN
  rw [e, smul_mul_smul_comm, I_mul_I, neg_one_smul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, hP]
  module
theorem det_unit (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : IsUnit (zᴴ * Sfm ℂ * z).det := by
  have := (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit
  rwa [det_neg, IsUnit.mul_iff, and_iff_right (by simp [isUnit_iff_ne_zero])] at this
theorem form_J (y y' : RankFourIndex → ℂ) : star (planeComplexStructure z *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ y') = I * (star y ⬝ᵥ (majorantMatrix₂ z *ᵥ y')) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, planeComplexStructure_adj, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem form_planeComplexStructure_invariant (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (y y' : RankFourIndex → ℂ) :
    star (planeComplexStructure z *ᵥ y) ⬝ᵥ (Sfm ℂ *ᵥ (planeComplexStructure z *ᵥ y')) = star y ⬝ᵥ (Sfm ℂ *ᵥ y') := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, planeComplexStructure_isom hN]
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {z : Matrix RankFourIndex (Fin 2) ℂ}
theorem trace_planeOrthogonalProjection (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : (planeOrthogonalProjection z).trace = 2 := by
  unfold planeOrthogonalProjection
  rw [show z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ = z * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, show (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * z =
    (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) by simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ hN,
    Matrix.trace_one]
  simp
theorem finrank_range_idem (f : Matrix RankFourIndex RankFourIndex ℂ) (hf : f * f = f) (ht : f.trace = 2) :
    finrank ℂ (LinearMap.range f.toLin') = 2 := by
  have hi : IsIdempotentElem f.toLin' := by
    change f.toLin' * f.toLin' = f.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hf]
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hi).trace
  rw [Matrix.trace_toLin'_eq, ht] at h
  exact_mod_cast h.symm
theorem J_mulVec (y : RankFourIndex → ℂ) : planeComplexStructure z *ᵥ y = I • ((2 : ℂ) • (planeOrthogonalProjection z *ᵥ y) - y) := by
  rw [planeComplexStructure, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
theorem char_iff (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (e l : ℂ) (y : RankFourIndex → ℂ) :
    e • y = l.re • y - l.im • (planeComplexStructure z *ᵥ y) ↔
      (e - conj l) • (planeOrthogonalProjection z *ᵥ y) = 0 ∧ (e - l) • (y - planeOrthogonalProjection z *ᵥ y) = 0 := by
  set p := planeOrthogonalProjection z *ᵥ y with hp
  have hpp : planeOrthogonalProjection z *ᵥ p = p := by rw [hp, mulVec_mulVec, planeOrthogonalProjection_mul_self hN]
  have hR : l.re • y - l.im • (planeComplexStructure z *ᵥ y) = l • y + (conj l - l) • p := by
    rw [J_mulVec]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;> simp <;> ring
  rw [hR]
  constructor
  · intro h
    have h2 := congrArg (planeOrthogonalProjection z *ᵥ ·) h
    simp only [mulVec_add, mulVec_smul, hpp] at h2
    rw [← hp] at h2
    constructor
    · linear_combination (norm := module) h2
    · linear_combination (norm := module) h - h2
  · rintro ⟨h1, h2⟩
    rw [sub_smul, sub_eq_zero] at h1
    rw [smul_sub, sub_smul, sub_smul, h1] at h2
    linear_combination (norm := module) h2
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
def HeckeUniformisationNegativeFrames : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (i i' : MiddleDegreeVanishing.SG.Lev c.D)
  (S : MiddleDegreeVanishing.SG.Sh i c.sC) (S' : MiddleDegreeVanishing.SG.Sh i' c.sC) (δ : c.D.G) (a : S'.X ⟶ S.X),
  (∀ (p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' ℂ) (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (y : Sp ℂ ⟶ S'.X), MiddleDegreeVanishing.SG.Rel δ p p' →
    MiddleDegreeVanishing.SG.IsImageAtLevel₃ i' p o → MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p' o' → y ≫ S'.c = S'.pt (RingHom.id ℂ) o → y ≫ a ≫ S.c = S.pt (RingHom.id ℂ) o') →
  ∀ Z (x : GUa F) y, UniformisedCompactification.IsNeg Z → PtOf c i' S' Z x y → PtOf c i S Z (x * c.eG δ) (y ≫ a)
namespace RelOfUniformization
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem rel_of_uniformised_translate (ui : UnIff) (c : UnitarySimilitudeSetting F) {p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (δ : c.D.G)
    (hZ : UniformisedCompactification.IsNeg Z) (h : IsUniformisedBy₄ c p Z x) (h' : IsUniformisedBy₄ c p' Z (x * c.eG δ)) : MiddleDegreeVanishing.SG.Rel δ p p' := by
  refine (ui F c p p' Z Z x (x * c.eG δ) δ hZ hZ h h').2 ⟨1, (GUq F).one_mem, ⟨fun _ => 1, ?_, ?_⟩, ?_⟩
  · simp [UniformisedCompactification.detProd]
  · funext w
    simp [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF]
  · simp [rationalToAdelicGL₆]
end RelOfUniformization
theorem hkU (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) : HeckeUniformisationNegativeFrames := by
  intro F _ _ _ c i i' S S' δ a ha Z x y hZ ⟨_, p, o, hl, hu, hy⟩
  obtain ⟨p', hu'⟩ := us F c Z (x * c.eG δ) hZ
  obtain ⟨o', hl'⟩ := en _ c.D ℂ c.sC i p'
  have e := ha p p' o o' y (RelOfUniformization.rel_of_uniformised_translate ui c δ hZ hu hu') hl hl' hy
  refine ⟨?_, p', o', hl', hu', by rw [Category.assoc]; exact e⟩
  show (y ≫ a) ≫ S.c ≫ S.π = _
  rw [show (y ≫ a) ≫ S.c ≫ S.π = (y ≫ a ≫ S.c) ≫ S.π by simp only [Category.assoc], e, S.pt_over]
  simp
end MiddleDegreeVanishing
end
end

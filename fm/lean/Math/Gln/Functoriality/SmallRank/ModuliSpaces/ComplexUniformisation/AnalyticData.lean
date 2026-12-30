import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.UniformizationData
section
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry
open scoped ComplexOrder
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem emb_star (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
def Eig {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (φ : F →+* ℂ) : Submodule ℂ (Fin g → ℂ) :=
  ⨅ a : F, LinearMap.ker (ρ a - φ a • (1 : Module.End ℂ (Fin g → ℂ)))
def trF (ξ : F) (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : ℚ :=
  Algebra.trace ℚ F (ξ * (star y ⬝ᵥ (β *ᵥ y')))
structure PointAnalyticData₂ (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) where
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  rf : UnitarySimilitudeShimura.RForm Γ E
  s : ℝ
  hs : s = 1 ∨ s = -1
  ζ : Multiplicative UnitaryShimuraModels.RatModInt →* ℂˣ
  hζ : Function.Injective ζ
  ρ : F →+* Module.End ℂ (Fin c.D.g → ℂ)
  kott : ∀ φ : F →+* ℂ, Module.finrank ℂ (Eig ρ φ) = 2
  j : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ)
  j_smul₂ : ∀ (a : F) y, j (a • y) = ρ a (j y)
  tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ
  surj : ∀ z ∈ Γ, ∃ y, j y = z
  W : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  eta : ∀ y, p.μ.η (c.eV.symm (W *ᵥ rationalToAdelicVector₂ y)) = UnitaryShimuraModels.Un.pt h (j y)
  weil : ∀ y y', (ζ (Multiplicative.ofAdd (c.D.ψ (c.eV.symm (W *ᵥ rationalToAdelicVector₂ y)) (c.eV.symm (W *ᵥ rationalToAdelicVector₂ y')))) : ℂ) =
    exp (2 * Real.pi * I * (s * E (j y) (j y') : ℝ))
def HermitianFrameComplexStructure (B : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (Z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
  I • ((2 : ℂ) • (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) - 1)
def PointAnalyticDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC),
  UnitaryLift.Unr F → Nonempty (PointAnalyticData₂ c p)
def RiemannFormIsTraceForm₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (u : PointAnalyticData₂ c p), ∃ β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F, βᴴ = β ∧ ∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)
def LevelStructureIsSimilitude : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (u : PointAnalyticData₂ c p) (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F), βᴴ = β → (∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)) →
  ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ, u.Wᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
def RealIsomorphismExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (u : PointAnalyticData₂ c p), ∃ jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ), ∀ y, jR (archimedeanEmbeddingVector₂ y) = u.j y
def KottwitzRiemannSignature : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
  (u : PointAnalyticData₂ c p) (β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)),
  βᴴ = β → (∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)) → (∀ y, jR (archimedeanEmbeddingVector₂ y) = u.j y) → β.det ≠ 0 ∧
  (∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex 2 → ℂ), Module.finrank ℂ P = 2 ∧ Module.finrank ℂ N = 2 ∧
    (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0)) ∧
  ∃ Z : InfinitePlace F → Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ, (∀ w, (-((Z w)ᴴ * β.map w.embedding * Z w)).PosDef) ∧
    ∀ v, jR (fun w => HermitianFrameComplexStructure (β.map w.embedding) (Z w) *ᵥ v w) = -(I • jR v)
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem hyperbolicForm_map_ringHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (UnitaryLift.EvenFormMatrix 2 A).map f = UnitaryLift.EvenFormMatrix 2 B := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
theorem conjTranspose_map_embedding (φ : F →+* ℂ) (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : (Mᴴ).map φ = (M.map φ)ᴴ :=
  conjTranspose_map (A := M) φ fun a => emb_star φ a
theorem conjTranspose_map_finiteAdeles (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) :
    (Mᴴ).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (M.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ :=
  conjTranspose_map (A := M) _ fun a => ArithmeticGroupCohomology.alg_star F a
def gR (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun v w := γ.val.map w.embedding *ᵥ v w
  invFun v w := (γ⁻¹).val.map w.embedding *ᵥ v w
  map_add' v v' := by funext w; simp [mulVec_add]
  map_smul' r v := by funext w; exact mulVec_smul _ r (v w)
  left_inv v := by funext w; simp [mulVec_mulVec, ← Matrix.map_mul]
  right_inv v := by funext w; simp [mulVec_mulVec, ← Matrix.map_mul]
theorem realAction_archimedeanEmbeddingVector (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : gR γ (archimedeanEmbeddingVector₂ y) = archimedeanEmbeddingVector₂ (γ.val *ᵥ y) := by
  funext w i; simp [gR, archimedeanEmbeddingVector₂, RingHom.map_mulVec]; rfl
theorem rat_mulVec (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : (rationalToAdelicGL₆ γ).val *ᵥ rationalToAdelicVector₂ y = rationalToAdelicVector₂ (γ.val *ᵥ y) := by
  funext i; simp [rationalToAdelicVector₂, RingHom.map_mulVec]; rfl
theorem J_conj {B S G D : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (Z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (hGD : G * D = 1)
    (h1 : Dᴴ * S * D = B) (h2 : Dᴴ * S = B * G) : G * HermitianFrameComplexStructure S (D * Z) = HermitianFrameComplexStructure B Z * G := by
  have e1 : (D * Z)ᴴ * S * (D * Z) = Zᴴ * B * Z := by rw [conjTranspose_mul, ← h1]; simp only [Matrix.mul_assoc]
  have e2 : (D * Z)ᴴ * S = Zᴴ * B * G := by rw [conjTranspose_mul, Matrix.mul_assoc, h2, Matrix.mul_assoc]
  unfold HermitianFrameComplexStructure
  rw [e1, Matrix.mul_assoc (D * Z * _) _ S, e2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.mul_assoc, hGD]
theorem frame_neg {B S D : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ} (Z : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) (h1 : Dᴴ * S * D = B) :
    (D * Z)ᴴ * S * (D * Z) = Zᴴ * B * Z := by rw [conjTranspose_mul, ← h1]; simp only [Matrix.mul_assoc]
theorem uniformisationExists_of_steps (land : LandherrRankFour) (ex : PointAnalyticDataExists) (fo : RiemannFormIsTraceForm₂) (si : LevelStructureIsSimilitude) (re : RealIsomorphismExtension) (sg : KottwitzRiemannSignature) : MiddleDegreeVanishing.UniformisationExists₃ := by
  intro F _ _ _ c p hF
  obtain ⟨u⟩ := ex F c p hF
  obtain ⟨β, hβ, hf⟩ := fo F c p u
  obtain ⟨ν, hν⟩ := si F c p u β hβ hf
  obtain ⟨jR, hjR⟩ := re F c p u
  obtain ⟨d0, sgn, Z, hZ, hJ⟩ := sg F c p u β jR hβ hf hjR
  have hW : IsUnit u.W.det := by
    have : IsUnit (u.Wᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W).det := by
      rw [hν, det_smul, show (β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det = algebraMap F _ β.det from (RingHom.map_det _ β).symm]
      exact ((ν.isUnit.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype).pow _).mul ((isUnit_iff_ne_zero.2 d0).map _)
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  let Wg : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.nonsingInvUnit u.W hW
  have hWW : u.W * (Wg⁻¹).val = 1 := Units.mul_inv Wg
  have hb : β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
      (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (u.Wᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W) := by
    rw [hν, smul_smul, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
  obtain ⟨γ, hγ⟩ := land F β hF hβ sgn ⟨Wg⁻¹, ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F), by
    rw [hb, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = (u.W * (Wg⁻¹).val)ᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (u.W * (Wg⁻¹).val) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
  set δ := (γ⁻¹ : GL (UnitaryLift.EvenUnitaryIndex 2) F).val with hδ
  have hγδ : γ.val * δ = 1 := Units.mul_inv γ
  have k1 : δᴴ * UnitaryLift.EvenFormMatrix 2 F * δ = β := by
    rw [← hγ]
    calc δᴴ * (γ.valᴴ * β * γ.val) * δ = (γ.val * δ)ᴴ * β * (γ.val * δ) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = β := by rw [hγδ, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have k2 : δᴴ * UnitaryLift.EvenFormMatrix 2 F = β * γ.val := by
    rw [← hγ]
    calc δᴴ * (γ.valᴴ * β * γ.val) = (γ.val * δ)ᴴ * β * γ.val := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = β * γ.val := by rw [hγδ, conjTranspose_one, Matrix.one_mul]
  have m1 : ∀ φ : F →+* ℂ, (δ.map φ)ᴴ * UnitaryLift.EvenFormMatrix 2 ℂ * δ.map φ = β.map φ := fun φ => by
    rw [← conjTranspose_map_embedding, ← hyperbolicForm_map_ringHom φ, ← Matrix.map_mul, ← Matrix.map_mul, k1]
  have m2 : ∀ φ : F →+* ℂ, (δ.map φ)ᴴ * UnitaryLift.EvenFormMatrix 2 ℂ = β.map φ * γ.val.map φ := fun φ => by
    rw [← conjTranspose_map_embedding, ← hyperbolicForm_map_ringHom φ, ← Matrix.map_mul, ← Matrix.map_mul, k2]
  have m3 : ∀ φ : F →+* ℂ, γ.val.map φ * δ.map φ = 1 := fun φ => by
    rw [← Matrix.map_mul, hγδ, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have memx : Wg * rationalToAdelicGL₆ γ ∈ GUa F := ⟨ν, by
    show (u.W * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ * _ * (u.W * γ.val.map _) = _
    rw [conjTranspose_mul, ← conjTranspose_map_finiteAdeles]
    calc _ = (γ.valᴴ).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (u.Wᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W) *
          γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hν, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hγ, hyperbolicForm_map_ringHom]⟩
  refine ⟨fun w => δ.map w.embedding * Z w, (⟨_, memx⟩ : GUa F)⁻¹, fun w => ?_, u.Γ, u.e, (gR γ).trans jR, u.h,
    fun v => ?_, fun y => ?_, fun z hz => ?_, fun y => ?_⟩
  · have := frame_neg (S := UniformisedCompactification.Sfm ℂ) (Z w) (m1 w.embedding)
    show (-((δ.map w.embedding * Z w)ᴴ * UniformisedCompactification.Sfm ℂ * (δ.map w.embedding * Z w))).PosDef
    rw [this]; exact hZ w
  · have e : gR γ (fun w => FrameComplexStructure₄ (fun w => δ.map w.embedding * Z w) w *ᵥ v w) =
        fun w => HermitianFrameComplexStructure (β.map w.embedding) (Z w) *ᵥ (gR γ v w) := funext fun w => by
      show γ.val.map w.embedding *ᵥ (HermitianFrameComplexStructure (UnitaryLift.EvenFormMatrix 2 ℂ) (δ.map w.embedding * Z w) *ᵥ v w) =
        HermitianFrameComplexStructure _ (Z w) *ᵥ (γ.val.map w.embedding *ᵥ v w)
      rw [mulVec_mulVec, mulVec_mulVec, J_conj (Z w) (m3 _) (m1 _) (m2 _)]
    rw [LinearEquiv.trans_apply, e, hJ]; rfl
  · rw [inv_inv, LinearEquiv.trans_apply, realAction_archimedeanEmbeddingVector, hjR]
    show _ ↔ c.eV.symm ((u.W * (rationalToAdelicGL₆ γ).val) *ᵥ rationalToAdelicVector₂ y) ∈ _
    rw [← mulVec_mulVec, rat_mulVec, ← p.μ.ker, u.eta, UnitaryShimuraModels.Un.pt_zero]
  · obtain ⟨y, rfl⟩ := u.surj z hz
    refine ⟨δ *ᵥ y, ?_⟩
    rw [LinearEquiv.trans_apply, realAction_archimedeanEmbeddingVector, hjR, mulVec_mulVec, hγδ, one_mulVec]
  · rw [inv_inv, LinearEquiv.trans_apply, realAction_archimedeanEmbeddingVector, hjR, ← UnitaryShimuraModels.Un.pt_val u.h, ← u.eta]
    show (p.μ.η (c.eV.symm ((u.W * (rationalToAdelicGL₆ γ).val) *ᵥ rationalToAdelicVector₂ y))).1 = _
    rw [← mulVec_mulVec, rat_mulVec]
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem int_mult (x : F) : ∃ (n : ℕ) (o : 𝓞 F), 0 < n ∧ n • x = (o : F) := by
  obtain ⟨y, hy, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  rcases Int.natAbs_eq y with e | e
  · refine ⟨y.natAbs, ⟨_, hi⟩, Int.natAbs_pos.2 hy, ?_⟩
    show _ = y • x
    rw [nsmul_eq_mul, zsmul_eq_mul]; congr 1; rw [← Int.cast_natCast, ← e]
  · refine ⟨y.natAbs, -⟨_, hi⟩, Int.natAbs_pos.2 hy, ?_⟩
    show _ = -(y • x)
    have : (y : F) = -(y.natAbs : F) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← e]
    rw [nsmul_eq_mul, zsmul_eq_mul, this, neg_mul, neg_neg]
section
variable {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ))
theorem rho_rat (q : ℚ) (z : Fin g → ℂ) : ρ (q : F) z = (q : ℂ) • z := by
  have hn : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q.den : F) * q = q.num := by
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun f => f z) (congrArg ρ e)
  simp only [map_mul, map_natCast, map_intCast, Module.End.mul_apply, Module.End.natCast_apply,
    Module.End.intCast_apply] at this
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ] at this
  rw [← inv_smul_smul₀ hn (ρ _ z), this, smul_smul, Rat.cast_def, div_eq_inv_mul]
theorem ex_j (Γ : Submodule ℤ (Fin g → ℂ)) (hΓ : UnitarySimilitudeShimura.IsLat Γ) (hρ : ∀ (o : 𝓞 F), ∀ z ∈ Γ, ρ (o : F) z ∈ Γ)
    (hg : g = 2 * Module.finrank ℚ F) : ∃ j : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin g → ℂ), (∀ (a : F) y, j (a • y) = ρ a (j y)) ∧
      (∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ) ∧ (∀ z ∈ Γ, ∃ y, j y = z) := by
  let _ : Module F (Fin g → ℂ) := Module.compHom _ ρ
  have sm : ∀ (a : F) z, a • z = ρ a z := fun _ _ => rfl
  have _ : IsScalarTower ℚ F (Fin g → ℂ) := ⟨fun q a z => by
    rw [sm, sm, Rat.smul_def, map_mul, Module.End.mul_apply, rho_rat, Rat.cast_smul_eq_qsmul]⟩
  obtain ⟨b₀, hb⟩ := hΓ
  set V := Submodule.span ℚ (Γ : Set (Fin g → ℂ)) with hV
  have torV : ∀ z ∈ V, ∃ n : ℕ, 0 < n ∧ n • z ∈ Γ := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn, hx⟩ := hx
      obtain ⟨m, hm, hy⟩ := hy
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
      exact Γ.add_mem (Γ.nsmul_mem hx _) (Γ.nsmul_mem hy _)
    | smul q x _ hx =>
      obtain ⟨n, hn, hx⟩ := hx
      refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
      have : (n * q.den) • (q • x) = q.num • (n • x) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        congr 1; push_cast; rw [mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]; ring
      rw [this]; exact Γ.smul_mem _ hx
  have pres : ∀ (a : F), ∀ z ∈ V, ρ a z ∈ V := fun a z hz => by
    obtain ⟨n, o, hn, ho⟩ := int_mult a
    have ea : a = (((n : ℚ)⁻¹ : ℚ) : F) * o := by
      rw [← ho, nsmul_eq_mul, ← mul_assoc]; push_cast
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]
    have ho' : ρ (o : F) z ∈ V := (Submodule.map_span_le ((ρ (o : F)).restrictScalars ℚ) _ V).2
      (fun m hm => Submodule.subset_span (hρ o m hm)) ⟨z, hz, rfl⟩
    rw [ea, map_mul, Module.End.mul_apply, rho_rat, Rat.cast_smul_eq_qsmul]
    exact V.smul_mem _ ho'
  let VF : Submodule F (Fin g → ℂ) := { V with smul_mem' := fun a z hz => pres a z hz }
  set W := Submodule.span F (Γ : Set (Fin g → ℂ))
  have WV : ∀ z ∈ W, z ∈ V := fun z hz => (Submodule.span_le (p := VF)).2 (fun x hx => Submodule.subset_span hx) hz
  have eqV : W.restrictScalars ℚ = V := le_antisymm (fun z hz => WV z hz) (Submodule.span_le_restrictScalars ℚ F _)
  have dV : Module.finrank ℚ V = 2 * g := by
    rw [hV, hb, Submodule.span_span_of_tower ℤ ℚ,
      finrank_span_eq_card (b₀.linearIndependent.restrict_scalars' ℚ), Fintype.card_fin]
  have dW : Module.finrank ℚ F * Module.finrank F W = 2 * g := by
    rw [Module.finrank_mul_finrank ℚ F W, ← dV, ← eqV]; rfl
  have pF : 0 < Module.finrank ℚ F := Module.finrank_pos
  have d4 : Module.finrank F W = Fintype.card (UnitaryLift.EvenUnitaryIndex 2) := by
    have : Module.finrank ℚ F * Module.finrank F W = Module.finrank ℚ F * 4 := by rw [dW, hg]; ring
    exact Nat.eq_of_mul_eq_mul_left pF this
  have _ : Module.Finite F W := Module.finite_of_finrank_pos (by rw [d4]; decide)
  let bI : Module.Basis (UnitaryLift.EvenUnitaryIndex 2) F W := (Module.finBasisOfFinrankEq F W d4).reindex (Fintype.equivFin (UnitaryLift.EvenUnitaryIndex 2)).symm
  refine ⟨W.subtype.toAddMonoidHom.comp bI.equivFun.symm.toLinearMap.toAddMonoidHom, fun a y => ?_,
    fun y => torV _ (WV _ (Subtype.property _)), fun z hz => ⟨bI.equivFun ⟨z, Submodule.subset_span hz⟩, by simp⟩⟩
  show ((bI.equivFun.symm (a • y) : W) : Fin g → ℂ) = ρ a ((bI.equivFun.symm y : W) : _)
  rw [map_smul]; rfl
end
theorem eig_eq {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (α₀ : 𝓞 F)
    (hα : ∀ b : 𝓞 F, ∃ (d : ℤ) (Q : Polynomial ℤ), d ≠ 0 ∧ d • b = Polynomial.aeval α₀ Q) (φ : F →+* ℂ) :
    Eig ρ φ = LinearMap.ker (ρ (α₀ : F) - φ α₀ • (1 : Module.End ℂ (Fin g → ℂ))) := by
  refine le_antisymm (iInf_le _ (α₀ : F)) fun z hz => ?_
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hz
  let S : Subring (𝓞 F) :=
    { carrier := {b | ρ (b : F) z = φ b • z}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [show ((a * b : 𝓞 F) : F) = a * b from rfl, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul, mul_comm]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [map_add, ha, hb, add_smul]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        simp [map_neg, ha, neg_smul] }
  have cancel : ∀ (d : ℂ) (u v : Fin g → ℂ), d ≠ 0 → d • u = d • v → u = v := fun d u v hd h =>
    smul_right_injective _ hd h
  have hS : ∀ b : 𝓞 F, ρ (b : F) z = φ b • z := fun b => by
    obtain ⟨d, Q, hd, e⟩ := hα b
    have adj : Algebra.adjoin ℤ {α₀} ≤ subalgebraOfSubring S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hz)
    have := adj (Polynomial.aeval_mem_adjoin_singleton ℤ (p := Q) α₀)
    rw [← e] at this
    change ρ ((d • b : 𝓞 F) : F) z = φ ((d • b : 𝓞 F) : F) • z at this
    refine cancel (d : ℂ) _ _ (Int.cast_ne_zero.2 hd) ?_
    simpa [zsmul_eq_mul, Module.End.mul_apply, mul_smul, Int.cast_smul_eq_zsmul] using this
  simp only [Eig, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero]
  intro a
  obtain ⟨n, o, hn, ho⟩ := int_mult a
  refine cancel (n : ℂ) _ _ (Nat.cast_ne_zero.2 hn.ne') ?_
  have := hS o
  rw [← ho] at this
  simpa [nsmul_eq_mul, Module.End.mul_apply, mul_smul, Nat.cast_smul_eq_nsmul] using this
theorem ex_rho {g : ℕ} {O : Type} [CommRing O] (eO : O ≃+* 𝓞 F) (T : O →+* Module.End ℂ (Fin g → ℂ)) :
    ∃ ρ : F →+* Module.End ℂ (Fin g → ℂ), ∀ o, ρ ((eO o : 𝓞 F) : F) = T o :=
  UnitaryShimuraModels.Un.UniformisationLinearAlgebra.ext_hom (e := (algebraMap (𝓞 F) F).comp eO.toRingHom)
    (RingOfIntegers.coe_injective.comp eO.injective) (fun x => by
      obtain ⟨n, o, hn, h⟩ := int_mult x
      exact ⟨n, eO.symm o, hn, by simp [h]⟩) T
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Multiplicative
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Lvc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC)
def etV : (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) →+ p.X.P ℂ := p.μ.η.comp c.eV.symm.toAddMonoidHom
theorem levelStructureMap_apply (y) : etV c p y = p.μ.η (c.eV.symm y) := rfl
theorem levelStructureMap_eq_zero_iff {y} : etV c p y = 0 ↔ y ∈ c.eV '' (c.D.Λ : Set c.D.V) := by
  rw [levelStructureMap_apply, p.μ.ker]
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx
theorem levelStructureMap_smul (o : c.D.O) (y) :
    etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.eO o : F) • y) = orderActionOnPoints p.i o (etV c p y) := by
  obtain ⟨x, rfl⟩ := c.eV.surjective y
  rw [← c.eV_lin, levelStructureMap_apply, levelStructureMap_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, p.μ.lin]
theorem ex_col (f : F →+ p.X.P ℂ) (tor : ∀ a, ∃ n : ℕ, 0 < n ∧ n • f a = 0)
    (lin : ∀ (o : c.D.O) (a : F), f ((c.eO o : F) * a) = orderActionOnPoints p.i o (f a)) :
    ∃ w : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ a, etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • w) = f a := by
  have sj : ∀ a, ∃ w, etV c p w = f a := fun a => by
    obtain ⟨n, hn, h⟩ := tor a
    obtain ⟨w, hw⟩ := p.μ.surj _ n hn h
    exact ⟨c.eV w, by rw [levelStructureMap_apply, AddEquiv.symm_apply_apply, hw]⟩
  choose s hs using sj
  obtain ⟨w, -, hw⟩ := UnitaryShimuraModels.Un.lim c.Λ_cpt (fun m => m • s (m : F)⁻¹) fun m n hm hn =>
    ⟨n • s ((m * n : ℕ) : F)⁻¹ - s (m : F)⁻¹, (levelStructureMap_eq_zero_iff c p).1 (by
      have : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [map_sub, map_nsmul, hs, hs, ← map_nsmul, Nat.cast_mul, mul_inv_rev, nsmul_eq_mul, mul_inv_cancel_left₀ this,
        sub_self]), by rw [smul_sub, mul_smul]; abel⟩
  refine ⟨w, fun a => ?_⟩
  obtain ⟨n, o, hn, ho⟩ := int_mult a
  obtain ⟨z, hz, e⟩ := hw n hn
  have hinv : ∀ v : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (n : F)⁻¹ • (n • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, one_smul]
  have e1 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (n : F)⁻¹ • w = s (n : F)⁻¹ + z := by rw [e, smul_add, hinv, hinv]
  have ea : a = ((c.eO (c.eO.symm o) : 𝓞 F) : F) * (n : F)⁻¹ := by
    rw [RingEquiv.apply_symm_apply, ← ho, nsmul_eq_mul, mul_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  rw [ea, map_mul, mul_smul, levelStructureMap_smul, e1, map_add, hs, (levelStructureMap_eq_zero_iff c p).2 hz, _root_.add_zero, ← lin]
variable {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
include h in
theorem exists_riemannForm₂ (un0 : DifferentialInducesHom) {s : ℝ} (hs : s = 1 ∨ s = -1) (un1 : UnitarySimilitudeShimura.WeilPairingFromForm s) (ent : MiddleDegreeVanishing.SG.Entry) :
    ∃ E, UnitarySimilitudeShimura.RForm Γ E ∧ UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E := by
  obtain ⟨E, h1, h2, -⟩ := un1 _ _ _ _ _ h p.L p.inv
  refine ⟨E, ⟨h1, fun z hz => ?_⟩, h2⟩
  obtain ⟨u, θ, iso, -, li, -⟩ := ent c.k c.D ℂ c.sC ⟨3, 4, 0, 1, Fin.elim0, le_rfl, le_rfl, one_pos, fun s => s.elim0⟩ p
  obtain ⟨Γ', e', h'⟩ := ex_unif u.X
  obtain ⟨E', -, h3, h4⟩ := un1 _ _ _ _ _ h' u.u.pol u.u.pol_isInvertible
  obtain ⟨T, hT⟩ := ex_ind h h' un0 θ
  have hi := invertible_pullback (Hom.m θ) u.u.pol_isInvertible
  have cl : SameCl p.X (tp (pb (Hom.m θ) u.u.pol) 1) (tp p.L 4) := by
    rw [sameCl_iff_mum_cl_eq (invertible_tensorPower hi 1) (invertible_tensorPower p.inv 4), cl_tensorPower hi, one_nsmul,
      cl_eq.2 ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 li)]
  have f := form_of_cl h hs p.inv hi h2 (pairing_pullback u.u.pol_isInvertible h3 hT) (by norm_num) one_pos cl (I • z) z
  have T0 : T z ≠ 0 := fun c0 => hz (UnitaryShimuraModels.Un.add_zero h.lat (LinearMap.ker T).subtype.toAddMonoidHom (fun y => by
    rw [← pt_zero h]
    have : Hom.app θ _ (pt h y.1) = Hom.app θ _ 0 := by rw [hT, y.2, map_zero, map_zero]
    exact Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val this))) ⟨z, c0⟩)
  have := (h4 u.u.pol_veryAmple).2 _ T0
  simp only [LinearMap.compl₁₂_apply, LinearMap.coe_restrictScalars, map_smul] at f
  push_cast at f
  linarith
theorem exists_weil_pairing_eq_exp_riemannForm {s : ℝ} {E} (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) : ∃ ζ : Multiplicative RatModInt →* ℂˣ,
    Function.Injective ζ ∧ ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (c.D.ψ (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)) := by
  obtain ⟨ζ, h1, h2⟩ := p.μ.weil
  refine ⟨ζ, h1, fun a a' z z' ha ha' n hn hz hz' => ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have k : ∀ z : Fin c.D.g → ℂ, (n : ℂ)⁻¹ • n • z = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have t : ∀ {z}, n • z ∈ Γ → n • pt h z = 0 := fun hz => by rw [← map_nsmul, pt_zero]; exact hz
  have w1 := pair_W h pe hn hz hz'
  rw [k, k] at w1
  have w2 : W p.X p.L n (p.μ.η a) (p.μ.η a') _ := h2 n a a' hn
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha).trans (t hz))
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha').trans (t hz'))
  rw [ha, ha'] at w2
  have := (W.existsUnique_weilPairing_value p.inv hn (t hz) (t hz')).unique w2 w1
  rw [one_mul] at this
  refine this.trans ?_
  congr 3
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField Matrix
open Complex Multiplicative
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem finrank_eigenspace_of_kottwitz₂ (c : UnitarySimilitudeSetting F) {g : ℕ} {d : Type} [AddCommGroup d] [Module ℂ d] [Module.Free ℂ d] [Module.Finite ℂ d]
    (Dv : c.D.O →+* Module.End ℂ d) (ℓ : d ≃ₗ[ℂ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hρ : ∀ o z, ρ ((c.eO o : 𝓞 F) : F) (ℓ z) = ℓ (Dv o z))
    (hr : ∀ j, Module.finrank ℂ (LinearMap.ker (Dv c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ d))) = 2)
    (φ : F →+* ℂ) : Module.finrank ℂ (Eig ρ φ) = 2 := by
  have hα : ∀ b : 𝓞 F, ∃ (n : ℤ) (Q : Polynomial ℤ), n ≠ 0 ∧ n • b = Polynomial.aeval (c.eO c.D.α) Q := fun b => by
    obtain ⟨Q, hQ⟩ := c.D.gen (c.eO.symm b)
    refine ⟨c.D.dZ, Q, c.D.dZ_ne_zero, ?_⟩
    have := congrArg c.eO hQ
    rw [map_zsmul, RingEquiv.apply_symm_apply] at this
    rw [this]
    exact (Polynomial.aeval_algHom_apply (c.eO : c.D.O →+* 𝓞 F).toIntAlgHom c.D.α Q).symm
  rw [eig_eq ρ _ hα φ, ← hr (c.emb.symm φ)]
  have e : c.sC (c.D.τ (c.emb.symm φ) c.D.α) = φ (c.eO c.D.α : F) := by rw [c.emb_eq, Equiv.apply_symm_apply]
  rw [e]
  have : LinearMap.ker (ρ (c.eO c.D.α : F) - φ (c.eO c.D.α : F) • (1 : Module.End ℂ (Fin g → ℂ))) =
      (LinearMap.ker (Dv c.D.α - φ (c.eO c.D.α : F) • (1 : Module.End ℂ d))).map ℓ.toLinearMap := by
    ext z
    obtain ⟨z, rfl⟩ := ℓ.surjective z
    rw [Submodule.mem_map_equiv]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
      LinearEquiv.symm_apply_apply, hρ, ← map_smul, ℓ.injective.eq_iff]
  rw [this, LinearEquiv.finrank_map_eq]
set_option maxHeartbeats 1000000 in
theorem pointAnalyticDataExists_of (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : MiddleDegreeVanishing.SG.Entry) : PointAnalyticDataExists := by
  intro F _ _ _ c p _
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨Γ, e, h⟩ := ex_unif p.X
  obtain ⟨d, Dv, hD, hr⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e h
  let T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ) := ℓ.conjRingEquiv.toRingHom.comp Dv
  have hT : ∀ o z, T o (ℓ z) = ℓ (Dv o z) := fun o z => by simp [T]
  have ind : ∀ o, Ind h h (T o) (End.h (p.i o)) := fun o z => ind_of h h un0 l l (hD o) z
  obtain ⟨ρ, hρ⟩ := ex_rho c.eO T
  have hρΓ : ∀ (o : 𝓞 F), ∀ z ∈ Γ, ρ (o : F) z ∈ Γ := fun o z hz => by
    rw [← c.eO.apply_symm_apply o, hρ]; exact (ind _).mem hz
  have hg : c.D.g = 2 * Module.finrank ℚ F := by
    rw [← c.D.rk, ← RingOfIntegers.rank]; congr 1; exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
  obtain ⟨j, j_smul₂, tor, surj⟩ := ex_j ρ Γ h.lat hρΓ hg
  have col : ∀ i : UnitaryLift.EvenUnitaryIndex 2, ∃ w : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ a,
      etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • w) = pt h (j (Pi.single i a)) := fun i =>
    ex_col c p ((pt h).comp (j.comp (AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex 2 => F) i))) (fun a => by
      obtain ⟨n, hn, k⟩ := tor (Pi.single i a)
      exact ⟨n, hn, by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_nsmul, pt_zero]; exact k⟩) fun o a => by
        have : (Pi.single i ((c.eO o : F) * a) : UnitaryLift.EvenUnitaryIndex 2 → F) = (c.eO o : F) • Pi.single i a := by
          funext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]
        simp only [AddMonoidHom.comp_apply]
        rw [show ∀ x, AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex 2 => F) i x = Pi.single i x from fun _ => rfl, this, j_smul₂, hρ]
        exact (ind o _).symm
  choose wc hwc using col
  let W : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.of fun k i => wc i k
  have eta : ∀ y, p.μ.η (c.eV.symm (W *ᵥ rationalToAdelicVector₂ y)) = pt h (j y) := fun y => by
    have : W *ᵥ rationalToAdelicVector₂ y = ∑ i, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (y i) • wc i := by
      funext k; simp [W, mulVec, dotProduct, rationalToAdelicVector₂, Algebra.smul_def, mul_comm]
    rw [← levelStructureMap_apply, this, map_sum]
    simp_rw [hwc]
    rw [← map_sum, ← map_sum, Finset.univ_sum_single y]
  obtain ⟨E, rf, pe⟩ := exists_riemannForm₂ c p h un0 hs un1 ent
  obtain ⟨ζ, hζ, hz⟩ := exists_weil_pairing_eq_exp_riemannForm c p h pe
  have hA : ∀ (m : ℕ) y, c.eV.symm (W *ᵥ rationalToAdelicVector₂ (m • y)) = m • c.eV.symm (W *ᵥ rationalToAdelicVector₂ y) := fun m y => by
    rw [← map_nsmul, ← mulVec_smul]; congr 2; funext k; simp [rationalToAdelicVector₂]
  refine ⟨⟨Γ, e, h, E, rf, s, hs, ζ, hζ, ρ, fun φ => finrank_eigenspace_of_kottwitz₂ c Dv ℓ ρ (fun o z => by rw [hρ]; exact hT o z)
    (fun j0 => by have := hr j0 ⟨⊥, Ideal.isPrime_bot⟩; rwa [Module.rankAtStalk_eq_finrank_of_free] at this) φ,
    j, j_smul₂, tor, surj, W, eta, fun y y' => ?_⟩⟩
  obtain ⟨n, hn, k⟩ := tor y
  obtain ⟨n', hn', k'⟩ := tor y'
  have hm := Nat.mul_pos hn hn'
  replace k : (n * n') • j y ∈ Γ := by rw [mul_comm, mul_smul]; exact Γ.nsmul_mem k _
  replace k' : (n * n') • j y' ∈ Γ := by rw [mul_smul]; exact Γ.nsmul_mem k' _
  generalize n * n' = m at *
  have dv : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, ∃ y₁, m • y₁ = y := fun y =>
    ⟨(m : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
  obtain ⟨y, rfl⟩ := dv y
  obtain ⟨y', rfl⟩ := dv y'
  rw [map_nsmul, ← mul_smul] at k k'
  have := hz _ _ _ _ (eta y) (eta y') _ (Nat.mul_pos hm hm) k k'
  rw [hA, hA]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
  rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
end UniformisationExists₃
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open NumberField Matrix Complex Multiplicative
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformisationExists₃
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem tr_star (x : F) : Algebra.trace ℚ F (star x) = Algebra.trace ℚ F x :=
  Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj F).restrictScalars ℚ) x
theorem ex_rep (G : F →ₗ[ℚ] ℚ) : ∃ γ : F, ∀ x, G x = Algebra.trace ℚ F (γ * x) := by
  refine ⟨((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm G, fun x => ?_⟩
  rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def (traceForm_nondegenerate ℚ F), LinearEquiv.apply_symm_apply]
theorem tr_inj {a : F} (h : ∀ x, Algebra.trace ℚ F (a * x) = 0) : a = 0 :=
  (traceForm_nondegenerate ℚ F).1 a fun x => by rw [Algebra.traceForm_apply]; exact h x
theorem form_core (ξ : F) (hξ : star ξ = -ξ) (h0 : ξ ≠ 0) (B : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) →+ ℚ)
    (sk : ∀ y y', B y y' = -B y' y) (adj : ∀ (a : F) y y', B (a • y) y' = B y (star a • y')) :
    ∃ β : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F, βᴴ = β ∧ ∀ y y', B y y' = trF ξ β y y' := by
  have G : ∀ k l : UnitaryLift.EvenUnitaryIndex 2, ∃ γ : F, ∀ a, B (Pi.single k 1) (Pi.single l a) = Algebra.trace ℚ F (γ * a) := fun k l =>
    ex_rep ((B (Pi.single k 1)).comp (AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex 2 => F) l)).toRatLinearMap
  choose γ hγ using G
  have ps : ∀ (k : UnitaryLift.EvenUnitaryIndex 2) (a : F), (Pi.single k a : UnitaryLift.EvenUnitaryIndex 2 → F) = a • Pi.single k 1 := fun k a => by
    funext i; rcases eq_or_ne i k with rfl | hi <;> simp [*]
  have hγs : ∀ k l, γ k l = -star (γ l k) := fun k l => by
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine tr_inj fun a => ?_
    have e1 := hγ k l a
    have e2 := hγ l k (star a)
    have e : Algebra.trace ℚ F (γ k l * a) = -Algebra.trace ℚ F (γ l k * star a) := by
      rw [← hγ, ← hγ, sk, ps l a, adj, ← ps]
    rw [add_mul, map_add, e, ← tr_star (γ l k * star a), star_mul, star_star, mul_comm a, neg_add_cancel]
  refine ⟨Matrix.of fun k l => ξ⁻¹ * γ k l, ?_, fun y y' => ?_⟩
  · ext k l
    rw [conjTranspose_apply, of_apply, of_apply, star_mul', star_inv₀, hξ, hγs k l, inv_neg]; ring
  have term : ∀ k l, B (Pi.single k (y k)) (Pi.single l (y' l)) = Algebra.trace ℚ F (γ k l * (star (y k) * y' l)) :=
    fun k l => by rw [ps k (y k), adj, ps l (y' l), smul_smul, ← ps, hγ]
  conv_lhs => rw [← Finset.univ_sum_single y, ← Finset.univ_sum_single y']
  simp only [map_sum, AddMonoidHom.finsetSum_apply, term, trF, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply,
    of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1; field_simp
theorem riemannFormIsTraceForm_holds₂ : RiemannFormIsTraceForm₂ := by
  intro F _ _ _ c p u
  have rat : ∀ y y', ∃ r : ℚ, (r : ℝ) = u.E (u.j y) (u.j y') := fun y y' => by
    obtain ⟨n, hn, h⟩ := u.tor y
    obtain ⟨m, hm, h'⟩ := u.tor y'
    obtain ⟨i, hi⟩ := u.rf.1.int _ h _ h'
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
    exact ⟨i / (m * n), by push_cast; rw [← hi]; field_simp⟩
  choose f hf using rat
  let B : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) →+ ℚ := AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (f y) fun a b =>
    Rat.cast_injective (α := ℝ) (by simp [hf])) fun a b => AddMonoidHom.ext fun y =>
      Rat.cast_injective (α := ℝ) (by simp [hf])
  have hB : ∀ y y', (B y y' : ℝ) = u.E (u.j y) (u.j y') := hf
  have dv : ∀ (n : ℕ), 0 < n → ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, ∃ y₁, n • y₁ = y := fun n hn y =>
    ⟨(n : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩
  have hO : ∀ (o : c.D.O) y, c.eV.symm (u.W *ᵥ rationalToAdelicVector₂ ((c.eO o : F) • y)) = o • c.eV.symm (u.W *ᵥ rationalToAdelicVector₂ y) := fun o y => by
    apply c.eV.injective
    rw [c.eV_lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← mulVec_smul]
    congr 1; funext k; simp [rationalToAdelicVector₂, Algebra.smul_def]
  have a1 : ∀ (o : c.D.O) y y', u.E (u.j ((c.eO o : F) • y)) (u.j y') =
      u.E (u.j y) (u.j (star (c.eO o : F) • y')) := by
    intro o y y'
    rw [← sub_eq_zero]
    refine UnitaryShimuraModels.Un.real_zero fun n hn => ?_
    obtain ⟨y, rfl⟩ := dv n hn y
    have h1 := u.weil ((c.eO o : F) • y) y'
    have h2 := u.weil y (star (c.eO o : F) • y')
    rw [hO, c.D.ψ_adj, ← hO, c.orderEquiv_star, h2] at h1
    obtain ⟨m, hm⟩ := UnitaryShimuraModels.Un.exp_eq h1
    rw [smul_comm (_ : F) n y]
    simp only [map_nsmul, LinearMap.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    rcases u.hs with s | s <;> rw [s] at hm
    · exact ⟨-m, by push_cast; rw [← hm]; ring⟩
    · exact ⟨m, by rw [← hm]; ring⟩
  have adj : ∀ (a : F) y y', B (a • y) y' = B y (star a • y') := fun a y y' => by
    obtain ⟨n, o, hn, ho⟩ := int_mult a
    have h := a1 (c.eO.symm o) y y'
    rw [RingEquiv.apply_symm_apply, ← ho, star_nsmul, smul_assoc, smul_assoc] at h
    simp only [map_nsmul, LinearMap.smul_apply] at h
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    refine Rat.cast_injective (α := ℝ) ?_
    rw [hB, hB]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') h
  have h0 : c.ξ ≠ 0 := fun h => by
    have := c.ξ_im (Classical.arbitrary _)
    simp [h] at this
  obtain ⟨β, hβ, h⟩ := form_core c.ξ c.ξ_star h0 B
    (fun y y' => Rat.cast_injective (α := ℝ) (by push_cast; rw [hB, hB]; exact UnitaryShimuraModels.Un.skew u.rf.1.alt _ _)) adj
  exact ⟨β, hβ, fun y y' => by rw [← hB, h]⟩
end UniformisationExists₃
end MiddleDegreeVanishing
end
end

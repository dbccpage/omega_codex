import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures.WeakApproximationDensity
section an
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} {F : Filter X}
theorem tendsto_matrix_inv_of_det_ne_zero {f : X → Matrix ι ι K} {M : Matrix ι ι K} (hf : Tendsto f F (𝓝 M)) (hM : M.det ≠ 0) :
    Tendsto (fun x => (f x)⁻¹) F (𝓝 M⁻¹) := by
  have hd : Tendsto (fun x => (f x).det) F (𝓝 M.det) := ((continuous_id.matrix_det).tendsto M).comp hf
  have ha : Tendsto (fun x => (f x).adjugate) F (𝓝 M.adjugate) := ((continuous_id.matrix_adjugate).tendsto M).comp hf
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hd.inv₀ hM).smul ha
theorem tendsto_generalLinear_of_tendsto_val₂ {f : X → GL ι K} {x : GL ι K} (hf : Tendsto (fun q => (f q).val) F (𝓝 x.val)) :
    Tendsto f F (𝓝 x) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  have h2 : Tendsto (fun q => ((f q)⁻¹ : GL ι K).val) F (𝓝 (x⁻¹ : GL ι K).val) := by
    simp only [Matrix.coe_units_inv]
    exact tendsto_matrix_inv_of_det_ne_zero hf (Matrix.isUnits_det_units x).ne_zero
  exact hf.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h2)
end an

theorem matrix_map_smul_ringHom₉ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {ι : Type} (c : A) (M : Matrix ι ι A) :
    (c • M).map f = f c • M.map f := by
  ext i j; simp
section main
variable {n : ℕ}
def HermitianFormMatrix₂ (n : ℕ) (A : Type) [CommRing A] : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A := 1
theorem hermitianFormMatrix_mul_self {A : Type} [CommRing A] : HermitianFormMatrix₂ n A * HermitianFormMatrix₂ n A = 1 := by simp [HermitianFormMatrix₂]
theorem JJ_conjTranspose {A : Type} [CommRing A] [StarRing A] : (HermitianFormMatrix₂ n A)ᴴ = HermitianFormMatrix₂ n A := by simp [HermitianFormMatrix₂]
theorem JJ_map_ringHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (HermitianFormMatrix₂ n A).map f = HermitianFormMatrix₂ n B := by
  simp only [HermitianFormMatrix₂]; exact Matrix.map_one _ (map_zero _) (map_one _)
def unitaryLieProjection {A : Type} [CommRing A] [StarRing A] (h : A) (B : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) :
    Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A := h • (B - HermitianFormMatrix₂ n A * Bᴴ * HermitianFormMatrix₂ n A)
abbrev finiteAdeleHalf (E : Type) [Field E] [NumberField E] : AutomorphicRepresentationsGL.FiniteAdeles₄ E := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 2⁻¹
def cayleyParam {A : Type} [Field A] (M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A :=
  (1 - M)⁻¹ + (1 - M)⁻¹ - 1
theorem mapMatrix_inv_of_field {A B : Type} [Field A] [Field B] (f : A →+* B) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) : f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  rcases eq_or_ne M.det 0 with h | h
  · have h' : (f.mapMatrix M).det = 0 := by rw [← RingHom.map_det, h, map_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [h]), Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h'),
      map_zero]
  · exact (Matrix.inv_eq_right_inv (by rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), map_one])).symm
theorem cayleyParam_map₂ {A B : Type} [Field A] [Field B] (f : A →+* B) (M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) :
    (cayleyParam M).map f = cayleyParam (M.map f) := by
  change f.mapMatrix ((1 - M)⁻¹ + (1 - M)⁻¹ - 1) = (1 - f.mapMatrix M)⁻¹ + (1 - f.mapMatrix M)⁻¹ - 1
  rw [map_sub, map_add, map_one, mapMatrix_inv_of_field, map_sub, map_one]
theorem cayleyParam_unitaryLieProjection_unitary {A : Type} [Field A] [StarRing A] (M : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A)
    (hd : (1 - unitaryLieProjection 2⁻¹ M).det ≠ 0) : cayleyParam (unitaryLieProjection 2⁻¹ M) * HermitianFormMatrix₂ n A * (cayleyParam (unitaryLieProjection 2⁻¹ M))ᴴ = HermitianFormMatrix₂ n A := by
  have s2 : HermitianFormMatrix₂ n A * HermitianFormMatrix₂ n A = 1 := hermitianFormMatrix_mul_self
  have ss : (HermitianFormMatrix₂ n A)ᴴ = HermitianFormMatrix₂ n A := JJ_conjTranspose
  have st : star (2⁻¹ : A) = 2⁻¹ := by rw [star_inv₀, star_ofNat]
  have lie : unitaryLieProjection 2⁻¹ M * HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A * (unitaryLieProjection 2⁻¹ M)ᴴ = 0 := by
    simp only [unitaryLieProjection, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, ss, st,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have s2' : ∀ X, HermitianFormMatrix₂ n A * (HermitianFormMatrix₂ n A * X) = X := fun X => by
      rw [← Matrix.mul_assoc, s2, Matrix.one_mul]
    convert smul_zero (2⁻¹ : A) using 2
    simp only [sub_mul, mul_sub, Matrix.mul_assoc, s2, Matrix.mul_one, s2']
    abel
  set P := 1 - unitaryLieProjection 2⁻¹ M with hP
  set R := P⁻¹
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hd
  have hRP : R * P = 1 := Matrix.nonsing_inv_mul _ hu
  have hPR : Pᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRP, conjTranspose_one]
  have k2 : P * HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A * Pᴴ = HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A := by
    rw [hP, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [show HermitianFormMatrix₂ n A - unitaryLieProjection 2⁻¹ M * HermitianFormMatrix₂ n A + (HermitianFormMatrix₂ n A - HermitianFormMatrix₂ n A * (unitaryLieProjection 2⁻¹ M)ᴴ) =
      HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A - (unitaryLieProjection 2⁻¹ M * HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A * (unitaryLieProjection 2⁻¹ M)ᴴ) by abel, lie,
      sub_zero]
  have k : R * (P * HermitianFormMatrix₂ n A + HermitianFormMatrix₂ n A * Pᴴ) * Rᴴ = HermitianFormMatrix₂ n A * Rᴴ + R * HermitianFormMatrix₂ n A := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc R P, hRP, Matrix.one_mul, Matrix.mul_assoc R,
      Matrix.mul_assoc (HermitianFormMatrix₂ n A), hPR, Matrix.mul_one]
  rw [k2] at k
  have h3 : R * HermitianFormMatrix₂ n A * Rᴴ + R * HermitianFormMatrix₂ n A * Rᴴ = HermitianFormMatrix₂ n A * Rᴴ + R * HermitianFormMatrix₂ n A := by
    rw [← k]; noncomm_ring
  show (R + R - 1) * HermitianFormMatrix₂ n A * (R + R - 1)ᴴ = HermitianFormMatrix₂ n A
  rw [conjTranspose_sub, conjTranspose_add, conjTranspose_one]
  calc _ = (R * HermitianFormMatrix₂ n A * Rᴴ + R * HermitianFormMatrix₂ n A * Rᴴ) + (R * HermitianFormMatrix₂ n A * Rᴴ + R * HermitianFormMatrix₂ n A * Rᴴ) -
        R * HermitianFormMatrix₂ n A - R * HermitianFormMatrix₂ n A - HermitianFormMatrix₂ n A * Rᴴ - HermitianFormMatrix₂ n A * Rᴴ + HermitianFormMatrix₂ n A := by
        noncomm_ring
    _ = HermitianFormMatrix₂ n A := by rw [h3]; abel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem prj_cont : Continuous (unitaryLieProjection (finiteAdeleHalf E) (A := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (n := n)) := by
  unfold unitaryLieProjection
  have c : Continuous fun B : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => B := continuous_id
  exact (c.sub ((continuous_const.matrix_mul c.matrix_conjTranspose).matrix_mul
    continuous_const)).const_smul (finiteAdeleHalf E)
theorem prj_map (q : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) E) :
    unitaryLieProjection (finiteAdeleHalf E) (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = (unitaryLieProjection 2⁻¹ q).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  have h1 : (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ = qᴴ.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    refine Matrix.ext fun i j => ?_
    simp only [conjTranspose_apply, Matrix.map_apply]
    change (UnitaryLift.cA E).c _ = _
    rw [(UnitaryLift.cA E).ext]; rfl
  have h2 : HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) = (HermitianFormMatrix₂ n E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (JJ_map_ringHom _).symm
  rw [unitaryLieProjection, unitaryLieProjection, h1, h2, matrix_map_smul_ringHom₉]
  congr 1
  change _ = (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).mapMatrix (q - HermitianFormMatrix₂ n E * qᴴ * HermitianFormMatrix₂ n E)
  rw [map_sub, map_mul, map_mul]
  rfl
end main
end ThetaMeasures.WeakApproximationDensity

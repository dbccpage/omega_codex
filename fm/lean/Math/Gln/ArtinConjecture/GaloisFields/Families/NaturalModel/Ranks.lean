import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.GroupRingMatrices
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.NaturalModelCochainIso
open IntegralDuality IntegralDuality.IntegralCochainIdentification IntegralDuality.FreeResolutionFromExactness ArtinGaloisProofs.HomComplexMatrixModel

section cons
variable {Γ : Type} [Group Γ] (Fr : FiniteFreeGroupRingResolution Γ PUnit) (nn : ℕ)

theorem EdE (j : ℕ) : TruncationIdempotent Fr nn (j + 1) * Fr.d j * TruncationIdempotent Fr nn j = TruncationIdempotent Fr nn (j + 1) * Fr.d j := by
  by_cases h : j < nn
  · rw [Em_lt Fr nn h, Matrix.mul_one]
  · rw [Em_gt Fr nn (by omega : nn < j + 1), Matrix.zero_mul, Matrix.zero_mul]

theorem key {A : Type} [CommRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A) (k : ℕ) :
    blk ρA (TruncationIdempotent Fr nn (k + 1 + 1)) * blk ρA (Fr.d (k + 1)) * blk ρA (TruncationIdempotent Fr nn (k + 1)) * blk ρA (Fr.d k) = 0 := by
  rw [← blk_mul, ← blk_mul, ← blk_mul, EdE, Matrix.mul_assoc, d_mul_d, Matrix.mul_zero, blk_zero]

variable (hex : ∃ Y : Matrix (Fin (Fr.m nn)) (Fin (Fr.m (nn + 1))) (MonoidAlgebra ℤ Γ), Fr.d nn * Y * Fr.d nn = Fr.d nn)

theorem mF_Em_comp_rT (k : ℕ) : mF (TruncationIdempotent Fr nn k) ≫ rT Fr nn hex k = rT Fr nn hex k := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (x : Fin (Fr.m k) →₀ MonoidAlgebra ℤ Γ) =>
    Subtype.ext (DFunLike.coe_injective ?_)))
  change ⇑((mF (TruncationIdempotent Fr nn k)).hom ((mF (TruncationIdempotent Fr nn k)).hom x)) = ⇑((mF (TruncationIdempotent Fr nn k)).hom x)
  rw [mF_hom_eq_vecMul, mF_hom_eq_vecMul, Matrix.vecMul_vecMul, Em_idem Fr nn hex]

theorem rT_comp_iT_eq_mF_Em (k : ℕ) : rT Fr nn hex k ≫ iT Fr nn k = mF (TruncationIdempotent Fr nn k) :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl))

theorem rT_comp_dT (k : ℕ) :
    rT Fr nn hex (k + 1) ≫ dT Fr nn k = mF (TruncationIdempotent Fr nn (k + 1) * Fr.d k) ≫ rT Fr nn hex k := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (x : Fin (Fr.m (k + 1)) →₀ MonoidAlgebra ℤ Γ) =>
    Subtype.ext (DFunLike.coe_injective ?_)))
  change ⇑((dF Fr k).hom ((mF (TruncationIdempotent Fr nn (k + 1))).hom x)) =
    ⇑((mF (TruncationIdempotent Fr nn k)).hom ((mF (TruncationIdempotent Fr nn (k + 1) * Fr.d k)).hom x))
  rw [resolution_differential_eq_vecMul, mF_hom_eq_vecMul, mF_hom_eq_vecMul, mF_hom_eq_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, EdE]

variable {A : Type} [CommRing A] [IsLocalRing A] {d : ℕ} (ρA : Γ →* Matrix (Fin d) (Fin d) A)

include hex in
theorem eIdem (k : ℕ) : blk ρA (TruncationIdempotent Fr nn k) * blk ρA (TruncationIdempotent Fr nn k) = blk ρA (TruncationIdempotent Fr nn k) := by
  rw [← blk_mul, Em_idem Fr nn hex]

def rk (k : ℕ) : ℕ := (idem_split _ (eIdem Fr nn hex ρA k)).choose
def TermInclusionMatrix (k : ℕ) : Matrix (Fin (Fr.m k) × Fin d) (Fin (rk Fr nn hex ρA k)) A :=
  (idem_split _ (eIdem Fr nn hex ρA k)).choose_spec.choose
def TermProjectionMatrix (k : ℕ) : Matrix (Fin (rk Fr nn hex ρA k)) (Fin (Fr.m k) × Fin d) A :=
  (idem_split _ (eIdem Fr nn hex ρA k)).choose_spec.choose_spec.choose

theorem termProjection_mul_termInclusion (k : ℕ) : TermProjectionMatrix Fr nn hex ρA k * TermInclusionMatrix Fr nn hex ρA k = 1 :=
  (idem_split _ (eIdem Fr nn hex ρA k)).choose_spec.choose_spec.choose_spec.1
theorem UV (k : ℕ) : TermInclusionMatrix Fr nn hex ρA k * TermProjectionMatrix Fr nn hex ρA k = blk ρA (TruncationIdempotent Fr nn k) :=
  (idem_split _ (eIdem Fr nn hex ρA k)).choose_spec.choose_spec.choose_spec.2

theorem termProjection_mul_idempotent (k : ℕ) : TermProjectionMatrix Fr nn hex ρA k * blk ρA (TruncationIdempotent Fr nn k) = TermProjectionMatrix Fr nn hex ρA k := by
  rw [← UV Fr nn hex ρA k, ← Matrix.mul_assoc, termProjection_mul_termInclusion, Matrix.one_mul]
theorem idempotent_mul_termInclusion (k : ℕ) : blk ρA (TruncationIdempotent Fr nn k) * TermInclusionMatrix Fr nn hex ρA k = TermInclusionMatrix Fr nn hex ρA k := by
  rw [← UV Fr nn hex ρA k, Matrix.mul_assoc, termProjection_mul_termInclusion, Matrix.mul_one]

def dZ (k : ℕ) : Matrix (Fin (rk Fr nn hex ρA (k + 1))) (Fin (rk Fr nn hex ρA k)) A :=
  TermProjectionMatrix Fr nn hex ρA (k + 1) * blk ρA (Fr.d k) * TermInclusionMatrix Fr nn hex ρA k

theorem modelDifferential_mul_eq_zero (k : ℕ) : dZ Fr nn hex ρA (k + 1) * dZ Fr nn hex ρA k = 0 := by
  unfold dZ
  calc TermProjectionMatrix Fr nn hex ρA (k + 1 + 1) * blk ρA (Fr.d (k + 1)) * TermInclusionMatrix Fr nn hex ρA (k + 1) *
        (TermProjectionMatrix Fr nn hex ρA (k + 1) * blk ρA (Fr.d k) * TermInclusionMatrix Fr nn hex ρA k)
      = TermProjectionMatrix Fr nn hex ρA (k + 1 + 1) * blk ρA (Fr.d (k + 1)) *
          (TermInclusionMatrix Fr nn hex ρA (k + 1) * TermProjectionMatrix Fr nn hex ρA (k + 1)) * blk ρA (Fr.d k) * TermInclusionMatrix Fr nn hex ρA k := by
        simp only [Matrix.mul_assoc]
    _ = TermProjectionMatrix Fr nn hex ρA (k + 1 + 1) * blk ρA (TruncationIdempotent Fr nn (k + 1 + 1)) * blk ρA (Fr.d (k + 1)) *
          blk ρA (TruncationIdempotent Fr nn (k + 1)) * blk ρA (Fr.d k) * TermInclusionMatrix Fr nn hex ρA k := by
        rw [UV, termProjection_mul_idempotent]
    _ = TermProjectionMatrix Fr nn hex ρA (k + 1 + 1) * (blk ρA (TruncationIdempotent Fr nn (k + 1 + 1)) * blk ρA (Fr.d (k + 1)) *
          blk ρA (TruncationIdempotent Fr nn (k + 1)) * blk ρA (Fr.d k)) * TermInclusionMatrix Fr nn hex ρA k := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

theorem rk_gt {k : ℕ} (hk : nn < k) : rk Fr nn hex ρA k = 0 :=
  rank_zero_of (TermInclusionMatrix Fr nn hex ρA k) (TermProjectionMatrix Fr nn hex ρA k) (termProjection_mul_termInclusion Fr nn hex ρA k)
    (by rw [UV, Em_gt Fr nn hk, blk_zero])

variable {R : Type} [CommRing R] (φ : A →+* R)

def unc (m : ℕ) : (Fin m → Fin d → R) →ₗ[R] (Fin m × Fin d → R) where
  toFun v := Function.uncurry v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ModelComparisonComponent (k : ℕ) : (TruncatedResolutionTerm Fr nn k ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA φ)) →ₗ[R] (Fin (rk Fr nn hex ρA k) → R) :=
  ((TermProjectionMatrix Fr nn hex ρA k).map φ).mulVecLin ∘ₗ unc (Fr.m k) ∘ₗ
    (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k))).toLinearMap ∘ₗ pre (ArtinGalois.Fam.matRep ρA φ) (rT Fr nn hex k)

theorem wE (k : ℕ) (f : TruncatedResolutionTerm Fr nn k ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA φ)) :
    (blk ρA (TruncationIdempotent Fr nn k)).map φ *ᵥ
        Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f)) =
      Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f)) := by
  rw [← uncurry_eqvF_mF_comp_eq_blk_mulVec, ← Category.assoc, mF_Em_comp_rT]

theorem Gk_dT_comp_eq_mulVec (i : ℕ) (f : TruncatedResolutionTerm Fr nn i ⟶ intRep₂ (ArtinGalois.Fam.matRep ρA φ)) :
    ModelComparisonComponent Fr nn hex ρA φ (i + 1) (dT Fr nn i ≫ f) = (dZ Fr nn hex ρA i).map φ *ᵥ ModelComparisonComponent Fr nn hex ρA φ i f := by
  have hw := wE Fr nn hex ρA φ i f
  have hL : (TermProjectionMatrix Fr nn hex ρA (i + 1)).map φ * (blk ρA (TruncationIdempotent Fr nn (i + 1) * Fr.d i)).map φ =
      (TermProjectionMatrix Fr nn hex ρA (i + 1) * blk ρA (Fr.d i)).map φ := by
    rw [← Matrix.map_mul, blk_mul, ← Matrix.mul_assoc, termProjection_mul_idempotent]
  have hR : (TermProjectionMatrix Fr nn hex ρA (i + 1) * blk ρA (Fr.d i)).map φ * (blk ρA (TruncationIdempotent Fr nn i)).map φ =
      (dZ Fr nn hex ρA i).map φ * (TermProjectionMatrix Fr nn hex ρA i).map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, dZ,
      Matrix.mul_assoc (TermProjectionMatrix Fr nn hex ρA (i + 1) * blk ρA (Fr.d i)), UV]
  change (TermProjectionMatrix Fr nn hex ρA (i + 1)).map φ *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m (i + 1)))
      (rT Fr nn hex (i + 1) ≫ dT Fr nn i ≫ f)) = (dZ Fr nn hex ρA i).map φ *ᵥ ((TermProjectionMatrix Fr nn hex ρA i).map φ *ᵥ
      Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m i)) (rT Fr nn hex i ≫ f)))
  rw [← Category.assoc, rT_comp_dT, Category.assoc, uncurry_eqvF_mF_comp_eq_blk_mulVec]
  conv_lhs => rw [Matrix.mulVec_mulVec, hL]
  conv_rhs => rw [Matrix.mulVec_mulVec, ← hR, ← Matrix.mulVec_mulVec, hw]

theorem Gk_injective (k : ℕ) : Function.Injective (ModelComparisonComponent Fr nn hex ρA φ k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hw := wE Fr nn hex ρA φ k f
  change (TermProjectionMatrix Fr nn hex ρA k).map φ *ᵥ
    Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f)) = 0 at hf
  have h0 : Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f)) = 0 := by
    rw [← hw, ← UV Fr nn hex ρA k, Matrix.map_mul, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero]
  have h1 : freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k)) (rT Fr nn hex k ≫ f) = 0 := by
    funext a b
    exact congrFun h0 (a, b)
  have h2 : rT Fr nn hex k ≫ f = 0 := (freeHomLinearEquiv _ _).injective (h1.trans (map_zero _).symm)
  rw [← Category.id_comp f, ← iT_comp_rT_eq_id Fr nn hex k, Category.assoc, h2, Limits.comp_zero]

theorem Gk_surjective (k : ℕ) : Function.Surjective (ModelComparisonComponent Fr nn hex ρA φ k) := by
  intro z
  refine ⟨iT Fr nn k ≫ (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k))).symm
    (Function.curry ((TermInclusionMatrix Fr nn hex ρA k).map φ *ᵥ z)), ?_⟩
  change (TermProjectionMatrix Fr nn hex ρA k).map φ *ᵥ Function.uncurry (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k))
    (rT Fr nn hex k ≫ iT Fr nn k ≫ (freeHomLinearEquiv (ArtinGalois.Fam.matRep ρA φ) (Fin (Fr.m k))).symm
      (Function.curry ((TermInclusionMatrix Fr nn hex ρA k).map φ *ᵥ z)))) = z
  rw [← Category.assoc, rT_comp_iT_eq_mF_Em, uncurry_eqvF_mF_comp_eq_blk_mulVec, LinearEquiv.apply_symm_apply, Function.uncurry_curry]
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  simp only [idempotent_mul_termInclusion, termProjection_mul_termInclusion]
  rw [Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec]

def truncatedCochainsIsoMatrixComplex : homCochainComplex (ArtinGalois.Fam.matRep ρA φ) (truncatedComplex Fr nn) ≅ ArtinGalois.Fam.BaseChangedMatrixComplex (dZ Fr nn hex ρA) (modelDifferential_mul_eq_zero Fr nn hex ρA) φ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k => (LinearEquiv.ofBijective (ModelComparisonComponent Fr nn hex ρA φ k)
      ⟨Gk_injective Fr nn hex ρA φ k, Gk_surjective Fr nn hex ρA φ k⟩).toModuleIso)
    (by
      rintro i j (rfl : i + 1 = j)
      refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
      change ((ArtinGalois.Fam.BaseChangedMatrixComplex (dZ Fr nn hex ρA) (modelDifferential_mul_eq_zero Fr nn hex ρA) φ).d i (i + 1)).hom (ModelComparisonComponent Fr nn hex ρA φ i f) =
        ModelComparisonComponent Fr nn hex ρA φ (i + 1) ((truncatedComplex Fr nn).d (i + 1) i ≫ f)
      rw [truncatedComplex_d, Gk_dT_comp_eq_mulVec]
      simp [ArtinGalois.Fam.BaseChangedMatrixComplex, ArtinGalois.Fam.toCC])

end cons
end ArtinGaloisProofs.NaturalModelCochainIso

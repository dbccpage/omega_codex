import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.ReductionToGraph
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open WithLp
variable {B : Base} (D : Datum B)

def ExteriorPairToEuclidean (m m' : ℕ) : (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)) →ₗ[ℂ] EuclideanSpace ℂ ((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D)) :=
  (WithLp.linearEquiv 2 ℂ (((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D)) → ℂ)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun s => Sum.elim
      (fun i => LinearMap.proj (R := ℂ) (φ := fun _ : Fin m → MatrixUnitIndex D => ℂ) i ∘ₗ
        (WithLp.linearEquiv 2 ℂ ((Fin m → MatrixUnitIndex D) → ℂ)).toLinearMap ∘ₗ ExteriorPowerUnitaryModel D m ∘ₗ LinearMap.fst ℂ _ _)
      (fun i => LinearMap.proj (R := ℂ) (φ := fun _ : Fin m' → MatrixUnitIndex D => ℂ) i ∘ₗ
        (WithLp.linearEquiv 2 ℂ ((Fin m' → MatrixUnitIndex D) → ℂ)).toLinearMap ∘ₗ ExteriorPowerUnitaryModel D m' ∘ₗ LinearMap.snd ℂ _ _) s)

theorem Fp_inl (m m' : ℕ) (v : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)) (i : Fin m → MatrixUnitIndex D) :
    ofLp (ExteriorPairToEuclidean D m m' v) (Sum.inl i) = ofLp (ExteriorPowerUnitaryModel D m v.1) i := rfl

theorem Fp_inr (m m' : ℕ) (v : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)) (i : Fin m' → MatrixUnitIndex D) :
    ofLp (ExteriorPairToEuclidean D m m' v) (Sum.inr i) = ofLp (ExteriorPowerUnitaryModel D m' v.2) i := rfl

theorem Fp_inj (m m' : ℕ) : Function.Injective (ExteriorPairToEuclidean D m m') := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h1 : ExteriorPowerUnitaryModel D m v.1 = 0 := by
    apply (WithLp.linearEquiv 2 ℂ ((Fin m → MatrixUnitIndex D) → ℂ)).injective
    funext i
    change ofLp (ExteriorPowerUnitaryModel D m v.1) i = ofLp (0 : EuclideanSpace ℂ (Fin m → MatrixUnitIndex D)) i
    rw [← Fp_inl, hv]; rfl
  have h2 : ExteriorPowerUnitaryModel D m' v.2 = 0 := by
    apply (WithLp.linearEquiv 2 ℂ ((Fin m' → MatrixUnitIndex D) → ℂ)).injective
    funext i
    change ofLp (ExteriorPowerUnitaryModel D m' v.2) i = ofLp (0 : EuclideanSpace ℂ (Fin m' → MatrixUnitIndex D)) i
    rw [← Fp_inr, hv]; rfl
  have e1 := exteriorPowerUnitaryModel_injective D m (h1.trans (map_zero _).symm)
  have e2 := exteriorPowerUnitaryModel_injective D m' (h2.trans (map_zero _).symm)
  exact Prod.ext e1 e2

def ExteriorPairBlockAction (m m' : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    EuclideanSpace ℂ ((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D)) →ₗ[ℂ] EuclideanSpace ℂ ((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D)) :=
  Matrix.toLpLin 2 2 (Matrix.fromBlocks (AdjointTensorPowerMatrix D m k) 0 0 (AdjointTensorPowerMatrix D m' k))

theorem inner_Tp_Tp (m m' : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k)
    (u v : EuclideanSpace ℂ ((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D))) :
    inner ℂ (ExteriorPairBlockAction D m m' k u) (ExteriorPairBlockAction D m m' k v) = inner ℂ u v := by
  have hU : (Matrix.fromBlocks (AdjointTensorPowerMatrix D m k) 0 0 (AdjointTensorPowerMatrix D m' k)).conjTranspose *
      Matrix.fromBlocks (AdjointTensorPowerMatrix D m k) 0 0 (AdjointTensorPowerMatrix D m' k) = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [conjTranspose_Pm_mul_self D m k hk, conjTranspose_Pm_mul_self D m' k hk, Matrix.fromBlocks_one]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [ExteriorPairBlockAction, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_comm]

theorem Fp_equiv (m m' : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (v : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)) :
    ExteriorPairToEuclidean D m m' ((exteriorPower.map m (adL D k)).prodMap (exteriorPower.map m' (adL D k)) v) =
      ExteriorPairBlockAction D m m' k (ExteriorPairToEuclidean D m m' v) := by
  apply (WithLp.linearEquiv 2 ℂ (((Fin m → MatrixUnitIndex D) ⊕ (Fin m' → MatrixUnitIndex D)) → ℂ)).injective
  funext s
  change ofLp (ExteriorPairToEuclidean D m m' _) s = ofLp (ExteriorPairBlockAction D m m' k _) s
  have hA := congrArg (fun L => ofLp (L v.1)) (Fm_comp_exteriorPower_map_adL D m k)
  have hB := congrArg (fun L => ofLp (L v.2)) (Fm_comp_exteriorPower_map_adL D m' k)
  simp only [LinearMap.comp_apply, Tm, Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at hA hB
  have hs : ofLp (ExteriorPairToEuclidean D m m' v) = Sum.elim (ofLp (ExteriorPowerUnitaryModel D m v.1)) (ofLp (ExteriorPowerUnitaryModel D m' v.2)) := by
    funext s; cases s <;> rfl
  simp only [ExteriorPairBlockAction, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hs, Matrix.fromBlocks_mulVec]
  cases s with
  | inl i => rw [Fp_inl]; simp [hA]
  | inr i => rw [Fp_inr]; simp [hB]

theorem maschke2 (m m' : ℕ) (M : Submodule ℂ (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)))
    (hM : ∀ k, InUnitaryCompactSubgroup D k → ∀ y ∈ M, (exteriorPower.map m (adL D k)).prodMap (exteriorPower.map m' (adL D k)) y ∈ M) :
    ∃ P : (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)) →ₗ[ℂ] (⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) × ⋀[ℂ]^m' (ComplexLieAlgebraCoordinates D)),
      (∀ y, P y ∈ M) ∧ (∀ y ∈ M, P y = y) ∧ ∀ k, InUnitaryCompactSubgroup D k →
        P ∘ₗ (exteriorPower.map m (adL D k)).prodMap (exteriorPower.map m' (adL D k)) =
          (exteriorPower.map m (adL D k)).prodMap (exteriorPower.map m' (adL D k)) ∘ₗ P := by
  obtain ⟨P, h1, h2, h3⟩ := unit_maschke (G := UnitaryCompactSubmonoid D)
    (fun k => (exteriorPower.map m (adL D k.1)).prodMap (exteriorPower.map m' (adL D k.1))) (ExteriorPairToEuclidean D m m')
    (Fp_inj D m m') (fun k => ExteriorPairBlockAction D m m' k.1) (fun k y => Fp_equiv D m m' k.1 y)
    (fun k u v => inner_Tp_Tp D m m' k.1 k.2 u v) M (fun k y hy => hM k.1 k.2 y hy)
  exact ⟨P, h1, h2, fun k hk => h3 ⟨k, hk⟩⟩

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

theorem beta_pos : 0 < D.β := by
  unfold Datum.β
  have h1 : 0 < Fintype.card (NumberField.InfinitePlace D.K) := Fintype.card_pos
  have h7 : 7 ≤ D.N := B.h7
  have h2 : 0 < D.N * (D.N - 1) / 2 := by
    apply Nat.div_pos _ (by norm_num)
    have h8 : 6 ≤ D.N - 1 := by omega
    calc 2 ≤ 7 * 6 := by norm_num
      _ ≤ D.N * (D.N - 1) := Nat.mul_le_mul h7 h8
  exact Nat.mul_pos h1 h2

theorem not_phi_conjEmbedding (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (h : Phi D j ι) : ¬ Phi D j (cj D ι) := by
  intro h'
  let e : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  apply NumberField.IsTotallyComplex.complexEmbedding_not_isReal e
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have h1 := h (IntermediateField.inclusion D.hEK x) (by simp)
  have h2 := h' (IntermediateField.inclusion D.hEK x) (by simp)
  have : (starRingEnd ℂ) (ι (IntermediateField.inclusion D.hEK x)) = ι (IntermediateField.inclusion D.hEK x) := by
    have h3 : cj D ι (IntermediateField.inclusion D.hEK x) = ι (IntermediateField.inclusion D.hEK x) := by
      rw [h1, h2]
    simpa [cj] using h3
  simpa [e, NumberField.ComplexEmbedding.conjugate_coe_eq] using this

end ArtinGaloisProofs.KTypeHighestWeight

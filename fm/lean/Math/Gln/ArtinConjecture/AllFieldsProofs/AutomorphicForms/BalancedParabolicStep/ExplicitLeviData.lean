import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ExplicitLeviDataStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.PolynomialEntries
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped NumberField Matrix Classical
open NumberField
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅)
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.BlockCoordinateBases AutomorphicCohomology.BlockAdjointAction AutomorphicCohomology.UnipotentCoordinateConjugation AutomorphicCohomology.UnipotentPolynomialAction AutomorphicCohomology.AdelicUnipotentLattice
namespace ArtinAllFieldsLemmas.LeviStructureConstruction

theorem leviExplicitStructure_core : ArtinAllFieldsProofs.P3_11.LeviStructureExists := by
  unfold ArtinAllFieldsProofs.P3_11.LeviStructureExists
  intro E _ a b σ m l W ι p hm hW hι hp
  obtain rfl := p_eq p hp
  obtain ⟨e₀, P, hR⟩ := lR_pol l
  have hWR : ∀ γ, W γ = ArtinAllFieldsProofs.P3_11.lR l fun τ => Matrix.GeneralLinearGroup.map τ γ := fun γ => (hW γ).trans (lR_ent l γ)
  obtain ⟨V', hV1, hV2⟩ := exists_inverse_Vm E
  have hS : ∀ (C : ℕ) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ E), C ≠ 0 →
      ∃ q : E, ∀ w, ‖AutomorphicRepresentationsGL.ev w (y - algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) q)‖ ≤ ‖AutomorphicRepresentationsGL.ev w (C : AutomorphicRepresentationsGL.FiniteAdeles₄ E)‖ :=
    fun C y hC => StrongApproximationBound.approx C y hC
  have hO : ∀ x : E, (∀ w, ‖AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1) ↔ x ∈ (algebraMap (𝓞 E) E).range :=
    fun x => StrongApproximationBound.integ x
  have hA1 := fun a b m g hm => UnipotentLevelBoundsProof.part1 (E := E) a b m g hm
  let d := Fintype.card ((Fin a × Fin b) × I0 E)
  let e : Fin d ≃ (Fin a × Fin b) × I0 E := (Fintype.equivFin _).symm
  have h1 := Pn_mul_Pm e hV1
  have h2 := Pm_mul_Pn e hV2
  obtain ⟨⟨e₁, P₁, hP₁⟩, e₂, P₂, hP₂⟩ :=
    FactorwiseAlgebraicity.algebraicInEachFactor_holds (E →+* ℂ) (Fin d) l.δ a b (ArtinAllFieldsProofs.P3_11.lR l) e₀ P (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 hR
  have hWs : ∀ x : GL (Fin a) E × standardParabolic E b σ,
      W (parabolicLeviSection x).1 = ArtinAllFieldsProofs.P3_11.lR l fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ) := by
    intro x
    rw [hWR, parabolicLeviSection_val]
    congr 1
    funext τ
    exact map_blockDiagonalGL τ _ _
  refine ⟨Fin d, inferInstance, inferInstance, piQ, parabolicLeviSection, (adF e).comp ((MonoidHom.id _).prodMap (standardParabolic E b σ).subtype),
    fun n k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ), UnipotentTranslation e (ArtinAllFieldsProofs.P3_11.lR l),
    (LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp ((embeddingPointsGL a).prodMap (embeddingPointsGL b)), ?_, ?_, ?_, ?_, ?_⟩
  · exact
    { sec := leviQuotient_parabolicLeviSection
      cmp := fun q => by
        refine Prod.ext (Units.ext ?_) (Units.ext ?_)
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.castAdd b i) (Fin.castAdd b j) = _
          rw [hι]
          rfl
        · refine Matrix.ext fun i j => ?_
          change (ι q).1.val (Fin.natAdd a i) (Fin.natAdd a j) = _
          rw [hι]
          rfl
      surj := fun z => ⟨⟨blockDiagonalGL a b z, blockDiagonalGL_mem_maximalParabolic z.1 z.2⟩, leviProjection_blockDiagonalGL _ z.1 z.2 rfl⟩
      add := fun n n' => by
        funext k
        simp only [Xof_mul, map_add, Pi.add_apply, Rat.cast_add]
      inj := fun n n' h => Xof_inj ((MatrixRationalCoordinates e).injective (funext fun k => Rat.cast_injective (α := ℝ) (congrFun h k)))
      cj := fun q n n' h => by
        have := UnipotentRadicalAssembly.adF_vec e ((piQ q).1, (piQ q).2.1) (Xof n)
        change (fun k => ((MatrixRationalCoordinates e (Xof n') k : ℚ) : ℝ)) =
          adF e ((piQ q).1, (piQ q).2.1) *ᵥ (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [this, Xof_conj q n n' h]
        rfl
      lat := fun g => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact lat_of e RationalSubgroupLattice.lvLat m ι hι g N N' hN hN' hO hh
      dense := fun g x hx => by
        obtain ⟨N, N', hN, hN', hh⟩ := hA1 a b m g hm
        exact dense_of m ι hι g N hN hS (fun Y => (hh Y).1) x hx
      act := fun n => by
        change W n.1.1 = UnipotentTranslation e (ArtinAllFieldsProofs.P3_11.lR l) (fun k => ((MatrixRationalCoordinates e (Xof n) k : ℚ) : ℝ))
        rw [hWR, ker_eq n, UnipotentTranslation]
        congr 1
        funext τ
        rw [map_unipotentBlock, Zy_Ph_eq_map]
      hom := Uy_add_eq_mul e (ArtinAllFieldsProofs.P3_11.lR l)
      eqv := fun x y => by
        change W (parabolicLeviSection x).1 * _ = UnipotentTranslation e (ArtinAllFieldsProofs.P3_11.lR l) (adF e (x.1, x.2.1) *ᵥ y) * W (parabolicLeviSection x).1
        rw [hWs]
        exact blkD_mul_Uy_eq_Uy_adF_mulVec_mul e (ArtinAllFieldsProofs.P3_11.lR l) (x.1, x.2.1) y
      pol := exists_mvPolynomial_eval_eq_Uy_entry e (ArtinAllFieldsProofs.P3_11.lR l) e₀ P hR }
  · intro x
    have hc : UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose =
        LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose) := by
      have h3 := cAd_eq e h2 (x.1⁻¹, x.2.1⁻¹)
      simp only [map_inv] at h3
      rw [h3, ← Matrix.transpose_map]
      exact (UnitaryBaseChange.Lam_map Complex.ofRealHom _).symm
    change Matrix.kroneckerMap (· * ·) (UnitaryBaseChange.Lam (complexifiedBlockAction (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) (embeddingPointsGL a x.1)⁻¹ (embeddingPointsGL b x.2.1)⁻¹).transpose)
        (ArtinAllFieldsProofs.P3_11.lR l fun τ => blockDiagonalGL a b (embeddingPointsGL a x.1 τ, embeddingPointsGL b x.2.1 τ)) =
      Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (adF e (x.1⁻¹, x.2.1⁻¹)).transpose)) (W (parabolicLeviSection x).1)
    rw [hWs, hc]
  · refine ⟨(LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inl _ _), e₁, P₁, hP₁, fun γ => ?_⟩
    change LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, embeddingPointsGL b 1) =
      LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a γ, 1)
    rw [map_one]
  · refine ⟨(LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2).comp (MonoidHom.inr _ _), e₂, P₂, hP₂, fun γ => ?_⟩
    change LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (embeddingPointsGL a 1, embeddingPointsGL b γ) =
      LeviExteriorRep (ArtinAllFieldsProofs.P3_11.lR l) (EmbeddingCoordinateInverse e V') (EmbeddingCoordinateMatrix e) h1 h2 (1, embeddingPointsGL b γ)
    rw [map_one]
  · exact ⟨EmbeddingCoordinateInverse e V', EmbeddingCoordinateMatrix e, h1, h2, fun y => rfl, fun x => rfl⟩

end ArtinAllFieldsLemmas.LeviStructureConstruction

theorem ArtinAllFieldsProofs.P3_11.leviStructureExists_holds : ArtinAllFieldsProofs.P3_11.LeviStructureExists := ArtinAllFieldsLemmas.LeviStructureConstruction.leviExplicitStructure_core

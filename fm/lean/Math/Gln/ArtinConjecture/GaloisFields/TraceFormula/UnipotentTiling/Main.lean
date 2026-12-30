import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentTiling.RationalMatrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentTiling
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces
open ArtinGaloisProofs.DiagonalConjugationMeasure

theorem main {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N r : ℕ) (D : Set (RamanujanSelberg.Ad k))
    (hD : IsAddFundamentalDomain (kA k) D g.μ) :
    ∃ T : UnipotentSlicePoints k N r → YCo k N r ≃ᵐ YCo k N r, (∀ γ c, yfull N r (T γ c) = gQ γ.1 * yfull N r c) ∧
      (∀ γ, MeasurePreserving (T γ) (νX g N r) (νX g N r)) ∧
      νX g N r = Measure.sum fun γ => (fundamentalBoxMeasure g N r D).map (T γ) := by
  haveI := g.hμ.1
  haveI : SigmaFinite g.μ := inferInstance
  haveI : Countable (kA k) :=
    Function.Surjective.countable (f := fun x : k => (⟨algebraMap k (RamanujanSelberg.Ad k) x, ⟨x, rfl⟩⟩ : kA k))
      (fun y => by obtain ⟨y, x, hx⟩ := y; exact ⟨x, Subtype.ext hx⟩)
  refine ⟨LeftMulCoordinateEquiv, fun γ c => ?_, fun γ => measurePreserving_sliceTranslation g (sh_Mk γ.2), ?_⟩
  · apply Units.ext
    rw [Units.val_mul, yfull_val, yfull_val, rationalPoint_val_eq_adelicOfRationalMatrix γ.2, TE_eq_Tm_Mk]
    exact yM_Tm_eq_mul (sh_Mk γ.2) c
  have hCE : MeasurePreserving (CoordinateFamilyEquiv k N r) (Measure.pi fun _ => g.μ) (νX g N r) :=
    measurePreserving_sumPiEquivProdPi (fun _ => g.μ)
  have hCED : MeasurePreserving (CoordinateFamilyEquiv k N r) (Measure.pi fun _ => g.μ.restrict D) (fundamentalBoxMeasure g N r D) :=
    measurePreserving_sumPiEquivProdPi (fun _ => g.μ.restrict D)
  set F : (UnipotentCoordinateIndex N r → kA k) → (UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k) → UnipotentCoordinateIndex N r → RamanujanSelberg.Ad k :=
    fun a b s => (MatrixOfRationalCoords a * yM N r (CoordinateFamilyEquiv k N r b)) (pos s).1 (pos s).2
  have hFm : ∀ a, Measurable (F a) := fun a => measurable_pi_iff.2 fun s => meas_entry (MatrixOfRationalCoords a) _ _
  have hCEF : ∀ a b, CoordinateFamilyEquiv k N r (F a b) = Tm (MatrixOfRationalCoords a) (CoordinateFamilyEquiv k N r b) := fun a b => CE_entries_eq_co _
  have ht := tile_rank g.μ hD rk F hFm (fun s a a' b b' h => by
    show (MatrixOfRationalCoords a * yM N r (CoordinateFamilyEquiv k N r b)) (pos s).1 (pos s).2 - b s - (a s : RamanujanSelberg.Ad k) =
      (MatrixOfRationalCoords a' * yM N r (CoordinateFamilyEquiv k N r b')) (pos s).1 (pos s).2 - b' s - (a' s : RamanujanSelberg.Ad k)
    rw [← yM_CE_apply_pos b s, ← yM_CE_apply_pos b' s, ← Ma_apply_pos a s, ← Ma_apply_pos a' s]
    refine dep (hasUnipotentSliceShape_sliceMatrix _) (hasUnipotentSliceShape_sliceMatrix _) _ _ _ _ (isCoordinatePosition_pos s).1 (fun l hl hlj => ?_)
      (fun l hl hlj => col_dep b b' s (fun t ht => (h t ht).2) l hl hlj)
    by_cases hp : IsCoordinatePosition N r (pos s).1 l
    · rw [yM_CE_apply_of_isP _ _ _ hp, yM_CE_apply_of_isP _ _ _ hp]
      refine congrArg Subtype.val (h _ ?_).1
      rw [rk_idx]
      have h1 : l.val < (pos s).2.val := hlj
      simp only [rk]
      have := (pos s).2.isLt
      omega
    · rw [yM_eq_zero_of_not_isP _ _ _ (ne_of_lt hl) hp, yM_eq_zero_of_not_isP _ _ _ (ne_of_lt hl) hp])
  calc νX g N r = (Measure.pi fun _ => g.μ).map (CoordinateFamilyEquiv k N r) := hCE.map_eq.symm
    _ = (Measure.sum fun a => (Measure.pi fun _ => g.μ.restrict D).map (F a)).map (CoordinateFamilyEquiv k N r) := by rw [ht]
    _ = Measure.sum fun a => ((Measure.pi fun _ => g.μ.restrict D).map (F a)).map (CoordinateFamilyEquiv k N r) :=
      Measure.map_sum (CoordinateFamilyEquiv k N r).measurable.aemeasurable
    _ = Measure.sum fun a => (fundamentalBoxMeasure g N r D).map (LeftMulCoordinateEquiv (Φ a)) := by
      congr 1
      funext a
      rw [← hCED.map_eq, Measure.map_map (CoordinateFamilyEquiv k N r).measurable (hFm a),
        Measure.map_map (LeftMulCoordinateEquiv (Φ a)).measurable (CoordinateFamilyEquiv k N r).measurable]
      refine congrArg (fun f => Measure.map f _) (funext fun b => ?_)
      simp only [Function.comp_apply, hCEF, TE_eq_Tm_Mk, Φ_spec]
    _ = Measure.sum fun γ => (fundamentalBoxMeasure g N r D).map (LeftMulCoordinateEquiv γ) :=
      Measure.sum_comp_equiv Φ (fun γ => (fundamentalBoxMeasure g N r D).map (LeftMulCoordinateEquiv γ))

end ArtinGaloisProofs.UnipotentTiling

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.yTile_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.UnfoldingBoxTiling := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces.UnfoldingBoxTiling
  intro k _ _ g N r _ _ D hD
  exact ArtinGaloisProofs.UnipotentTiling.main g N r D hD

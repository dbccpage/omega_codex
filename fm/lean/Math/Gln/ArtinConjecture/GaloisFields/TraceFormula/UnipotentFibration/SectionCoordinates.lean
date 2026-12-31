import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentFibration.ProductCoordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentBlockFibration
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs ArtinGaloisProofs.DiagonalConjugationMeasure
open ArtinGalois.AutomorphicHeckeAnalysis.IdentityOrbitIntegral ArtinGalois.AutomorphicHeckeAnalysis.UnfoldingTilingPieces

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

def ReindexedSectionCoords (g : GlobalChoices k) (N r : ℕ) (y : SectionCoordinates₂ g (N - 2 * r) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) :=
  (fun p => y.1.1 ((sg N r).symm p), y.2)

theorem id_main (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (he : IsCoord g (N - 2 * r) e) (x : (FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r)) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    yfull N r ((FibrationProductCoordinates g N r e).symm x) = iG N r x.1.1.1 * ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)) := by
  rw [Th_symm]
  have hp := coe_mem_adelicUnipotent g x.1.1
  have hub : ubA g N r (ReindexedSectionCoords g N r (x.1.2, x.2)) =
      yfull N r (fun p => (x.1.2.1 ((sg N r).symm p)).1, x.2) := rfl
  rw [hub, lmul hp]
  congr 1
  refine Prod.ext ?_ ?_
  · apply mid_inj
    rw [mid_middleEntries, mid_co hp]
    apply Subtype.ext
    show ((e x.1 : AdelicUpperUnipotent k (N - 2 * r)) : RamanujanSelberg.G k (N - 2 * r)) =
      (x.1.1 : RamanujanSelberg.G k (N - 2 * r)) * (mid N r (fun p => (x.1.2.1 ((sg N r).symm p)).1) : RamanujanSelberg.G k (N - 2 * r))
    rw [he x.1]
    congr 1
    show uH g (N - 2 * r) 0 x.1.2 = yfull (N - 2 * r) 0 (R N r _)
    have hR : R N r (fun p => (x.1.2.1 ((sg N r).symm p)).1) = ((fun q => (x.1.2.1 q).1), x.1.2.2) := by
      refine Prod.ext (funext fun q => ?_) (funext fun q => ((isEmpty_YF_zero _).false q).elim)
      show (x.1.2.1 ((sg N r).symm ((sg N r) q))).1 = (x.1.2.1 q).1
      rw [Equiv.symm_apply_apply]
    rw [hR]
    rfl
  · exact (Sh_co _ _ _).symm

theorem yfull_fibrationProductCoordinates (g : GlobalChoices k) (e : FixedAdelicUnipotent g (N - 2 * r) × SectionCoordinates₂ g (N - 2 * r) ≃ᵐ AdelicUpperUnipotent k (N - 2 * r))
    (he : IsCoord g (N - 2 * r) e) (c : YCo k N r) :
    yfull N r c = iG N r (FibrationProductCoordinates g N r e c).1.1.1 * ubA g N r (ReindexedSectionCoords g N r ((FibrationProductCoordinates g N r e c).1.2, (FibrationProductCoordinates g N r e c).2)) := by
  rw [← id_main g e he, MeasurableEquiv.symm_apply_apply]

theorem mem_unipotentSubgroup_of_mem_rational (g : GlobalChoices k) {m : ℕ} {x : RamanujanSelberg.G k m} (h : x ∈ FixedRationalUnipotent g m) : x ∈ FixedAdelicUnipotent g m :=
  Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (Subgroup.mem_inf.1 h).1).1, (Subgroup.mem_inf.1 h).2⟩

theorem middleInclusion_mem_adelicStabiliser (g : GlobalChoices k) (p : FixedAdelicUnipotent g (N - 2 * r)) : StA g N r (iG N r p.1) := by
  have hp := coe_mem_adelicUnipotent g p
  have ht := blockTriangular_and_diag_eq_one_of_unipotent hp
  have hfix : Matrix.GeneralLinearGroup.map g.c.toRingHom p.1 = p.1 := (Subgroup.mem_inf.1 p.2).2
  refine ⟨fun i j e h => ?_, fun i => ?_, fun i j h => ?_, fun i j => ?_⟩ <;> rw [middleInclusionGL_val] <;> simp only [iM, of_apply]
  · rw [dif_neg h, if_neg e]
  · split_ifs
    · exact ht.2 _
    · rfl
  · split_ifs with h1 h2
    · exact ht.1 (show (⟨j.val - r, by omega⟩ : Fin (N - 2 * r)) < ⟨i.val - r, by omega⟩ by
        show j.val - r < i.val - r; have : j.val < i.val := h; omega)
    · exact absurd h (by rw [h2]; exact lt_irrefl _)
    · rfl
  · split_ifs
    · exact congrArg (fun u : RamanujanSelberg.G k (N - 2 * r) => u.val _ _) hfix
    · exact map_one g.c
    · exact map_zero g.c

theorem fd_ae_unique {Γ α : Type*} [Group Γ] [MulAction Γ α] [MeasurableSpace α] [Countable Γ] {s : Set α}
    {μ : Measure α} (h : IsFundamentalDomain Γ s μ) : ∀ᵐ x ∂μ, ∃! γ : Γ, γ • x ∈ s := by
  have h2 : ∀ᵐ x ∂μ, ∀ γ γ' : Γ, γ ≠ γ' → ¬ (γ • x ∈ s ∧ γ' • x ∈ s) := by
    rw [ae_all_iff]; intro γ; rw [ae_all_iff]; intro γ'
    by_cases hgg : γ = γ'
    · exact Filter.Eventually.of_forall fun x hne => (hne hgg).elim
    · have h0 : μ (γ⁻¹ • s ∩ γ'⁻¹ • s) = 0 := h.aedisjoint (fun e => hgg (inv_injective e))
      have h1 : ∀ᵐ x ∂μ, x ∉ γ⁻¹ • s ∩ γ'⁻¹ • s := by
        rw [ae_iff]; simpa only [not_not, Set.setOf_mem_eq] using h0
      filter_upwards [h1] with x hx _ hxx
      apply hx
      exact ⟨Set.mem_smul_set_iff_inv_smul_mem.2 (by rw [inv_inv]; exact hxx.1),
        Set.mem_smul_set_iff_inv_smul_mem.2 (by rw [inv_inv]; exact hxx.2)⟩
  filter_upwards [h.ae_covers, h2] with x hx hx2
  obtain ⟨γ, hγ⟩ := hx
  exact ⟨γ, hγ, fun γ' hγ' => by by_contra hne; exact hx2 γ' γ hne ⟨hγ', hγ⟩⟩

end ArtinGaloisProofs.UnipotentBlockFibration

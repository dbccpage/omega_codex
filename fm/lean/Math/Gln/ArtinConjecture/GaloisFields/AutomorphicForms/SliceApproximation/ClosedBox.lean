import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.LeftInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem continuous_complexComponent₃ (w : InfinitePlace k) : Continuous (cI (N := r) w) := by
  refine continuous_matrix fun i j => ?_
  simp only [cI, Matrix.map_apply, NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  have h1 : Continuous fun a : RamanujanSelberg.G k r => (a.val i j : RamanujanSelberg.Ad k) := Units.continuous_val.matrix_elem i j
  have h2 : Continuous fun x : RamanujanSelberg.Ad k => x.1 w := (continuous_apply w).comp continuous_fst
  exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp (h2.comp h1)

theorem mnorm_cont : Continuous (ArtinGalois.KA.entrywiseNorm (N := r)) := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).norm

theorem base_cont : Continuous fun a : RamanujanSelberg.G k r => ∑ w : InfinitePlace k, (ArtinGalois.KA.entrywiseNorm (cI w a) + ArtinGalois.KA.entrywiseNorm (cI w a⁻¹)) :=
  continuous_finsetSum _ fun w _ => (mnorm_cont.comp (continuous_complexComponent₃ w)).add (mnorm_cont.comp ((continuous_complexComponent₃ w).comp continuous_inv))

theorem sliceArchWeight_meas (K : ℝ) : Measurable (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight (k := k) (r := r) K) := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceArchWeight
  exact Finset.measurable_prod _ fun w _ =>
    (((mnorm_cont.comp (continuous_complexComponent₃ w)).add (mnorm_cont.comp ((continuous_complexComponent₃ w).comp continuous_inv))).measurable).pow_const _

theorem cpt_entry_cont (w : RamanujanSelberg.Pl k) (i j : Fin r) : Continuous fun a : RamanujanSelberg.G k r => (cpt w a).val i j := by
  have h1 : Continuous fun a : RamanujanSelberg.G k r => (a.val i j : RamanujanSelberg.Ad k) := Units.continuous_val.matrix_elem i j
  have h2 : Continuous fun x : RamanujanSelberg.Ad k => x.2 := continuous_snd
  have h3 : Continuous fun y : FiniteAdeleRing (𝓞 k) k => y w := RestrictedProduct.continuous_eval w
  exact h3.comp (h2.comp h1)

theorem isClosed_valuation_le_one (w : RamanujanSelberg.Pl k) : IsClosed {x : w.adicCompletion k | Valued.v x ≤ 1} := by
  have := Valued.isClosed_valuationSubring (w.adicCompletion k)
  convert this using 1
  ext x; exact Iff.rfl

theorem sliceBoundedDenominatorSet_closed (R : ℕ) : IsClosed (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R) := by
  have e : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R = ⋂ (w : RamanujanSelberg.Pl k) (i : Fin r) (j : Fin r),
      ((fun a : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w a).val i j) ⁻¹' {x | Valued.v x ≤ 1} ∩
       (fun a : RamanujanSelberg.G k r => (R : w.adicCompletion k) * (cpt w a⁻¹).val i j) ⁻¹' {x | Valued.v x ≤ 1}) := by
    ext a; simp only [ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
  rw [e]
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · exact (isClosed_valuation_le_one w).preimage (continuous_const.mul (cpt_entry_cont w i j))
  · exact (isClosed_valuation_le_one w).preimage (continuous_const.mul ((cpt_entry_cont w i j).comp continuous_inv))

end ArtinGaloisProofs.SlicePoincareMembership

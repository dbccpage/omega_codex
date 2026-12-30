import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.KFiniteSmoothness.KFiniteMembership
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.KTypeSmoothness
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem mk_placeEmbedding (v : InfinitePlace D.K) : InfinitePlace.mk (ArtinGaloisProofs.CochainHeckeDifferential.phV D j v) = v := by
  unfold ArtinGaloisProofs.CochainHeckeDifferential.phV
  split_ifs
  · exact InfinitePlace.mk_embedding v
  · rw [ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_eq_conjugate, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

theorem phi_placeEmbedding (v : InfinitePlace D.K) : Phi D j (ArtinGaloisProofs.CochainHeckeDifferential.phV D j v) := by
  unfold ArtinGaloisProofs.CochainHeckeDifferential.phV
  split_ifs with h
  · exact h
  · have := ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j (cj D v.embedding)
    rw [ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_conjEmbedding₃] at this
    exact this.2 h

theorem e_ex_val {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (Y : RealLieAlgebraCoordinates D j) (w : AutomorphicRepresentationsGL.CP D.K) :
    (((e (ex D j Y)).1.2 w : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
      if Phi D j w.1.embedding then NormedSpace.exp (rl D j Y (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1))
      else (NormedSpace.exp (rl D j Y (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1))).map (starRingEnd ℂ) := by
  have h1 := coe_Bv_eq_ite D j he w (ex D j Y)
  have h2 : (InfinitePlaceComponent D j w.1 (ex D j Y) : Matrix (Fin D.N) (Fin D.N) ℂ) =
      NormedSpace.exp (rl D j Y (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1)) := by
    have := twistedComponent_eq_ite D j (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1) (ex D j Y)
    rw [if_pos (phi_placeEmbedding D j w.1), mk_placeEmbedding] at this
    rw [← this]; exact (ArtinGaloisProofs.GaloisConjugateCochains.ex_spec D j Y).2 _
  rw [h2] at h1
  split_ifs with hp
  · rw [if_pos hp] at h1; exact h1.symm
  · rw [if_neg hp] at h1; rw [h1]; ext a b; simp

theorem e_ex {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) (Y : RealLieAlgebraCoordinates D j) :
    e (ex D j Y) = jAll D.K D.N (fun w => (e (ex D j Y)).1.2 w) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) rfl) ?_
  · exact absurd (ArtinGaloisProofs.CochainHeckeDifferential.isComplex_all D j w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)
  · exact (he _).2.2.trans (ArtinGaloisProofs.CochainHeckeDifferential.ex_fin D j Y)

theorem smth_comp_of_jSm {e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N} (he : RamanujanSelberg.IsAdelicModelComparison e) {G : AutomorphicRepresentationsGL.GA D.K (Fin D.N) → ℂ} (hG : JSm G) :
    IsSmoothAtInfinity₂ D j (fun x => G (e x)) := by
  intro x
  obtain ⟨Φ, hΦ, hE⟩ := hG (e x)
  have key : (fun Y : RealLieAlgebraCoordinates D j => G (e (x * ex D j Y))) =
      Φ ∘ (fun Y w a b => (((e (ex D j Y)).1.2 w : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) a b) := by
    funext Y
    rw [map_mul, e_ex D j he Y, hE]; rfl
  show ContDiff ℝ _ (fun Y : RealLieAlgebraCoordinates D j => G (e (x * ex D j Y)))
  rw [key]
  refine hΦ.comp_contDiff ?_ (fun Y w => ?_)
  · refine contDiff_pi.2 fun w => contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [e_ex_val D j he]
    have hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun Y : RealLieAlgebraCoordinates D j => NormedSpace.exp (rl D j Y (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1)) a b) :=
      ((ArtinGaloisProofs.AutomorphicUntwisting.contDiff_entry (D := D) (ArtinGaloisProofs.CochainHeckeDifferential.phV D j w.1) a b).restrict_scalars ℝ).comp
        (ArtinGaloisProofs.AutomorphicUntwisting.rlC (D := D) j).contDiff
    split_ifs
    · exact hE
    · exact (Complex.conjCLE.toContinuousLinearMap.contDiff).comp hE
  · exact (Matrix.isUnits_det_units ((e (ex D j Y)).1.2 w)).ne_zero
end ArtinGaloisProofs.KTypeSmoothness

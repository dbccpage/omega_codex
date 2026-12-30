import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.SmallEmbeddings
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeWeightsAtInfinity
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam
open ArtinGalois.Fam.DescentLocalUnramified (hF0)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.PlaceEmbeddingCount (CompletionContinuousEmbedding restrictCompletionEmbedding)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem pt [NumberField ↥(D.kF ⊔ A.M)] {η : A.Wax →* (Ql B.p)ˣ} {k : (Qb →+* Ql B.p) → ℤ}
    (hk : ArtinGalois.Fam.HeckeValueAtP.KOk B D A η k) {s : (↥(D.kF ⊔ A.M) →+* ℂ) → ℤ}
    (hs : ∀ σ : Qb →+* Ql B.p, s (((B.iC : Ql B.p →+* ℂ).comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb)) = k σ)
    {j : WeightGroup D →* A.Wax} (χ : Arith D) (hj : A.IsWeightToAxisArtinMap j) (hμ : χ.μ = η.comp j)
    {w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)} (hsm : ArtinGalois.Fam.DescentLocalUnramified.Small A w') {τ : ↥(D.kF ⊔ A.M) →+* Ql B.p}
    (hτ : Ind τ w') :
    s ((B.iC : Ql B.p →+* ℂ).comp τ) =
      -((B.b : ℤ) * B.κ) - χ.m (τ.comp (IntermediateField.inclusion (hF0 D A)).toRingHom) := by
  obtain ⟨σ, hσ⟩ := exists_ext τ
  obtain ⟨P, hPm, -, hP⟩ := (PadicHodge.trans B.p).ind σ
  obtain ⟨P0, hP0, hP0v⟩ := hsm
  have hL := lies_of_ind hτ hσ hPm hP
  have hsame : LieOverSamePlace A.Gv P A.Pv := by
    have h1 : LieOverSamePlace (D.kF ⊔ A.M) P P0 := hL.2.trans hP0.2.symm
    have h2 := ArtinGaloisProofs.CharacterHodgeTateWeights.samePl_mono A.hGv.2 h1
    unfold LieOverSamePlace at h2 hP0v ⊢
    exact h2.trans hP0v
  have hE := eq_jp_of_small_embedding A hP hsame
  have h4 := hk.2.2.2 j χ hj hμ σ hE
  rw [if_pos ⟨P, hP, hsame⟩, A.least σ P hP hsame] at h4
  have e1 : ((B.iC : Ql B.p →+* ℂ).comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb) =
      (B.iC : Ql B.p →+* ℂ).comp τ := by
    rw [RingHom.comp_assoc, hσ]
  have e2 : σ.comp (algebraMap D.F Qb) = τ.comp (IntermediateField.inclusion (hF0 D A)).toRingHom := by
    rw [← hσ]
    rfl
  rw [← e1, hs σ, h4, e2]

theorem sum_eq {K K1 : Fld} [NumberField K] [NumberField K1] (w' : RamanujanSelberg.Pl K) (w : RamanujanSelberg.Pl K1)
    (e : LocalCorrespondence.Ext (lf w') (lf w)) (he : e.deg = 1) (G : (K →+* Ql B.p) → ℤ) (H : (K1 →+* Ql B.p) → ℤ)
    (hGH : ∀ σ : CompletionContinuousEmbedding K1 w B.p, G (restrictCompletionEmbedding (⟨σ.1.comp e.f, σ.2.comp e.cont⟩ : CompletionContinuousEmbedding K w' B.p)) = H (restrictCompletionEmbedding σ)) :
    ∑ᶠ τ : {τ : K →+* Ql B.p // Ind τ w'}, G τ.1 = ∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w}, H ι.1 := by
  letI : NontriviallyNormedField (w'.adicCompletion K) := Valued.toNontriviallyNormedField _ _
  have hb := comp_bij (p := B.p) e.f e.cont (by unfold LocalCorrespondence.Ext.deg at he; exact he)
  let E2 : CompletionContinuousEmbedding K1 w B.p ≃ CompletionContinuousEmbedding K w' B.p := Equiv.ofBijective _ hb
  calc ∑ᶠ τ : {τ : K →+* Ql B.p // Ind τ w'}, G τ.1
      = ∑ᶠ σ : CompletionContinuousEmbedding K w' B.p, G (contEmbeddingEquiv K w' σ).1 := (finsum_comp_equiv (contEmbeddingEquiv K w')).symm
    _ = ∑ᶠ σ : CompletionContinuousEmbedding K1 w B.p, G (contEmbeddingEquiv K w' (E2 σ)).1 := (finsum_comp_equiv E2).symm
    _ = ∑ᶠ σ : CompletionContinuousEmbedding K1 w B.p, H (contEmbeddingEquiv K1 w σ).1 := finsum_congr fun σ => hGH σ
    _ = ∑ᶠ ι : {ι : K1 →+* Ql B.p // Ind ι w}, H ι.1 := finsum_comp_equiv (contEmbeddingEquiv (p := B.p) K1 w) (f := fun ι => H ι.1)

end ArtinGaloisProofs.HeckeWeightsAtInfinity

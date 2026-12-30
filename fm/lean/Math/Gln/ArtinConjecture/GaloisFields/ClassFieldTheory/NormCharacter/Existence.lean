import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.ArchimedeanIdeles
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_norm
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.EL
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem emb_comp_real {w : InfinitePlace K} (hv : (w.comap (algebraMap F K)).IsReal) :
    w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding := by
  have e : w.comap (algebraMap F K) = InfinitePlace.mk (w.embedding.comp (algebraMap F K)) := by
    conv_lhs => rw [← w.mk_embedding]
    rfl
  rw [e] at hv ⊢
  exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hv)).symm

theorem embedding_comp_eq_or_eq_conjugate (w : InfinitePlace K) :
    w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding ∨
      w.embedding.comp (algebraMap F K) = AutomorphicRepresentationsGL.conjugation₂ (w.comap (algebraMap F K)).embedding := by
  have e : w.comap (algebraMap F K) = InfinitePlace.mk (w.embedding.comp (algebraMap F K)) := by
    conv_lhs => rw [← w.mk_embedding]
    rfl
  rw [e]
  rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk (w.embedding.comp (algebraMap F K))))
    with h | h
  · exact .inl h.symm
  · refine .inr ?_
    rw [← h]; ext; simp

theorem ideleNormHom_real_over_real (w : InfinitePlace K) (hw : w.IsReal) (hv : (w.comap (algebraMap F K)).IsReal) (x : ℝˣ) :
    ideleNormHom (F := F) (uI w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) x) =
      uI _ (InfinitePlace.Completion.ringEquivRealOfIsReal hv) x := by
  rw [ideleNormHom_apply, idele_comparison_real_place, AutomorphicRepresentationsGL.relativeIdeleNorm_realInclusion ⟨w, hw⟩ ⟨_, hv⟩ rfl, ← idele_comparison_real_place, ContinuousMulEquiv.symm_apply_apply]

theorem iC_eq_iE_embedding {E : Type} [Field E] [NumberField E] (w : InfinitePlace E) (hw : w.IsComplex) (z : ℂˣ) :
    AutomorphicRepresentationsGL.iC ⟨w, hw⟩ z = AutomorphicRepresentationsGL.iE w.embedding z := by
  rw [AutomorphicRepresentationsGL.iE, show w.embedding = (⟨w, hw⟩ : AutomorphicRepresentationsGL.CP E).1.embedding from rfl, AutomorphicRepresentationsGL.embeddingCases_complex]

theorem ideleNormHom_complex_over_real (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsReal) (z : ℂˣ) :
    ideleNormHom (F := F) (uI w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z) =
      uI _ (InfinitePlace.Completion.ringEquivRealOfIsReal hv) (Units.map Complex.normSq.toMonoidHom z) := by
  rw [ideleNormHom_apply, idele_comparison_complex_place, iC_eq_iE_embedding, AutomorphicRepresentationsGL.relativeIdeleNorm_embeddingInclusion, emb_comp_real hv, AutomorphicRepresentationsGL.iE,
    show (w.comap (algebraMap F K)).embedding = (⟨_, hv⟩ : AutomorphicRepresentationsGL.RP F).1.embedding from rfl, AutomorphicRepresentationsGL.embeddingCases_real, ← idele_comparison_real_place,
    ContinuousMulEquiv.symm_apply_apply]

theorem ideleNormHom_complex_over_complex (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsComplex) (z : ℂˣ) :
    ideleNormHom (F := F) (uI w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z) =
      uI _ (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
        (if w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding then z else AutomorphicRepresentationsGL.uC z) := by
  rw [ideleNormHom_apply, idele_comparison_complex_place, iC_eq_iE_embedding, AutomorphicRepresentationsGL.relativeIdeleNorm_embeddingInclusion]
  rcases embedding_comp_eq_or_eq_conjugate (F := F) w with h | h
  · rw [if_pos h, h, AutomorphicRepresentationsGL.iE, show (w.comap (algebraMap F K)).embedding = (⟨_, hv⟩ : AutomorphicRepresentationsGL.CP F).1.embedding from rfl,
      AutomorphicRepresentationsGL.embeddingCases_complex, ← idele_comparison_complex_place, ContinuousMulEquiv.symm_apply_apply]
  · have hne : ¬ w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding := by
      rw [h]; exact AutomorphicRepresentationsGL.embeddingConj_complex_ne ⟨_, hv⟩
    rw [if_neg hne, h, AutomorphicRepresentationsGL.iE, show (w.comap (algebraMap F K)).embedding = (⟨_, hv⟩ : AutomorphicRepresentationsGL.CP F).1.embedding from rfl,
      AutomorphicRepresentationsGL.embeddingCases_conj, ← idele_comparison_complex_place, ContinuousMulEquiv.symm_apply_apply]

def locR {E : Type} [Field E] [NumberField E] (χ : RamanujanSelberg.Form E) (w : InfinitePlace E) (hw : w.IsReal) (x : ℝˣ) : ℂ :=
  χ.φ (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) (RamanujanSelberg.blockScalarDiagonal χ.n x)) / χ.φ 1
def complexPlaceComponent₂ {E : Type} [Field E] [NumberField E] (χ : RamanujanSelberg.Form E) (w : InfinitePlace E) (hw : w.IsComplex) (z : ℂˣ) : ℂ :=
  χ.φ (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) (RamanujanSelberg.blockScalarDiagonal χ.n z)) / χ.φ 1

structure IsCharacterBaseChange (χ : RamanujanSelberg.Form F) (g : RamanujanSelberg.Form K) : Prop where
  n : g.n = 1
  sph : Sph g.φ
  fin : ∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K), w ∈ AutomorphicRepresentationsGL.placesOver₃ K v → ∀ y, loc g w y = loc χ v (Units.map (AutomorphicRepresentationsGL.nmL v w) y)
  re : ∀ (w : InfinitePlace K) (hw : w.IsReal) (hv : (w.comap (algebraMap F K)).IsReal) x,
    locR g w hw x = locR χ _ hv x
  co1 : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsReal) z,
    complexPlaceComponent₂ g w hw z = locR χ _ hv (Units.map Complex.normSq.toMonoidHom z)
  co2 : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (hv : (w.comap (algebraMap F K)).IsComplex) z,
    complexPlaceComponent₂ g w hw z = complexPlaceComponent₂ χ _ hv
      (if w.embedding.comp (algebraMap F K) = (w.comap (algebraMap F K)).embedding then z else AutomorphicRepresentationsGL.uC z)

theorem exists_baseChange_of_rank_one (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) : ∃ g : RamanujanSelberg.Form K, IsCharacterBaseChange χ g := by
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn
  subst hn
  obtain ⟨c, hc, hφ⟩ := (hk F).2 φ cu
  have h1 : φ 1 ≠ 0 := ArtinGaloisProofs.e_r1.rank_one_form_apply_one_ne_zero ⟨1, pos, φ, cu⟩ rfl
  have key : ∀ h, φ h / φ 1 = (c (Matrix.GeneralLinearGroup.det h) : ℂ) := fun h => by
    rw [hφ h, mul_div_cancel_left₀ _ h1]
  let c' : (RamanujanSelberg.Ad K)ˣ →* Circle := c.comp (ideleNormHom (F := F))
  have hc' : IsUnitaryHeckeCharacter₇ c' := ⟨hc.1.comp continuous_ideleNormHom, fun y => by
    show c (ideleNormHom _) = 1
    rw [ideleNormHom_principal, hc.2]⟩
  obtain ⟨cusp, sph⟩ := (hk K).1 c' hc'
  have key' : ∀ h : RamanujanSelberg.G K 1, (c' (Matrix.GeneralLinearGroup.det h) : ℂ) / (c' (Matrix.GeneralLinearGroup.det (1 : RamanujanSelberg.G K 1)) : ℂ) =
      (c (ideleNormHom (F := F) (Matrix.GeneralLinearGroup.det h)) : ℂ) := fun h => by
    rw [map_one, map_one, Circle.coe_one, div_one]; rfl
  refine ⟨⟨1, Nat.one_pos, fun g => (c' (Matrix.GeneralLinearGroup.det g) : ℂ), cusp⟩, rfl, sph, ?_, ?_, ?_, ?_⟩
  · intro v w hw y
    show (c' _ : ℂ) / (c' _ : ℂ) = φ _ / φ 1
    rw [key', key]
    exact congrArg (fun u => (c u : ℂ)) (ideleNormHom_finite_place hw y)
  · intro w hw hv x
    show (c' _ : ℂ) / (c' _ : ℂ) = φ _ / φ 1
    rw [key', key]
    exact congrArg (fun u => (c u : ℂ)) (ideleNormHom_real_over_real w hw hv x)
  · intro w hw hv z
    show (c' _ : ℂ) / (c' _ : ℂ) = φ _ / φ 1
    rw [key', key]
    exact congrArg (fun u => (c u : ℂ)) (ideleNormHom_complex_over_real w hw hv z)
  · intro w hw hv z
    show (c' _ : ℂ) / (c' _ : ℂ) = φ _ / φ 1
    rw [key', key]
    exact congrArg (fun u => (c u : ℂ)) (ideleNormHom_complex_over_complex w hw hv z)

end ArtinGaloisProofs.e_norm

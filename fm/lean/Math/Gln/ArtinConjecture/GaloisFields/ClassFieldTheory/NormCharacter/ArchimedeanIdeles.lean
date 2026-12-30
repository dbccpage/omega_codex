import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_norm
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def ideleNormHom : (RamanujanSelberg.Ad K)ˣ →* (RamanujanSelberg.Ad F)ˣ :=
  (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := F)).symm.toMulEquiv.toMonoidHom.comp
    ((AutomorphicRepresentationsGL.nmI F).comp (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (F := K)).toMulEquiv.toMonoidHom)

theorem ideleNormHom_apply (x : (RamanujanSelberg.Ad K)ˣ) : ideleNormHom (F := F) x = ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm (AutomorphicRepresentationsGL.nmI F (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ x)) := rfl

theorem continuous_ideleNormHom : Continuous (ideleNormHom (F := F) (K := K)) :=
  ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.symm.continuous.comp (AutomorphicRepresentationsGL.continuous_relativeIdeleNorm.comp ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.continuous)

theorem ideleNormHom_principal (a : Kˣ) : ideleNormHom (F := F) (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom a) =
    Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom (Units.map (Algebra.norm F : K →* F) a) := by
  rw [ideleNormHom_apply, ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat, AutomorphicRepresentationsGL.relativeIdeleNorm_principal, ← ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat, ContinuousMulEquiv.symm_apply_apply]

theorem idele_comparison_finite_place (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x := by
  have hv : ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) = _ := ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val _ x
  let p1 : RamanujanSelberg.Ad F →+* InfiniteAdeleRing F := RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  let p2 : RamanujanSelberg.Ad F →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
  have h1 : (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x)).1 = 1 := Units.ext (by
    show p1 ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) = 1
    rw [hv, map_add, map_one]
    exact add_zero _)
  refine Prod.ext ?_ (Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_))
  · show ArtinGaloisProofs.HeckeCharacterExtension₂.e3 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (ArtinGaloisProofs.HeckeCharacterOfForm.uF v x)).1 = 1
    rw [h1, map_one]
  · show p2 ((ArtinGaloisProofs.HeckeCharacterOfForm.uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) w = AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v 1 x.val)
    rw [hv, map_add, map_one]
    by_cases h : w = v
    · subst h
      rw [AutomorphicRepresentationsGL.ev_update_self]
      change (1 : w.adicCompletion F) + RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) w
        ((x : w.adicCompletion F) - 1) w = _
      rw [RestrictedProduct.single_eq_same]; ring
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]
      change (1 : w.adicCompletion F) + RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v
        ((x : v.adicCompletion F) - 1) w = 1
      rw [RestrictedProduct.single_eq_of_ne _ _ h, add_zero]

theorem ideleNormHom_finite_place {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (hw : w ∈ AutomorphicRepresentationsGL.placesOver₃ K v) (y : (w.adicCompletion K)ˣ) :
    ideleNormHom (F := F) (ArtinGaloisProofs.HeckeCharacterOfForm.uF w y) = ArtinGaloisProofs.HeckeCharacterOfForm.uF v (Units.map (AutomorphicRepresentationsGL.nmL v w) y) := by
  rw [ideleNormHom_apply, idele_comparison_finite_place, AutomorphicRepresentationsGL.relativeIdeleNorm_localInclusion hw, ← idele_comparison_finite_place, ContinuousMulEquiv.symm_apply_apply]


section inf
variable {E : Type} [Field E] [NumberField E]

def uI {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace E) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (RamanujanSelberg.Ad E)ˣ :=
  Matrix.GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w e (RamanujanSelberg.blockScalarDiagonal 1 x))

theorem infinite_place_idele_components {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace E) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w e x)).2 = 1 ∧ (((ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w e x)).1 w : (w.Completion)ˣ)) : w.Completion) =
      e.symm x ∧ ∀ w', w' ≠ w → (ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w e x)).1 w' : (w'.Completion)ˣ) = 1 := by
  have hv : (((uI w e x) : (RamanujanSelberg.Ad E)ˣ) : RamanujanSelberg.Ad E) = _ := ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val _ x
  let p1 : RamanujanSelberg.Ad E →+* InfiniteAdeleRing E := RingHom.fst (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)
  let p2 : RamanujanSelberg.Ad E →+* FiniteAdeleRing (𝓞 E) E := RingHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)
  refine ⟨Units.ext ?_, ?_, fun w' hw' => Units.ext ?_⟩
  · show p2 (((uI w e x) : (RamanujanSelberg.Ad E)ˣ) : RamanujanSelberg.Ad E) = 1
    rw [hv, map_add, map_one]
    exact add_zero _
  · show p1 (((uI w e x) : (RamanujanSelberg.Ad E)ˣ) : RamanujanSelberg.Ad E) w = _
    rw [hv, map_add, map_one]
    show (1 : w.Completion) + Pi.single (M := fun w : InfinitePlace E => w.Completion) w (e.symm ((x : 𝕜) - 1)) w = _
    rw [Pi.single_eq_same, map_sub, map_one]; ring
  · show p1 (((uI w e x) : (RamanujanSelberg.Ad E)ˣ) : RamanujanSelberg.Ad E) w' = 1
    rw [hv, map_add, map_one]
    show (1 : w'.Completion) + Pi.single (M := fun w : InfinitePlace E => w.Completion) w (e.symm ((x : 𝕜) - 1)) w' = _
    rw [Pi.single_eq_of_ne hw', add_zero]

theorem idele_comparison_real_place (w : InfinitePlace E) (hw : w.IsReal) (x : ℝˣ) :
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (uI w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) x) = AutomorphicRepresentationsGL.iR ⟨w, hw⟩ x := by
  obtain ⟨h1, h2, h3⟩ := infinite_place_idele_components w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) x
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) h1
  · show InfinitePlace.Completion.ringEquivRealOfIsReal w'.2
      ((ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) x)).1 w'.1 : _) : _) = _
    by_cases h : w' = ⟨w, hw⟩
    · subst h
      rw [h2]
      simp [AutomorphicRepresentationsGL.iR]
    · have hne : w'.1 ≠ w := fun e => h (Subtype.ext e)
      rw [h3 _ hne]
      simp [AutomorphicRepresentationsGL.iR, h]
  · show InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2
      ((ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w (InfinitePlace.Completion.ringEquivRealOfIsReal hw) x)).1 w'.1 : _) : _) = _
    have hne : w'.1 ≠ w := fun e => InfinitePlace.not_isReal_iff_isComplex.2 w'.2 (e ▸ hw)
    rw [h3 _ hne]
    simp [AutomorphicRepresentationsGL.iR]

theorem idele_comparison_complex_place (w : InfinitePlace E) (hw : w.IsComplex) (z : ℂˣ) :
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (uI w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z) = AutomorphicRepresentationsGL.iC ⟨w, hw⟩ z := by
  obtain ⟨h1, h2, h3⟩ := infinite_place_idele_components w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z
  refine Prod.ext (Prod.ext (funext fun w' => Units.ext ?_) (funext fun w' => Units.ext ?_)) h1
  · show InfinitePlace.Completion.ringEquivRealOfIsReal w'.2
      ((ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z)).1 w'.1 : _) : _) = _
    have hne : w'.1 ≠ w := fun e => InfinitePlace.not_isReal_iff_isComplex.2 hw (e ▸ w'.2)
    rw [h3 _ hne]
    simp [AutomorphicRepresentationsGL.iC]
  · show InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2
      ((ArtinGaloisProofs.HeckeCharacterExtension₂.e2 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 (uI w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) z)).1 w'.1 : _) : _) = _
    by_cases h : w' = ⟨w, hw⟩
    · subst h
      rw [h2]
      simp [AutomorphicRepresentationsGL.iC]
    · have hne : w'.1 ≠ w := fun e => h (Subtype.ext e)
      rw [h3 _ hne]
      simp [AutomorphicRepresentationsGL.iC, h]

end inf

end ArtinGaloisProofs.e_norm

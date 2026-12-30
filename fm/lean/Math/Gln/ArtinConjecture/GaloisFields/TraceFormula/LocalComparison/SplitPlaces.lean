import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Integrability
import Gln.ArtinConjecture.GaloisFields.Adeles.Characters.PlacesAbove
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

section glob
variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_eq (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) :
    (((g.Qs v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q v.1 := by
  have e1 : (((g.Qs v h).x.q : ℕ) : ℝ) = RamanujanSelberg.q (g.Qs v h).w := rfl
  rw [e1, (g.hs v h).1]

theorem unitriangular_eq_unitriangularOfEntries (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {n : ℕ}
    (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → (g.Qs v h).x.K) : (g.Qs v h).uT b = ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b := rfl

theorem ne_conj (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : (g.Qs v h).w ≠ conjOf (g.Qs v h).w :=
  ((ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.psiC_holds k g 0 v).1 h).1

def i1 (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := ⟨_, split_place_mem_placesAbove g v h⟩
def i2 (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v := ⟨_, conjOf_split_place_mem_placesAbove g v h⟩

theorem i12 (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) : i1 g v h ≠ i2 g v h := fun e =>
  ne_conj g v h (congrArg Subtype.val e)

theorem cases_T (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) (t : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    t = i1 g v h ∨ t = i2 g v h := by
  obtain ⟨t, ht⟩ := t
  have ht' := ht
  simp only [ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄, dif_pos h, Finset.mem_insert, Finset.mem_singleton] at ht'
  rcases ht' with e | e
  · left; exact Subtype.ext e
  · right; exact Subtype.ext e

variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)

theorem splitEmbed_apply_fst (a c : (g.Qs v h).x.G r) : splitPlacePoint g v h e a c (i1 g v h) = a := by
  have hne : (⟨_, split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) ≠ ⟨_, conjOf_split_place_mem_placesAbove g v h⟩ := i12 g v h
  unfold splitPlacePoint i1
  rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, mul_one]

theorem splitEmbed_apply_snd (a c : (g.Qs v h).x.G r) :
    splitPlacePoint g v h e a c (i2 g v h) = Matrix.GeneralLinearGroup.map e.symm.toRingHom c := by
  have hne : (⟨_, conjOf_split_place_mem_placesAbove g v h⟩ : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) ≠ ⟨_, split_place_mem_placesAbove g v h⟩ := (i12 g v h).symm
  unfold splitPlacePoint i2
  rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, one_mul]

theorem map_map_e (c : (g.Qs v h).x.G r) :
    Matrix.GeneralLinearGroup.map e.toRingHom (Matrix.GeneralLinearGroup.map e.symm.toRingHom c) = c := by
  ext i j; simp

theorem map_map_e' (c : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).G r) :
    Matrix.GeneralLinearGroup.map e.symm.toRingHom (Matrix.GeneralLinearGroup.map e.toRingHom c) = c := by
  ext i j; simp

theorem norm_det_symm (hiso : ∀ y, ‖e y‖ = ‖y‖) (c : (g.Qs v h).x.G r) :
    ‖(Matrix.GeneralLinearGroup.map e.symm.toRingHom c).val.det‖ = ‖c.val.det‖ := by
  have : (Matrix.GeneralLinearGroup.map e.symm.toRingHom c).val.det = e.symm c.val.det := by
    show (e.symm.toRingHom.mapMatrix c.val).det = _
    rw [← RingHom.map_det]; rfl
  rw [this, ← hiso (e.symm c.val.det), RingEquiv.apply_symm_apply]

theorem cont_map {K L : Type} [Field K] [Field L] [TopologicalSpace K] [TopologicalSpace L] (f : K →+* L)
    (hf : Continuous f) : Continuous (Matrix.GeneralLinearGroup.map (n := Fin r) f) :=
  Continuous.units_map _ (continuous_id.matrix_map hf)

end glob
end ArtinGaloisProofs.SplitLocalGlobalComparison

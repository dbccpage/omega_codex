import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem isSplitCompletionIso_unique {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e e' : (ptV k v).K ≃+* (ptV k' w).K}
    (he : IsSplitCompletionIso f v w e) (he' : IsSplitCompletionIso f v w e') : e = e' :=
  RingEquiv.ext fun x => RingHom.congr_fun (WeilDeligneTheory.F.Ex.uniq he he') x
theorem isSplitCompletionIso_comp {f : k →+* k'} {g : k' →+* k''} {u : AutomorphicTensorProduct.Pl k} {v : AutomorphicTensorProduct.Pl k'} {w : AutomorphicTensorProduct.Pl k''}
    {e : (ptV k u).K ≃+* (ptV k' v).K} {e' : (ptV k' v).K ≃+* (ptV k'' w).K} (he : IsSplitCompletionIso f u v e) (he' : IsSplitCompletionIso g v w e') :
    IsSplitCompletionIso (g.comp f) u w (e.trans e') := WeilDeligneTheory.F.Ex.comp he' he
theorem isSplitCompletionIso_symm {σ : k ≃+* k} {u v : AutomorphicTensorProduct.Pl k} {e : (ptV k u).K ≃+* (ptV k v).K} (he : IsSplitCompletionIso σ.toRingHom u v e) :
    IsSplitCompletionIso σ.symm.toRingHom v u e.symm := by
  refine ⟨(splE_aut he).symm.cont, fun a => ?_⟩
  show e.symm (algebraMap k (v.adicCompletion k) a) = algebraMap k (u.adicCompletion k) (σ.symm a)
  apply e.injective
  have h1 : e (algebraMap k (u.adicCompletion k) (σ.symm a)) = algebraMap k (v.adicCompletion k) (σ (σ.symm a)) :=
    he.2 (σ.symm a)
  exact (e.apply_symm_apply _).trans ((h1.trans (congrArg _ (σ.apply_symm_apply a))).symm)
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem characterCompNorm_comp_conj (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v)
    {e : (ptV k' w).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso σ.toRingHom w w e) (χ : Chr (ptV k v)) :
    (cN C.le w χ).comp (Units.map e.toRingHom.toMonoidHom) = cN C.le w χ := by
  let _ := (incl C.le).toAlgebra
  have hm : w ∈ AutomorphicRepresentationsGL.placesOver₃ k' v := mem_placesOver₆.2 hw
  obtain ⟨ι, hι⟩ := AutomorphicRepresentationsGL.exists_completion_hom_of_mem_plOv hm
  have cc : σ.toRingHom.comp (algebraMap k k') = algebraMap k k' := cyc_comp C
  have h2 : e.toRingHom.comp ι = ι := WeilDeligneTheory.F.Ex.uniq (by
    have := WeilDeligneTheory.F.Ex.comp he hι
    rwa [cc] at this) hι
  let _ : Algebra (AdelicSymplecticBasics.Fv k v) (AdelicSymplecticBasics.Fv k' w) := ι.toAlgebra
  let E : AdelicSymplecticBasics.Fv k' w ≃ₐ[AdelicSymplecticBasics.Fv k v] AdelicSymplecticBasics.Fv k' w :=
    AlgEquiv.ofRingEquiv (f := (e : AdelicSymplecticBasics.Fv k' w ≃+* AdelicSymplecticBasics.Fv k' w)) fun a => show e (ι a) = ι a from RingHom.congr_fun h2 a
  have hn : ∀ b, AutomorphicRepresentationsGL.nmL v w (e b) = AutomorphicRepresentationsGL.nmL v w b := fun b => by
    rw [AutomorphicRepresentationsGL.localNorm_eq hι]
    exact Algebra.norm_eq_of_algEquiv E b
  ext b
  simp only [MonoidHom.comp_apply, characterCompNorm_apply]
  congr 2
  exact Units.ext (hn b)
end BaseChangeAndInduction

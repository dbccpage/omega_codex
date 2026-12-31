import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.LinkedRepresentations.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def EmbeddingInducesPrime : Prop := ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] (g : 𝔾 p),
  ∃ P : Ideal DworkFamily.St.Zb, P.IsMaximal ∧ (p : DworkFamily.St.Zb) ∈ P ∧
    DworkFamily.St.Ind (C.B.j.comp (toAbsoluteGalois p g).toAlgHom.toRingHom) P ∧
    (∀ v : RamanujanSelberg.Pl k, IsPlaceInducedBy C k g v ↔ v.asIdeal = P.under (𝓞 k)) ∧
    DworkFamily.St.localGaloisSubgroup (C.B.j.comp (toAbsoluteGalois p g).toAlgHom.toRingHom) k P = localGaloisGroupAt C k g ∧
    ∀ (n : ℕ) (r : DworkFamily.St.Rep p n) (s : PadicAbsoluteGaloisGroup₂ p), DworkFamily.St.pullbackToLocalGalois (C.B.j.comp (toAbsoluteGalois p g).toAlgHom.toRingHom) r s = at' C r g s

theorem embeddingInducesPrime_holds : EmbeddingInducesPrime (p := p) := by
  intro C k _ g
  rw [ArtinAllFieldsProofs.EmbeddingDecompositionMap.j_comp]
  refine ⟨(C.B.toZ.inducedPlace (toAbsoluteGalois p g)).ideal, inferInstance,
    ((PadicHodge.trans p).ind (C.B.toZ.emb (toAbsoluteGalois p g))).choose_spec.2.1,
    C.B.toZ.ind_inducedPlace _, fun v => ?_, ?_, fun n r s => ?_⟩
  · refine Iff.trans (forall_congr' fun x => iff_congr .rfl ?_) Ideal.ext_iff.symm
    rw [Ideal.mem_comap]
    refine Iff.trans ?_ (C.B.toZ.ind_inducedPlace (toAbsoluteGalois p g) _).symm
    rw [← ArtinAllFieldsProofs.EmbeddingDecompositionMap.j_comp]
    rfl
  · ext s
    refine ArtinSoluble.Main.BoundaryDataConstruction.mem_locR_iff_loc_mem_galois.trans ?_
    rw [localGaloisGroupAt, C.B.fixingSubgroup_fld, ← ArtinAllFieldsProofs.EmbeddingDecompositionMap.toAbsoluteGalois_decomposition_base]
    rfl
  · show r (DworkFamily.St.res (C.B.toZ.emb (toAbsoluteGalois p g)) s) = r (toAbsoluteGalois p (C.B.dec g s))
    rw [ArtinSoluble.Main.BoundaryDataConstruction.res_eq, ArtinAllFieldsProofs.EmbeddingDecompositionMap.toAbsoluteGalois_decomposition_base]

end ArtinAllFieldsProofs.EligibleFormCount.Count

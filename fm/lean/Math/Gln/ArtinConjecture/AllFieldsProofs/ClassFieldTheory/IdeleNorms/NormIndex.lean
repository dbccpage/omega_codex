import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.NormIndexStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

open ArtinAllFieldsProofs.Z in
theorem ArtinAllFieldsProofs.Z.B.headNormIndex_holds : ArtinAllFieldsProofs.Z.B.HeadNormIndex := by
  unfold ArtinAllFieldsProofs.Z.B.HeadNormIndex
  intro hR hprof K _ _ K₁ _ _ _ hab hK S hS hu N hN
  have hopen := ArtinAllFieldsLemmas.KatzArtinFormalismAssembly.isOpen_range hR hprof K K₁ hab hK S hS hu N hN
  refine ⟨hopen, ?_⟩
  obtain ⟨rec, hsurj, hker, _⟩ := hR K K₁ hab hK S hS hu N hN
  obtain ⟨_, _, _⟩ := hprof K S
  have hcl : IsClosed (N.toMonoidHom.range : Set (Gal K S)) := Subgroup.isClosed_of_isOpen _ hopen
  have hker' : rec.ker = N.toMonoidHom.range := by
    ext g
    rw [MonoidHom.mem_ker, hker g, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
      hcl.closure_eq, SetLike.mem_coe]
  rw [← hker', Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective rec hsurj).toEquiv]
  have : IsGalois K K₁ := hab.1
  exact IsGalois.card_aut_eq_finrank K K₁

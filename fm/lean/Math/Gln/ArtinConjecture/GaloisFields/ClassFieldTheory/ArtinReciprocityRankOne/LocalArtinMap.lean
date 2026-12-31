import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.GlobalLocalStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8k_fwd
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)

theorem max_smul' {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  have : g • P = P.comap (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g⁻¹) := by
    ext x; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  rw [this]; infer_instance

theorem under_smul' {F : Fld} {P : Ideal Zb} {s : AbsGaloisRat} (hs : s ∈ Gal F) : (s • P).under (𝓞 F) = P.under (𝓞 F) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : s⁻¹ • (algebraMap (𝓞 F) Zb x) = algebraMap (𝓞 F) Zb x := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((Gal F).inv_mem hs) _ (x : F).2
  rw [this]

theorem locArt : LocalGlobalArtinCompatibility₂ := by
  intro K _ v ar _ har i hi
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl (LocalCorrespondence.lf v).K) := LocalCorrespondence.model_aux_statement_holds (LocalCorrespondence.lf v) (LocalCorrespondence.lf v) (RingEquiv.refl _) continuous_id
  obtain ⟨ι0, h0⟩ := LocalCorrespondence.dw4.1 (LocalCorrespondence.lf v) (WeilDeligneTheory.ptV K v) (RingEquiv.refl _) tp
  obtain ⟨s, hs⟩ := LocalCorrespondence.emb (LocalCorrespondence.lf v) i ι0
  have hsK : s ∈ Gal K := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    apply (ι0 : Qb →+* (LocalCorrespondence.lf v).Kb).injective
    rw [← hs]
    exact (hi ⟨x, hx⟩).trans (h0.alg ⟨x, hx⟩).symm
  have hP1 : (s⁻¹ • (WeilDeligneTheory.ptV K v).P).IsMaximal := max_smul' (WeilDeligneTheory.ptV K v).max s⁻¹
  have ho1 : (s⁻¹ • (WeilDeligneTheory.ptV K v).P).under (𝓞 K) = v.asIdeal :=
    (under_smul' ((Gal K).inv_mem hsK)).trans (WeilDeligneTheory.ptV K v).ov
  have pre : LocalCorrespondence.Pre (LocalCorrespondence.lf v) ⟨K, inferInstance, v, _, hP1, ho1⟩ (RingEquiv.refl _) i := by
    refine ⟨tp, fun a => hi a, fun z => ?_⟩
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, h0.ind, hs]
    rfl
  have ag := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact ar har (LocalCorrespondence.lf v) (pre.toModel₂ LocalCorrespondence.Fin0.dw3)
  refine ⟨_, hP1, ho1, fun w g _ himg => ?_⟩
  set M := pre.toModel₂ LocalCorrespondence.Fin0.dw3 with hM
  have eqθ : ((M.θ w : WeilDeligneTheory.WW K (s⁻¹ • (WeilDeligneTheory.ptV K v).P)) : AbsGaloisRat) = g := by
    apply AlgEquiv.ext; intro z
    apply (i : Qb →+* (LocalCorrespondence.lf v).Kb).injective
    exact (M.eq w z).trans (himg z).symm
  have hg : g ∈ WeilDeligneTheory.WW K (s⁻¹ • (WeilDeligneTheory.ptV K v).P) := eqθ ▸ (M.θ w).2
  refine ⟨hg, ?_⟩
  have e2 : M.θ w = ⟨g, hg⟩ := Subtype.ext eqθ
  rw [ag w, e2]
  rfl
end ArtinGaloisProofs.F8k_fwd

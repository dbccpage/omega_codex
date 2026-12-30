import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.ReciprocityStatements
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RankOneReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep Ql)

lemma gal_anti {k l : Fld} (h : k ≤ l) : Gal l ≤ Gal k := by
  intro g hg
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

lemma gal_sup (k l : Fld) : Gal (k ⊔ l) = Gal k ⊓ Gal l := IntermediateField.fixingSubgroup_sup

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D)

lemma omega_one₃ : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  rcases A.ωpm 1 with e | e
  · exact e
  · rw [e] at h; norm_num at h

lemma cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, omega_one₃, Int.cast_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma inv_mul_mul_mem_gal_of_mem {g h : AbsGaloisRat} (hg : g ∈ Gal D.F) (hh : h ∈ Gal A.Mt) : g⁻¹ * h * g ∈ Gal A.Mt := by
  obtain ⟨hF, hc, hw⟩ := (A.hMt h).1 hh
  have gi : g⁻¹ ∈ Gal D.F := inv_mem hg
  have gih : g⁻¹ * h ∈ Gal D.F := mul_mem gi hF
  have w1 : A.ω g⁻¹ * A.ω g = 1 := by rw [← A.ωmul _ gi _ hg, inv_mul_cancel, omega_one₃]
  have c1 : A.cc g⁻¹ + (A.ω g⁻¹ : ZMod B.p) * A.cc g = 0 := by
    rw [← A.cocyc _ gi _ hg, inv_mul_cancel, cc_one]
  refine (A.hMt _).2 ⟨mul_mem gih hg, ?_, ?_⟩
  · rw [A.cocyc _ gih _ hg, A.cocyc _ gi _ hF, A.ωmul _ gi _ hF, hc, hw]
    simpa using c1
  · rw [A.ωmul _ gih _ hg, A.ωmul _ gi _ hF, hw, mul_one, w1]

lemma gal_Mt_le_gal_M : Gal A.Mt ≤ Gal A.M := fun h hh => by
  obtain ⟨hF, hc, -⟩ := (A.hMt h).1 hh
  exact (A.hM h).2 ⟨hF, hc⟩

lemma kF_le_K : D.kF ≤ D.K := sup_le D.hEK D.hFK

lemma K_le_F : Gal D.K ≤ Gal D.F := gal_anti D.hFK

lemma t_mem (i : Fin B.p) : A.t i ∈ Gal D.K := A.cos.1 i

lemma conjugate_mem_gal_of_mem {f : AbsGaloisRat} (hf : f ∈ Gal A.TildeCompositumField) (i : Fin B.p) :
    (A.t i)⁻¹ * f * A.t i ∈ Gal A.TildeCompositumField := by
  have e : Gal A.TildeCompositumField = Gal D.K ⊓ Gal A.Mt := gal_sup _ _
  rw [e, Subgroup.mem_inf] at hf ⊢
  have ti := t_mem A i
  exact ⟨mul_mem (mul_mem (inv_mem ti) hf.1) ti, inv_mul_mul_mem_gal_of_mem A (K_le_F ti) hf.2⟩

lemma gal_Kt_le_gal_sup : Gal A.TildeCompositumField ≤ Gal (D.kF ⊔ A.M) := by
  intro g hg
  have e : Gal A.TildeCompositumField = Gal D.K ⊓ Gal A.Mt := gal_sup _ _
  rw [e, Subgroup.mem_inf] at hg
  rw [gal_sup, Subgroup.mem_inf]
  exact ⟨gal_anti (kF_le_K) hg.1, gal_Mt_le_gal_M A hg.2⟩

lemma c0_F : A.c0 ∈ Gal D.F := by
  have h : A.c0 ∈ Gal A.Mt := by
    rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => A.real A.c0 A.hc0 x hx
  exact ((A.hMt _).1 h).1

lemma c_not_E {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∉ Gal B.E := by
  intro hE
  obtain ⟨φ, hφ⟩ := hc
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff] at hE
  let ψ : B.E →+* ℂ := φ.comp (algebraMap B.E DworkFamily.St.Qb)
  have hr : NumberField.ComplexEmbedding.IsReal ψ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext x
    have h1 := hφ (x : DworkFamily.St.Qb)
    have h2 : c (x : DworkFamily.St.Qb) = x := hE x x.2
    rw [h2] at h1
    simpa [ψ, NumberField.ComplexEmbedding.conjugate_coe_eq] using h1.symm
  have hw : (NumberField.InfinitePlace.mk ψ).IsReal := NumberField.InfinitePlace.isReal_mk_iff.2 hr
  exact NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex _) hw

end ArtinGaloisProofs.RankOneReciprocity

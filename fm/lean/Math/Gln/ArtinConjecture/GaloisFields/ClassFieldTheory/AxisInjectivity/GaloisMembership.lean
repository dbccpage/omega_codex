import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalUnitInjectivity
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)
open LocalCorrespondence (lf)

theorem p_mem {B : Base} {D : Datum B} (A : F0 D) (v : D.P) : (B.p : 𝓞 D.F) ∈ v.1.asIdeal := by
  have hv := v.2
  simp only [Datum.P, A.usesPlaceSet, if_true, Set.mem_ofPred_eq] at hv
  obtain ⟨w, ⟨P, -, hPw, hPv⟩, -, ⟨Q, -, hQw, hQv⟩⟩ := hv
  have h0 := D.hvv
  rw [← hQv, Ideal.under_def, Ideal.mem_comap, map_natCast] at h0
  have h2 : ((B.p : ℕ) : 𝓞 D.kF) ∈ w.asIdeal := by
    rw [← hQw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h0
  rw [← hPw, Ideal.under_def, Ideal.mem_comap, map_natCast] at h2
  rw [← hPv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h2

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]

theorem gal_sup {k l : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ l) ↔ g ∈ Gal k ∧ g ∈ Gal l := by
  simp only [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

theorem gal_anti {k l : Fld} (h : k ≤ l) {g : AbsGaloisRat} (hg : g ∈ Gal l) : g ∈ Gal k :=
  mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

theorem rel_gal {B : Base} {D : Datum B} (A : F0 D) {v : RamanujanSelberg.Pl D.F} {i : Qb →+* (lf v).Kb}
    {σ : Qb →+* Ql B.p} {P : Ideal Zb} {u : (lf v).W} {g : AbsGaloisRat} (hO : RegularReciprocity.St.Over v i)
    (hS : RegularReciprocity.St.InduceSamePrime i σ P) (hI : RegularReciprocity.St.IsWeilGroupImage i u g) : g ∈ Gal (D.kF ⊔ A.M) := by
  have hF : g ∈ Gal D.F := by
    rw [mem_gal]
    intro a ha
    apply i.injective
    rw [hI a]
    have h2 := hO ⟨a, ha⟩
    simp only at h2
    rw [h2]
    exact u.1.1.commutes _
  obtain ⟨hmax, hp⟩ := RegularReciprocity.PadicHodgeComparison.ind_max (RegularReciprocity.PadicHodgeComparison.ctx B.p) hS.1
  have hdec : g ∈ DecompositionGroupAt P := by
    rw [DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff]
    ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hS.2, hS.2]
    have e : i ((g⁻¹ • z : Zb) : Qb) = u.1.1.symm (i z) := by
      have h3 := hI ((g⁻¹ • z : Zb) : Qb)
      have e2 : g ((g⁻¹ • z : Zb) : Qb) = (z : Qb) := by
        show g (g⁻¹ (z : Qb)) = z
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [e2] at h3
      rw [h3, AlgEquiv.symm_apply_apply]
    rw [e, ← spectralNorm_eq_of_equiv u.1.1.symm (i (z : Qb))]
  have h := A.spl P ⟨hmax, hp⟩ ⟨hdec, hF⟩
  rw [gal_sup] at h
  have hM := (A.hMt g).1 h.2
  exact gal_sup.2 ⟨gal_anti (sup_le D.hEK D.hFK) h.1, (A.hM g).2 ⟨hM.1, hM.2.1⟩⟩

end ArtinGaloisProofs.LocalUnitInjectivity

import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_one
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem finiteOrderPointIsAnchor_holds : ArtinGalois.Fam.F12_one.FiniteOrderPointIsAnchor := by
  intro _ hUp hFk B D c 𝔊 φ0 𝓕 χ x hμ hδ hev hna
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, -, -, hOH, -⟩ := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  have hSph : ArtinGalois.Aut.Sph φ0 := by
    obtain ⟨Hs, hSys, -⟩ := 𝓕.anc.2.2.2.2.1
    exact hSys.mono fun w ⟨a, ha, _⟩ => ⟨a, ha⟩
  have hnaA : NonAbS D.N (𝓕.toCmp.sys (x.comp (algebraMap 𝓕.A 𝓕.TT))) := by
    convert hna using 2 with w
    simp only [Cmp.sys, Cmp.H, FamilyThroughAnchor.FamilyHeckePolynomial, FamilyThroughAnchor.πT, Polynomial.map_map]
    rfl
  obtain ⟨hgood, ⟨φ, hAφ, -, hOld⟩, -⟩ := (hUp.f22 B D c H C h0 𝓕.ok.1 𝓕.ok.2 𝓕.χ0 φ0 𝓕.anc hSph hOH
    𝓕.toCmp hP).1 χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) hμ hδ hev hnaA
  exact ⟨φ, hAφ, ⟨⟨hgood, hμ, hev⟩, hOld.2, Filter.Eventually.of_forall fun _ => hAφ.1⟩⟩
end ArtinGaloisProofs.F12_one

import Gln.ArtinConjecture.GaloisFields.Families.PatchedEigenspace.EulerPolynomialEigenvalues
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.CongruenceFixedDimension
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section

theorem ArtinGalois.FamilyLevelPatching.mZero_holds : ArtinGalois.FamilyLevelPatching.FiniteOrderWeightsZero := by
  unfold ArtinGalois.FamilyLevelPatching.FiniteOrderWeightsZero
  intro J D χ h τ
  exact ArtinGaloisProofs.f7_71.m_zero χ h τ

theorem ArtinGalois.FamilyLevelPatching.existsNonBoundaryCycle_holds : ArtinGalois.FamilyLevelPatching.ExistsNonBoundaryCycle := by
  unfold ArtinGalois.FamilyLevelPatching.ExistsNonBoundaryCycle
  intro J B D c W0 C Λ n star Mx S T le odd m o Lv e hIn hLW hAv hB hok hSp hMx hLe hoff χ f φ π y hfa hpt hm0
  have hF53 : ArtinGalois.Fam.SpecializedCohomologyLowDegrees := hIn.2.2.2.2.2.2.2.2
  obtain ⟨hfin, -, hform, hev, -, hof, -⟩ := hfa
  have hsph : ArtinGalois.Aut.Sph φ := by
    obtain ⟨pos, cusp, odd', sph, k, inf, rfl⟩ := hof
    exact sph
  obtain ⟨d, hd0, hdU⟩ := ArtinGalois.Fam.formDim_holds J D hok.2 hok.1 n χ φ hform hsph
  have hdim := ((hF53 J D c W0 C hok.2 hok.1 hSp n χ f φ hfin hm0 hform.2.1 hform.1 hsph hev).1 hform).2 d hdU
  have hβpos : 0 < D.β := by
    unfold ArtinGalois.Fam.Datum.β
    have h7 := J.h7
    have hN : 0 < D.N * (D.N - 1) / 2 := by
      show 0 < J.p * (J.p - 1) / 2
      apply Nat.div_pos _ (by norm_num)
      have h6 : 6 ≤ J.p - 1 := by omega
      exact le_trans (by norm_num) (Nat.mul_le_mul h7 h6)
    exact Nat.mul_pos Fintype.card_pos hN
  have hdim' : C.dimH2 (f.comp (ArtinGalois.Fam.evN n)) (ArtinGalois.Z.deg D.K D.N) ≠ 0 := by
    rw [← ArtinGaloisProofs.FieldExtensionEigenCoefficients.beta_eq]
    omega
  have hpos : 0 < ArtinGalois.Z.deg D.K D.N := by
    rw [← ArtinGaloisProofs.FieldExtensionEigenCoefficients.beta_eq]
    exact hβpos
  obtain ⟨x, hx1, hx2, hx3⟩ := ArtinGaloisProofs.FieldExtensionEigenCoefficients.generalizedEigenclass_mem_boundaries_at_point C f e y hpt Lv.C hLe.2.2.2.1 _ hpos hdim'
  refine ⟨x, ⟨hx1, ?_⟩, hx2⟩
  intro v hv w hw j hj
  have hw' : w ∉ ArtinGalois.Z.auxiliaryObject₂ D.K S := ArtinGalois.GeneralizedEigenclassMatrices.plsOut D.K S m.finS.stable v w hv hw
  have hoffw := hoff v hv w hw
  have hoff' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
    rintro ⟨u, hu, hou⟩
    apply hoffw
    refine ⟨u, ?_, hou⟩
    rcases hu with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hjN : j ≤ D.N := by
    obtain ⟨pos, cusp, odd', sph, k, inf, rfl⟩ := hof
    exact hj
  obtain ⟨k, hk⟩ := hx3 (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))
  refine ⟨k, ?_⟩
  rw [RingHom.id_apply, hLe.2.2.2.2 w hw' j hjN]
  have hc := ArtinGaloisProofs.FieldExtensionEigenCoefficients.eig_coef hB hform hev hof hw hoff' hj
  erw [← hc]
  exact hk

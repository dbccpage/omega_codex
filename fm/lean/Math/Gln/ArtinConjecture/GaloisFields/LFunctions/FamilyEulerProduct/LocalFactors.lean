import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.FrobeniusRoots
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section loc
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem inverseLFactor_cast {x : LocalCorrespondence.LF} {n n' : ℕ} (h : n = n') (U : LocalCorrespondence.WD x n) (Φ : x.W) (s : ℂ) :
    (h ▸ U : LocalCorrespondence.WD x n').WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  subst h; rfl

theorem Linv_eq_prod_evm_roots_of_not_mem (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (g : RamanujanSelberg.Form k) (hg : ArtinGalois.Aut.Sph g.φ) (φf φg η : ArtinGalois.Par.Fam k)
    (hφf : ArtinGalois.Par.OfForm r f φf) (hφg : ArtinGalois.Par.OfForm r g φg) (hT : ArtinGalois.Par.IsTensorFamily₃ φf φg η)
    (w : RamanujanSelberg.Pl k) (tw : Multiset ℂ) (hsat : RamanujanSelberg.Sat w f.φ tw) (Φ : (LocalCorrespondence.lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    (η.fin w).WeilDeligneLFactorInv Φ s = (tw.map fun α => oneSubMulProd (ArtinGalois.PW.roots g w) (((LocalCorrespondence.lf w).q : ℂ) ^ (-s) * α)).prod := by
  have hNP : ArtinGalois.BaseChangeIntermediate.NearPar := hP.2.2.2.2.2.2.2.2.2.2.1
  have h1 := (hNP a ε r hL k f φf hφf).2.1 w tw hsat
  obtain ⟨d, hroots, hlinv⟩ := Linv_tensor_unramified_eq_prod_det (hT.1 w) h1.1 Φ s
  rw [hlinv]
  rw [h1.2 Φ hΦ] at hroots
  rw [hroots, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  exact detOn_roots hP hL g hg φg hφg w Φ hΦ _

end loc
section onS
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem isTensor_cast {x : LocalCorrespondence.LF} {n m l l' : ℕ} {V : LocalCorrespondence.WD x n} {V' : LocalCorrespondence.WD x m} (h : l = l') {U : LocalCorrespondence.WD x l}
    (hU : V.IsTensorProductWD V' U) : V.IsTensorProductWD V' (h ▸ U : LocalCorrespondence.WD x l') := by
  subst h; exact hU

theorem irr_cast {x : LocalCorrespondence.LF} {n n' : ℕ} (h : n = n') {V : LocalCorrespondence.WD x n} (hV : V.Irr) : (h ▸ V : LocalCorrespondence.WD x n').Irr := by
  subst h; exact hV

theorem parameter_irreducible_of_mem_S (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k)
    (hm : Tw.Member e t f) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (φf : ArtinGalois.Par.Fam k)
    (hφf : ArtinGalois.Par.OfForm r f φf) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.S) : (φf.fin w).Irr := by
  rcases Finset.mem_union.1 hw with hd | hfw
  · exact (deepLoc hP k Tw e t f hm w hd a ε r φf hL hφf).1
  · obtain ⟨-, σ, hσ, hSC⟩ := hm.2.2.2.2 w hfw
    have hirr : (r (LocalCorrespondence.lf w) f.n σ).Irr := (hL.2.2.sc (LocalCorrespondence.lf w) f.n σ f.pos).1 hSC
    obtain ⟨h, hpar⟩ := (hP.1.compF a ε r hL k f hm.1.2.2.1).2.2 φf hφf
    exact irr_iso ((hpar w _).1 ⟨σ, hσ, iso_refl' _⟩) (irr_cast h hirr)

theorem Linv_eq_one_of_mem_S (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k)
    (hm : Tw.Member e t f) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (φf φg η : ArtinGalois.Par.Fam k)
    (hφf : ArtinGalois.Par.OfForm r f φf) (hT : ArtinGalois.Par.IsTensorFamily₃ φf φg η) (hr : φg.n < φf.n) (w : RamanujanSelberg.Pl k) (hw : w ∈ Tw.S)
    (Φ : (LocalCorrespondence.lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) : (η.fin w).WeilDeligneLFactorInv Φ s = 1 := by
  have hIT : ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hten := hT.1 w
  have hl : η.n = φf.n * φg.n := hten.1
  have := hIT (LocalCorrespondence.lf w) φf.n φg.n (φf.fin w) (φg.fin w) (hl ▸ η.fin w) hr (parameter_irreducible_of_mem_S hP Tw e t f hm hL φf hφf w hw)
    (isTensor_cast hl hten) Φ s hΦ
  rwa [inverseLFactor_cast] at this
end onS

end ArtinGaloisProofs.TensorFunctionalEquation

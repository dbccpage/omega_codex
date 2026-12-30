import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.EpsilonUnramifiedFactor
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ComponentsIsomorphic
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.SatakeProduct
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyEpsilonFactor
open ArtinGalois.Par DworkFamily.St ArtinGalois.FieldTowers
open LocalCorrespondence (lf WD)

section one
variable {F : Type} [Field F] [NumberField F]

theorem par_dual {ψ ψ' φ δ : Fam F} (h1 : Dual ψ ψ') (h2 : Dual φ δ) (h3 : IsLocallyIsomorphicFamily ψ δ) (v : RamanujanSelberg.Pl F) :
    ArtinGaloisProofs.LocalParameterResInd.par (ψ'.fin v) = ArtinGaloisProofs.LocalParameterResInd.par (φ.fin v) := by
  obtain ⟨e1, d1, -⟩ := h1
  obtain ⟨e2, d2, -⟩ := h2
  obtain ⟨-, -, hp⟩ := ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 h3
  have a1 := (ArtinGaloisProofs.LocalParameterResInd.dual_iff _ _).1 (d1 v)
  have a2 := (ArtinGaloisProofs.LocalParameterResInd.dual_iff _ _).1 (ArtinGaloisProofs.LocalParameterResInd.dual_symm (d2 v))
  rw [ArtinGaloisProofs.LocalParameterResInd.cast_par] at a1 a2
  rw [a1, a2, hp v]

theorem par_comp (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {f : RamanujanSelberg.Form F} (hf : ArtinGalois.Aut.Sph f.φ) {φ : Fam F} (hφ : OfForm r f φ) {v : RamanujanSelberg.Pl F}
    {σ : LocalCorrespondence.Irr (lf v) f.n} (hl : ArtinGalois.Aut.Loc v f.φ σ) :
    ArtinGaloisProofs.LocalParameterResInd.par (φ.fin v) = ArtinGaloisProofs.LocalParameterResInd.par (r (lf v) f.n σ) := by
  obtain ⟨hn, hp⟩ := (hT.compF a ε r h F f hf).2.2 φ hφ
  have hi := (hp v _).1 ⟨σ, hl, (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).2 rfl⟩
  rw [← (ArtinGaloisProofs.LocalParameterResInd.iso_iff _ _).1 hi, ArtinGaloisProofs.LocalParameterResInd.cast_par]
end one

section two
variable {k : Fld} [NumberField k] [IsCMField k]

theorem finiteEpsilon_eq_finprod (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {f g : RamanujanSelberg.Form k} (hf : ArtinGalois.Aut.Sph f.φ) (hg : ArtinGalois.Aut.Sph g.φ) {φ ψ η : Fam k} (h1 : OfForm r f φ)
    (h2 : OfForm r g ψ) (h3 : IsTensorFamily₃ φ ψ η) {D : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (lf v)} {Φ : ∀ v : RamanujanSelberg.Pl k, (lf v).W}
    (hD : StdPsi D) (hΦ : IsGeometricFrobeniusFamily Φ) (s : ℂ) :
    ArtinGalois.AsaiFamilyMasses.epsF f g s = ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s := by
  have ex : ∃ e : ℂ → ℂ, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ ψ η D Φ, OfForm r f φ → OfForm r g ψ → IsTensorFamily₃ φ ψ η →
      StdPsi D → IsGeometricFrobeniusFamily Φ → ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = e s :=
    ⟨fun s => ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s, fun a' ε' r' h' φ' ψ' η' D' Φ' a1 a2 a3 a4 a5 s =>
      ArtinGaloisProofs.EpsilonGammaBounds.prod_indep hT.llc hT.comp h' h hf hg a1 a2 a3 h1 h2 h3 a4 hD a5 hΦ s⟩
  rw [ArtinGalois.AsaiFamilyMasses.epsF, dif_pos ex, ← ex.choose_spec a ε r h φ ψ η D Φ h1 h2 h3 hD hΦ]

variable {Tw : Tower2 k} {e : ℕ} {t0 t1 t2 : Tw.Dat} {f1 f2 : RamanujanSelberg.Form k} {φ1 φ2 : Fam k}
  {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem par_S (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (s1 : ArtinGalois.PW.SameFam Tw e t0 t1)
    (s2 : ArtinGalois.PW.SameFam Tw e t0 t2) (m1 : Tw.Member e t1 f1) (m2 : Tw.Member e t2 f2) (o1 : OfForm r f1 φ1)
    (o2 : OfForm r f2 φ2) {v : RamanujanSelberg.Pl k} (hv : v ∈ Tw.S) :
    ArtinGaloisProofs.LocalParameterResInd.par (φ1.fin v) = ArtinGaloisProofs.LocalParameterResInd.par (φ2.fin v) := by
  obtain ⟨g1, g2, h1, h2, n1, n2, -, hc⟩ := s1
  obtain ⟨g3, g4, h3, h4, n3, n4, -, hc'⟩ := s2
  obtain ⟨σ1, σ2, l1, l2, i12⟩ := hc v hv
  obtain ⟨σ3, σ4, l3, l4, i34⟩ := hc' v hv
  obtain ⟨τ1, k1⟩ := ArtinGaloisProofs.FamilyCount.comp_ex hT f1 (ArtinGaloisProofs.FamilyCount.member_sph m1) v
  obtain ⟨τ2, k2⟩ := ArtinGaloisProofs.FamilyCount.comp_ex hT f2 (ArtinGaloisProofs.FamilyCount.member_sph m2) v
  have e1 := ArtinGaloisProofs.FamilyCount.key_iso hT n1 n3 h1 h3 v σ1 σ3 l1 l3
  have e2 := ArtinGaloisProofs.FamilyCount.key_iso hT n2 m1 h2 (ArtinGaloisProofs.FamilyCount.member_n m1) v σ2 τ1 l2 k1
  have e3 := ArtinGaloisProofs.FamilyCount.key_iso hT n4 m2 h4 (ArtinGaloisProofs.FamilyCount.member_n m2) v σ4 τ2 l4 k2
  rw [par_comp hT h (ArtinGaloisProofs.FamilyCount.member_sph m1) o1 k1, par_comp hT h (ArtinGaloisProofs.FamilyCount.member_sph m2) o2 k2,
    ← r_cast_par r (ArtinGaloisProofs.FamilyCount.member_n m1) τ1, ← r_cast_par r (ArtinGaloisProofs.FamilyCount.member_n m2) τ2,
    ← par_irr h e2, ← par_irr h i12, par_irr h e1, par_irr h i34, par_irr h e3]

theorem unramified_and_det_eq_of_notMem_S (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (s1 : ArtinGalois.PW.SameFam Tw e t0 t1)
    (s2 : ArtinGalois.PW.SameFam Tw e t0 t2) (m1 : Tw.Member e t1 f1) (m2 : Tw.Member e t2 f2) (o1 : OfForm r f1 φ1)
    (o2 : OfForm r f2 φ2) {v : RamanujanSelberg.Pl k} (hv : v ∉ Tw.S) {Φ : (lf v).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (φ1.fin v).Unr ∧ (φ2.fin v).Unr ∧ ((φ1.fin v).ρ Φ).det = ((φ2.fin v).ρ Φ).det := by
  obtain ⟨u1, r1⟩ := (hNP a ε r h k f1 φ1 o1).2.1 v _ (m1.2.2.1 ⟨v, hv⟩)
  obtain ⟨u2, r2⟩ := (hNP a ε r h k f2 φ2 o2).2.1 v _ (m2.2.2.1 ⟨v, hv⟩)
  refine ⟨u1, u2, ?_⟩
  rw [Matrix.det_eq_prod_roots_charpoly, Matrix.det_eq_prod_roots_charpoly, r1 Φ hΦ, r2 Φ hΦ]
  have q1 := ArtinGaloisProofs.g1true.prod_sameFam Tw s1 v hv
  have q2 := ArtinGaloisProofs.g1true.prod_sameFam Tw s2 v hv
  simp only [ArtinGalois.PW.satAt, dif_pos hv] at q1 q2
  rw [← q1, q2]
end two

end ArtinGaloisProofs.FamilyEpsilonFactor

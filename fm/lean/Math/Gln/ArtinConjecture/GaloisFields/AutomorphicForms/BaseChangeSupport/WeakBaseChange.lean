import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.ToralSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.EulerFactors
open NumberField Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SphericalBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem galOver_of (h : k ≤ k') (hg : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; IsGalois k k') : GalOver k k' := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have H := SolubleTowers.ImaginaryQuadraticFields.galOver (F := k) (L := k') k'.val
  have e1 : k'.val.fieldRange = k' := IntermediateField.fieldRange_val k'
  have e2 : (k'.val.comp (algebraMap k k').toRatAlgHom).fieldRange = k := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [e1, e2] at H
  exact H

theorem cyc (h : k ≤ k') (hg : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; IsGalois k k')
    (hp : letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; (Module.finrank k k').Prime) :
    ∃ s σ η, CycExt k k' (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; Module.finrank k k') s σ η :=
  CMBaseChange.cyc_of h hp (galOver_of h hg) (BaseChangeAndInduction.Q.finrank_eq h).symm

theorem support_baseChange (hS : ArtinGalois.Fam.SplitSupp) {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (w : AutomorphicTensorProduct.Pl k') (A : Isob k) (A' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : AutomorphicTensorProduct.WBC C.le A A') :
    (BaseChangeAndInduction.PS (isobaricSupport A (und C.le w)) → BaseChangeAndInduction.IsLocalCharacterBaseChange C.le (isobaricSupport A (und C.le w)) (isobaricSupport A' w)) ∧
    ((∀ a ∈ isobaricSupport A' w, ∃ χ : BaseChangeAndInduction.Chr (ptV k (und C.le w)), Continuous χ ∧ a = BaseChangeAndInduction.ch (BaseChangeAndInduction.cN C.le w χ)) →
      BaseChangeAndInduction.PS (isobaricSupport A (und C.le w))) := by
  by_cases hw : BaseChangeAndInduction.ov C.le (und C.le w) = {w}
  · have H := (BaseChangeAndInduction.Main.locN k k' d s σ η C hd _ w hw).1 A A' uA uA' hW
    exact ⟨H.1, H.2.1⟩
  · exact hS k k' d s σ η C hd _ w rfl hw A A' uA uA' hW

theorem wbc {h : k ≤ k'} {n : ℕ} (hn : 0 < n) (φ1 : RamanujanSelberg.G k n → ℂ) (h1 : RamanujanSelberg.IsCuspForm φ1)
    (φ2 : RamanujanSelberg.G k' n → ℂ) (h2 : RamanujanSelberg.IsCuspForm φ2)
    (hw : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      ArtinGalois.Aut.WeakBC (ArtinGalois.Fam.mkF hn φ1 h1) ⟨1, fun _ => ArtinGalois.Fam.mkF hn φ2 h2, fun _ => 0⟩)
    (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hl : RamanujanSelberg.Link φ1 π) (p : AutomorphicRepresentationsGL.Cusp k' (Fin n)) (hl' : RamanujanSelberg.Link φ2 p) :
    AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf p hn} := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hs : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (und h w) φ1 a := BaseChangeAndInduction.eventually_placeUnder (h := h) hw.1
  filter_upwards [hs, hw.2.2.2] with w ⟨a, ha⟩ hS
  have hu : und h w = w.under (𝓞 k) := by
    rw [AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
  rw [hu] at ha
  obtain ⟨b, hb, he⟩ := hS a ha
  simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id', Fin.sum_univ_one] at he
  rw [ArtinGaloisProofs.l3b.isobaricSatake_singleton₇ hn φ2 p hl' w _ (hb 0), ← he, hu, ArtinGaloisProofs.l3b.isobaricSatake_singleton₇ hn φ1 π hl _ a ha, BaseChangeAndInduction.Q.fd_eq h w]

end ArtinGaloisProofs.SphericalBaseChange

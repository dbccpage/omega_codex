import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.HeckePolynomials
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.PointCompatibility
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
noncomputable section
namespace ArtinGaloisProofs.AnchorLifting
open ArtinGalois.ReciprocityTheoremAssembly

theorem nonAbS_map {B : ArtinGalois.Fam.Base} {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {H : RamanujanSelberg.Pl K → (DworkFamily.St.Ql B.p)[X]}
    (h : ArtinGalois.Fam.NonAbS n H) (s : DworkFamily.St.Ql B.p →+* DworkFamily.St.Ql B.p) (hs : ∀ z, ‖s z‖ = ‖z‖) :
    ArtinGalois.Fam.NonAbS n fun w => (H w).map s := by
  obtain ⟨w, α, hw, h1, h2⟩ := h
  refine ⟨w, fun m i => s (α m i), hw, ?_, ?_⟩
  · filter_upwards [h1] with m hm
    rw [hm, Polynomial.map_prod]
    simp [Polynomial.map_sub, Polynomial.map_mul]
  · intro ht
    apply h2
    have e : ∀ m, ArtinGalois.Fam.ProperSubsetEulerProduct (fun i => s (α m i)) = s (ArtinGalois.Fam.ProperSubsetEulerProduct (α m)) := by
      intro m
      simp [ArtinGalois.Fam.ProperSubsetEulerProduct, map_prod, map_sub]
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    simpa only [e, hs] using ht

variable [ArtinGalois.Fam.CanP]

theorem exists_anchor_of_finiteOrder_point (fi : FIn) {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (χ : ArtinGalois.Fam.Arith D) (x : 𝓕.TT →+* DworkFamily.St.Ql B.p)
    (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1) (hev : ArtinGalois.Fam.EvSr χ (x.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT)))
    (hNA : ArtinGalois.Fam.NonAbS D.N fun w => (𝓕.FamilyHeckePolynomial fun _ => w).map x) :
    ∃ φ, ArtinGalois.Fam.Anchor χ φ ∧ 𝓕.Appr χ x (fun _ => φ) := by
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨h21, -, -, hOH, -⟩ := (fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ0 𝓕
  have hsph : ArtinGalois.Aut.Sph φ0 := ArtinGaloisProofs.F8F_rec.sph_of_form 𝓕.hx0.1.1.1
  have hNA' : ArtinGalois.Fam.NonAbS D.N (𝓕.toCmp.sys (x.comp (algebraMap 𝓕.A 𝓕.TT))) := by
    have e : 𝓕.toCmp.sys (x.comp (algebraMap 𝓕.A 𝓕.TT)) = fun w => (𝓕.FamilyHeckePolynomial fun _ => w).map x := by
      funext w
      simp only [ArtinGalois.Fam.Cmp.sys, ArtinGalois.Fam.Cmp.H, ArtinGalois.Fam.FamilyThroughAnchor.FamilyHeckePolynomial, ArtinGalois.Fam.FamilyThroughAnchor.πT, Polynomial.map_map]
      rfl
    rw [e]; exact hNA
  obtain ⟨hgood, ⟨φ, hanc, -, hold⟩, -⟩ := (fi.up.f22 B D c H C h0 𝓕.ok.1 𝓕.ok.2 𝓕.χ0 φ0 𝓕.anc hsph hOH
    𝓕.toCmp h21).1 χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) hμ hδ hev hNA'
  exact ⟨φ, hanc, ⟨hgood, hμ, hev⟩, hold.2, Filter.Eventually.of_forall fun _ => hanc.1⟩

end ArtinGaloisProofs.AnchorLifting

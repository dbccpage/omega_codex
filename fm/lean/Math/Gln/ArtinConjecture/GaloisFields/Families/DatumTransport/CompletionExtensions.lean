import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueLift
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.rks_rho
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)

def ringOfIntegersInclusion {A A' : Fld} (h : A ≤ A') : 𝓞 A →+* 𝓞 A' :=
  NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

theorem algebraMap_ringOfIntegersInclusion {A A' : Fld} (h : A ≤ A') (x : 𝓞 A) :
    algebraMap (𝓞 A') Zb (ringOfIntegersInclusion h x) = algebraMap (𝓞 A) Zb x := RingOfIntegers.ext rfl

theorem ringOfIntegersInclusion_injective {A A' : Fld} (h : A ≤ A') : Function.Injective (ringOfIntegersInclusion h) := by
  intro x y hxy
  have := congrArg (fun z : 𝓞 A' => ((z : A') : Qb)) hxy
  exact RingOfIntegers.ext (Subtype.ext this)

theorem mem_under {A : Fld} (P : Ideal Zb) (x : 𝓞 A) : x ∈ P.under (𝓞 A) ↔ algebraMap (𝓞 A) Zb x ∈ P :=
  Ideal.mem_comap

theorem under_mono {A A' : Fld} (h : A ≤ A') {P Q : Ideal Zb}
    (hPQ : P.under (𝓞 A') = Q.under (𝓞 A')) : P.under (𝓞 A) = Q.under (𝓞 A) := by
  ext x
  rw [mem_under, mem_under, ← algebraMap_ringOfIntegersInclusion h x, ← mem_under, ← mem_under, hPQ]

theorem exists_place_under_eq_of_le {A A0 : Fld} (hA : A0 ≤ A) (P : Ideal Zb) (hP : P.IsMaximal) (v0 : RamanujanSelberg.Pl A0)
    (hv0 : P.under (𝓞 A0) = v0.asIdeal) : ∃ v : RamanujanSelberg.Pl A, P.under (𝓞 A) = v.asIdeal := by
  refine ⟨⟨P.under (𝓞 A), Ideal.IsPrime.under _ _, ?_⟩, rfl⟩
  intro hbot
  apply v0.ne_bot
  rw [← hv0, eq_bot_iff]
  intro x hx
  have h1 : ringOfIntegersInclusion hA x ∈ P.under (𝓞 A) := by
    rw [mem_under, algebraMap_ringOfIntegersInclusion]
    exact (mem_under P x).1 hx
  rw [hbot, Ideal.mem_bot] at h1
  rw [Ideal.mem_bot]
  exact ringOfIntegersInclusion_injective hA (by rw [h1, map_zero])

theorem gal_anti {A A' : Fld} (h : A ≤ A') : Gal A' ≤ Gal A := IntermediateField.fixingSubgroup_antitone h

theorem under_smul {A : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal A) (P : Ideal Zb) :
    (g • P).under (𝓞 A) = P.under (𝓞 A) := by
  ext x
  rw [mem_under, mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 A) Zb x = algebraMap (𝓞 A) Zb x := by
    apply RingOfIntegers.ext
    show g⁻¹ ((x : A) : Qb) = ((x : A) : Qb)
    exact ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (inv_mem hg) _ (x : A).2
  rw [this]

theorem exists_eventually_eq_const_ultrafilter {α : Type} [Finite α] (f : ℕ → α) : ∃ a, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, f n = a := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 hc).exists
  exact hn (f n) rfl

def extComp {x y z : LocalCorrespondence.LF} (e₁ : LocalCorrespondence.Ext x y) (e₂ : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e₂.f.comp e₁.f
  cont := e₂.cont.comp e₁.cont
  b := e₁.b.trans e₂.b
  comm a := by
    show e₂.b (e₁.b _) = _
    rw [e₁.comm, e₂.comm]
    rfl

theorem eOv_extComp₂ {A0 A1 A2 : Fld} [NumberField A0] [NumberField A1] [NumberField A2] (h01 : A0 ≤ A1)
    (h12 : A1 ≤ A2) (h02 : A0 ≤ A2) {v0 : RamanujanSelberg.Pl A0} {v1 : RamanujanSelberg.Pl A1} {v2 : RamanujanSelberg.Pl A2}
    (e₁ : LocalCorrespondence.Ext (LocalCorrespondence.lf v0) (LocalCorrespondence.lf v1)) (e₂ : LocalCorrespondence.Ext (LocalCorrespondence.lf v1) (LocalCorrespondence.lf v2))
    (h1 : ArtinGalois.Fam.EOv h01 e₁) (h2 : ArtinGalois.Fam.EOv h12 e₂) : ArtinGalois.Fam.EOv h02 (extComp e₁ e₂) := by
  intro a
  show e₂.f (e₁.f _) = _
  rw [h1 a, h2]
  rfl

theorem ext_exists {A0 A1 : Fld} [NumberField A0] [NumberField A1] (h : A0 ≤ A1) (v0 : RamanujanSelberg.Pl A0)
    (v1 : RamanujanSelberg.Pl A1) (P : Ideal Zb) (h0 : P.under (𝓞 A0) = v0.asIdeal) (h1 : P.under (𝓞 A1) = v1.asIdeal) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v0) (LocalCorrespondence.lf v1), ArtinGalois.Fam.EOv h e := by
  let _ : Algebra A0 A1 := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨e, he⟩ := (WeilDeligneDictionary.gExt A0 A1).1 v1
  have hv : v1.under (𝓞 A0) = v0 := by
    ext1
    rw [← h0]
    ext x
    rw [mem_under]
    show algebraMap (𝓞 A0) (𝓞 A1) x ∈ v1.asIdeal ↔ _
    rw [← h1, mem_under]
    rfl
  subst hv
  exact ⟨e, he⟩

theorem unif_comp {A0 A1 A2 : Fld} [NumberField A0] [NumberField A1] [NumberField A2] (h01 : A0 ≤ A1)
    (h12 : A1 ≤ A2) (h02 : A0 ≤ A2) {v0 : RamanujanSelberg.Pl A0} {v1 : RamanujanSelberg.Pl A1} {v2 : RamanujanSelberg.Pl A2}
    (u0 : (LocalCorrespondence.lf v0).K) (u1 : (LocalCorrespondence.lf v1).K) (u2 : (LocalCorrespondence.lf v2).K)
    (H01 : ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v0) (LocalCorrespondence.lf v1), ArtinGalois.Fam.EOv h01 e → e.f u0 = u1)
    (H02 : ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v0) (LocalCorrespondence.lf v2), ArtinGalois.Fam.EOv h02 e → e.f u0 = u2)
    (e₀ : LocalCorrespondence.Ext (LocalCorrespondence.lf v0) (LocalCorrespondence.lf v1)) (he₀ : ArtinGalois.Fam.EOv h01 e₀) :
    ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v1) (LocalCorrespondence.lf v2), ArtinGalois.Fam.EOv h12 e → e.f u1 = u2 := by
  intro e he
  rw [← H01 e₀ he₀]
  exact H02 (extComp e₀ e) (eOv_extComp₂ h01 h12 h02 e₀ e he₀ he)

end ArtinGaloisProofs.rks_rho

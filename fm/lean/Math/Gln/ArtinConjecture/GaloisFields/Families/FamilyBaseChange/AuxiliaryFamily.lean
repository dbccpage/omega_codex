import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.GeneratorIntegrality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFamilyExistence
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D D' : Datum B} {c : Coef B}

theorem oHas_baseChange_of_limOf [CanP] (hS' : WeightRingProperties) (hT : BaseChangeTowerProperties) (L : DatumLiesOver D D') (hS : ContainsBadPlacesAbove D D') {χ0 : Arith D} {χ' : Arith D'}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hold : IsOld χ0 φ0) (hO : ContainsEigenvalues c χ0 φ0) (hbc : IsCuspidalBaseChange₃ φ0 φ')
    {y : bT D c →+* Ql B.p} (hy : LimOf χ0 y fun _ => φ0) (hδ : χ'.δ = 1)
    (hμ : ∀ g : WeightGroup D', χ'.μ g = χ0.μ (L.ν (g, 1)).1) : ContainsEigenvalues c χ' φ' := by
  have hμO : ∀ g, (χ'.μ g : Ql B.p) ∈ Oof B c.Ep := fun g => by rw [hμ]; exact hO.2 _
  refine ⟨fun n f hf t => ?_, hμO⟩
  obtain ⟨-, -, hev, -⟩ := hS' B D' c
  obtain ⟨g, hg, -⟩ := (hev χ').1
  have hlev : χ'.Lev n := fun x => by rw [hδ, MonoidHom.one_apply]
  induction t using ArtinGaloisProofs.AnchorFamilyExistence.mk_ind with
  | hs s =>
    rw [show f (algebraMap _ _ s) = _ from ((hev χ').2 n hlev).2 g _ hg hf.1 s]
    exact weightPoint_mem_integers hδ hμO hg _
  | ha a b ha hb => rw [map_add]; exact add_mem ha hb
  | hm a x ha =>
    rw [map_mul]
    refine mul_mem ha ?_
    rcases x with ⟨w, j⟩ | w
    · exact (generators_mem_integers_baseChange hT L hS hold hO hbc hy f hf w).1 j
    · exact (generators_mem_integers_baseChange hT L hS hold hO hbc hy f hf w).2

end ArtinGaloisProofs.BaseChangeFamilyExistence

theorem ArtinGalois.Fam.F9_one.existsBaseChangeFamily_holds : ArtinGalois.Fam.F9_one.ExistsBaseChangeFamily := by
  unfold ArtinGalois.Fam.F9_one.ExistsBaseChangeFamily
  intro _ hU hI hS hFk hT _ B D c 𝔊 φ0 𝓕 D' L hS0 hok hgal φ0' χ' hbc _ _ hanc hμ 𝔊' hcan'
  obtain ⟨H, C, rfl, hC, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨H', C', rfl, hC', -⟩ := hU.spec B D' c 𝔊' hok hcan'
  obtain ⟨-, -, -, hoh, -⟩ := (hFk B D c H C 𝓕.can hC).2 φ0 𝓕
  exact (hFk B D' c H' C' hcan' hC').1 χ' φ0' hok hgal hanc
    (ArtinGaloisProofs.BaseChangeFamilyExistence.oHas_baseChange_of_limOf hS hT L hS0 𝓕.anc.2.1 hoh hbc 𝓕.hx0.1.2 hanc.2.2.2.1 hμ)
    fun w hw => ArtinGaloisProofs.BaseChangeFamilyExistence.integrality_of_baseChange hI hT L 𝓕 hbc w hw

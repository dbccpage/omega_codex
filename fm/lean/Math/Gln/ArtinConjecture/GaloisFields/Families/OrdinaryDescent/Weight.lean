import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightGroupNeighborhoods
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentOldform
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

theorem unr_off {D D' : Datum B} (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S)
    (hS : ∀ v, v ∈ S ↔ v ∈ D.S0 ∨ ∃ P, Lies P v ∧ ¬ Ine P ⊓ Gal D.F ≤ Gal D'.F) {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hsph : ArtinGalois.Aut.Sph φ)
    (hu : ∀ w : RamanujanSelberg.Pl D.K, (∀ P, Lies P w → Ine P ⊓ Gal D.F ≤ Gal D'.F) → ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ)
    (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑S : Set (RamanujanSelberg.Pl D.F)) w) : ArtinGalois.Aut.Unr w φ := by
  have hv : PlaceLiesAbove w (AutomorphicTensorProduct.und D.hFK w) := ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow D.hFK w
  have hvS : AutomorphicTensorProduct.und D.hFK w ∉ S := fun hm => hw ⟨_, Finset.mem_coe.2 hm, hv⟩
  obtain ⟨a, ψ, hψ, hne, hs⟩ := hu w (fun P hP => by
      by_contra hc
      exact hvS ((hS _).2 (Or.inr ⟨P, ArtinGaloisProofs.F8E_pol.lies_place_below D.hFK hP, hc⟩)))
    (fun ⟨v', hv', h'⟩ => hw ⟨v', Finset.mem_coe.2 (h (D.hS0 _ (ArtinGaloisProofs.NebentypusWeightPart.p_mem_of_P hv'))), h'⟩)
  exact ⟨hsph, ψ, hψ, hne, a, hs⟩

theorem emb_ext {K K' : Fld} (hK : K ≤ K') (e : K →+* ℂ) : ∃ e' : K' →+* ℂ, rs hK e' = e := by
  letI : Algebra K ℂ := e.toAlgebra
  let f : Qb →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (IntermediateField.val K').toRingHom, RingHom.ext fun x => ?_⟩
  exact f.commutes x

theorem hasWt {D D' : Datum B} (hT : BaseChangeTowerProperties) (hK : D.K ≤ D'.K) (hR : Reach D.K D'.K) {χ' : Arith D'}
    (hfin : IsOfFinOrder χ'.μ) {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hwt : HasWt (lamOf χ') φ')
    (hbc : IsCuspidalBaseChange₃ φ φ') : HasWt (basic D) φ := by
  haveI := ArtinGaloisProofs.F8T_form.tcK D
  have hm : ∀ τ, χ'.m τ = 0 := ArtinGaloisProofs.IsobaricFromComparison.m_eq_zero χ' hfin
  have hlam : lamOf χ' = basic D' := by
    simp only [lamOf, basic, hm, Nat.cast_zero, ite_self, add_zero]
  rw [hlam] at hwt
  have key : ∀ (e : D.K →+* ℂ) (τ : D.F →+* Ql B.p), D.Above (pe e) τ → HasEmbeddingParameter e φ (parOf (basic D) τ) := by
    intro e τ hA
    obtain ⟨e', he'⟩ := emb_ext hK e
    have hA' : D'.Above (pe e') (rs D'.hFK (pe e')) := by
      refine ⟨rfl, (RingHom.ext fun x => ?_).trans hA.2⟩
      rw [← he']
      rfl
    have hP : HasEmbeddingParameter e' φ' (parOf (basic D') (rs D'.hFK (pe e'))) := by
      intro w' hw'
      refine ⟨fun he => ?_, fun he => ?_⟩
      · exact (hwt w' hw' _).1 (he ▸ hA')
      · exact (hwt w' hw' _).2 (he ▸ hA')
    have := ((hT B D.K D'.K D.N (B.fp.out.pos) hR φ φ' hbc).2.1 hK e' (parOf (basic D') (rs D'.hFK (pe e')))).2 hP
    rw [he'] at this
    exact this
  intro w hw τ
  exact ⟨fun hA => (key _ τ hA w hw).1 rfl, fun hA => (key _ τ hA w hw).2 rfl⟩

end ArtinGaloisProofs.CyclicDescentOldform

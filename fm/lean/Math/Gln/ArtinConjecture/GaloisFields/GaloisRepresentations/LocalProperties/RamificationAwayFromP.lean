import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.FiniteInertiaImage
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.Reciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ResidueField
set_option autoImplicit false
open scoped NumberField Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}

theorem p_not_mem {F : Fld} [NumberField F] {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (hv : v.asIdeal = P.under (𝓞 F))
    (hp : (p : Zb) ∉ P) : (p : 𝓞 F) ∉ v.asIdeal := by
  rw [hv, Ideal.mem_comap, map_natCast]
  exact hp

theorem loc_off (hAD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence) (d4 : I4 d3) (v : RamanujanSelberg.Pl d2.k) (hp : (p : 𝓞 d2.k) ∉ v.asIdeal) :
    ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rc : LocalCorrespondence.Rec) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) d4.f.n), LocalCorrespondence.IsLocalLanglandsData a ε rc ∧
      ArtinGalois.Aut.Loc v d4.f.φ σ ∧ (rc _ _ σ).N = 0 ∧
      ∀ i, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP d3.ι d4.r i (rc _ _ σ) 0 := by
  haveI := d4.cm
  have hl := d4.linked
  obtain ⟨a, ε, rc, hL⟩ := hAD.1.2.2.1
  obtain ⟨σ, hσ⟩ := hAD.2.1 d2.k d4.f.n d4.f.φ v d4.f.cusp hl.pol.1
  refine ⟨a, ε, rc, σ, hL, hσ, (hl.nomon v).2 a ε rc hL σ hσ, fun i hi => ?_⟩
  exact (hl.bel.2.2.2 a ε rc hL v σ i hσ hi).1 hp

theorem finite_image_inertia_away_from_p (hAD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence) (d4 : I4 d3) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) :
    (d4.r '' (Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat)).Finite := by
  obtain ⟨v, hv⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal d2.k hP
  obtain ⟨a, ε, rc, σ, hL, hσ, hN, hWD⟩ := loc_off hAD d4 v (p_not_mem hv hp)
  exact finite_image_inertia hWD hN hP hv

theorem z_part (hAD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence) (hBA : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility) (d4 : I4 d3) :
    ∃ Z : Finset (Ideal Zb), ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
      (d4.r '' (Ine P ⊓ Gal d2.k : Subgroup AbsGaloisRat)).Finite ∧
      ((∀ P₀ ∈ Z, ¬ LieOverSamePlace d2.k P P₀) → RegularReciprocity.St.UnrAt d2.k P d4.r) := by
  haveI := d4.cm
  have hl := d4.linked
  have hs : ArtinGalois.Aut.Sph d4.f.φ := hl.pol.1
  have hS : {v : RamanujanSelberg.Pl d2.k | ¬ ∃ a, RamanujanSelberg.Sat v d4.f.φ a}.Finite := Filter.eventually_cofinite.1 hs
  have hQ : ∀ v : RamanujanSelberg.Pl d2.k, ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 d2.k) = v.asIdeal :=
    fun v => ArtinGaloisProofs.B3low.exists_max_over v
  choose Q hQm hQu using hQ
  refine ⟨hS.toFinset.image Q, fun P hP hp => ⟨finite_image_inertia_away_from_p hAD d4 hP hp, fun hZ => ?_⟩⟩
  obtain ⟨v, hv⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal d2.k hP
  by_cases ha : ∃ a, RamanujanSelberg.Sat v d4.f.φ a
  · obtain ⟨a, ha⟩ := ha
    exact ((hBA p d2.k d3.ι d4.f d4.r P v a hl.bel hP hv
      (ArtinGaloisProofs.B3low.satOf_of_sat hs d4.f.cusp ha)).1 hp).1
  · exfalso
    refine hZ (Q v) (Finset.mem_image.2 ⟨v, hS.mem_toFinset.2 ha, rfl⟩) ?_
    show P.under (𝓞 d2.k) = (Q v).under (𝓞 d2.k)
    rw [hQu v, hv]

end ArtinGaloisProofs.FormLocalProperties

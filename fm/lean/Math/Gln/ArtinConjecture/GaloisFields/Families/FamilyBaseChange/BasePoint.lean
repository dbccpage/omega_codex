import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Statements
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AnchorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => obtain ⟨e, he⟩ := h; exact ih.trans he.1

theorem span_eq_of_baseChange {K K' : Fld} [NumberField K] [NumberField K'] (hK : K ≤ K') {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    {ψ ψ' : RamanujanSelberg.G K' n → ℂ} (h : IsCuspidalBaseChange₃ φ ψ) (h' : IsCuspidalBaseChange₃ φ ψ') : ArtinGalois.Aut.SatakeSpan ψ = ArtinGalois.Aut.SatakeSpan ψ' := by
  obtain ⟨hc, hc1, hS, hS1, h1⟩ := h
  obtain ⟨-, hc2, -, hS2, h2⟩ := h'
  have e : ∀ᶠ u : RamanujanSelberg.Pl K' in cofinite, ∃ c, RamanujanSelberg.Sat u ψ c ∧ RamanujanSelberg.Sat u ψ' c := by
    filter_upwards [h1, h2, ArtinGaloisProofs.DescentsExistUnique.ev_up (K := K) (K' := K') hS] with u a1 a2 a3
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hK u
    obtain ⟨P, hP, hu, hw⟩ := hf.1
    obtain ⟨a, ha⟩ := a3 P _ ⟨hP, hu⟩ ⟨hP, hw⟩
    exact ⟨_, a1 _ f a hf ha, a2 _ f a hf ha⟩
  refine congrArg (Submodule.span ℂ) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨-, hx, hs⟩
    refine ⟨hS2, hx, ?_⟩
    filter_upwards [e, hs] with u ⟨c, c1, c2⟩ hu a ha
    rw [ArtinGaloisProofs.DescentRationality.sat_unique hc2.ne ha c2]
    exact hu c c1
  · rintro ⟨-, hx, hs⟩
    refine ⟨hS1, hx, ?_⟩
    filter_upwards [e, hs] with u ⟨c, c1, c2⟩ hu a ha
    rw [ArtinGaloisProofs.DescentRationality.sat_unique hc1.ne ha c1]
    exact hu c c2

variable {B : Base} {D : Datum B}

def forgetLevel {nn : Ideal (𝓞 D.F)} {hnn : nn ≠ ⊥} (χ : Arith (D.lv nn hnn)) : Arith D where
  μ := χ.μ
  δ := χ.δ
  cμ := χ.cμ
  cδ := χ.cδ
  fδ := χ.fδ
  χ := χ.χ
  fχ := χ.fχ
  m := χ.m
  m0 := χ.m0
  eq := χ.eq

theorem forgetLevel_form {nn : Ideal (𝓞 D.F)} {hnn : nn ≠ ⊥} {n : ℕ} {χ : Arith (D.lv nn hnn)}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) (hU : HasLevelFixedVector D φ) : IsForm n (forgetLevel χ) φ := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, hU, h6, h7⟩

theorem exists_anchor_baseChange [CanP] : Up → AutomorphicInputs → WeightRingProperties → BaseChangeTowerProperties → ToralBaseChangeIsForm →
  ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D') (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ),
    ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D.IsGal → D'.SatisfiesStandingConditions → D'.IsGal → Anchor χ0 φ0 →
    ∀ φ0' : RamanujanSelberg.G D'.K D'.N → ℂ, IsCuspidalBaseChange₃ φ0 φ0' → HasLevelFixedVector D' φ0' → (∀ w, ¬ D'.LiesAbovePlaceSet₂ D'.S0 w → ArtinGalois.Aut.Unr w φ0') →
      NonAb B φ0' → ∃ χ : Arith D', (∀ g : WeightGroup D', χ.μ g = χ0.μ (L.ν (g, 1)).1) ∧ Anchor χ φ0' := by
  intro _ _ hS _ hF B D D' L χ0 φ0 hS0 hD hG hD' hG' hA φ0' hBC hU _ hN
  obtain ⟨hInv, ⟨hf0, hfn⟩, hfin, hδ, -, hT⟩ := hA
  obtain ⟨nn, hnn, -, -, hev⟩ := hF B D D' L hS0 hD hD'
  obtain ⟨hev, hev0⟩ := eventually_sup.1 hev
  rw [eventually_pure] at hev0
  have hK := reach_le L.reach
  have key : ∀ n (χ' : Arith (D'.lv nn hnn)) (ψ : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ0 ψ →
      (∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ0.μ (L.ν g).1 * χ0.δ (L.ν g).2) →
      IsForm n χ' ψ → (∀ g : WeightGroup D', (forgetLevel χ').μ g = χ0.μ (L.ν (g, 1)).1) ∧ (forgetLevel χ').δ = 1 ∧
        IsForm n (forgetLevel χ') φ0' ∧ ArtinGalois.Aut.SatakeSpan ψ = ArtinGalois.Aut.SatakeSpan φ0' := by
    intro n χ' ψ hψ he hf
    have hsp := span_eq_of_baseChange hK hψ hBC
    refine ⟨fun g => ?_, ?_, forgetLevel_form (ArtinGaloisProofs.FamilyInductionBase.isForm_of_space_eq hψ.2.2.2.1 hψ.2.1 hBC.2.1 hsp hf) hU, hsp⟩
    · have h := he (g, 1)
      simp only [hδ, map_one, MonoidHom.one_apply, Units.val_one, mul_one] at h
      exact Units.ext h
    · refine MonoidHom.ext fun z => Units.ext ?_
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z
      have h := he (1, Multiplicative.ofAdd z)
      rw [L.νD, hδ] at h
      simp only [MonoidHom.one_apply, Units.val_one, map_one, mul_one] at h
      exact ((one_mul _).symm.trans (congrArg (· * _) (congrArg Units.val (map_one χ'.μ)).symm)).trans h
  obtain ⟨χ1, ψ, hψ, he, hf, hTψ, hI⟩ := hev0 χ0 φ0 φ0' hfin hf0 hT hBC
  obtain ⟨hμ, hδ', hform, hsp⟩ := key 0 χ1 ψ hψ he hf
  refine ⟨forgetLevel χ1, hμ, ?_, ⟨hform, ?_⟩, ?_, hδ', hN, ?_⟩
  · intro g hg
    filter_upwards [hI hG hG' hInv g hg] with w hw w' a hm ha
    exact ArtinGaloisProofs.FamilyInductionBase.satakeAt_of_space_eq hsp (hw w' a hm (ArtinGaloisProofs.FamilyInductionBase.satakeAt_of_space_eq hsp.symm ha))
  · filter_upwards [hev, hfn] with n hn hn0
    obtain ⟨χ', ψ', hψ', he', hf', -, -⟩ := hn χ0 φ0 φ0' hfin hn0 hT hBC
    obtain ⟨hμ', hδ'', hform', -⟩ := key n χ' ψ' hψ' he' hf'
    have : forgetLevel χ1 = forgetLevel χ' :=
      ArtinGaloisProofs.FamilyLevelIndependence.arith_ext hS _ _ (MonoidHom.ext fun g => (hμ g).trans (hμ' g).symm) (hδ'.trans hδ''.symm)
    rw [this]
    exact hform'
  · obtain ⟨k, hk, e⟩ := ArtinGaloisProofs.F8T_form.pt_pow hfin
    exact ArtinGaloisProofs.F8T_form.isOfFinOrder_monoidHom_of_pow_eq_one _ k hk fun g => by rw [hμ]; exact e _
  · intro w ar ε r hL V hV
    exact hTψ w ar ε r hL V (ArtinGaloisProofs.FamilyInductionBase.localParameter_of_space_eq hBC.2.1 hBC.2.2.2.1 hψ.2.2.2.1 hsp.symm hV)

end ArtinGaloisProofs.AnchorBaseChange

theorem ArtinGalois.Fam.F9_one.anchor_baseChange_holds : ArtinGalois.Fam.F9_one.AnchorBaseChangeIsAnchor := by
  unfold ArtinGalois.Fam.F9_one.AnchorBaseChangeIsAnchor
  exact @ArtinGaloisProofs.AnchorBaseChange.exists_anchor_baseChange

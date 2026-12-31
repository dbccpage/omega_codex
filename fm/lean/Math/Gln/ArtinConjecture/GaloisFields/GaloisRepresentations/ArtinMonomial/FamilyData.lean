import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.VirtualMonomialSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.CuspFormPairings
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.VirtualSums.MonomialRepresentations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.FiniteNormData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeFibres (HasPowerSaving)

variable {F L : Fld} [FiniteDimensional ℚ L] [NumberField F] {n : ℕ}

def IsBoundedArtinDatum (F : Fld) [NumberField F] {n : ℕ} (ρ : AbsGaloisRat → GL (Fin n) ℂ) (a : Dat F) : Prop :=
  HasPowerSaving a ∧ ∃ A, OfArtin F ρ A ∧ HasDat A a

theorem exists_artin_datum_bounded (hM : Main) (hO : OpsEx) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r)
    (hG : CharactersWithLocalConditions.GalOver F L) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) {A : Fam F}
    (hA : OfArtin F ρ A) : ∃ a, HasDat A a ∧ Bd (1 / 2) a ∧ IsBoundedArtinDatum F ρ a := by
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  obtain ⟨b, hb⟩ := ((hO a₀ ε r hL F F).1 A A).2.2.2.1
  let w := fun v m => (ArtinGaloisProofs.GaloisClosureInductionLayers.exists_deg hM.llc (lf (F := F) v) m).choose
  let a : Dat F := fun v m => (A.fin v).tr (w v m)
  have hd : HasDat A a := by
    filter_upwards [hb] with v hv x m hx hm
    rw [hv x m hx hm]
    exact (hv (w v m) m (ArtinGaloisProofs.GaloisClosureInductionLayers.exists_deg hM.llc (lf (F := F) v) m).choose_spec hm).symm
  have hbd : Bd (1 / 2) a := by
    refine ArtinGaloisProofs.AutomorphicInductionCharacters.bd_of_le (C := ∑ x : Gal F ⧸ lev F L, ‖chi ρ (x.out : AbsGaloisRat)‖) fun v m _ => ?_
    obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
    obtain ⟨g, hg, hgF⟩ := ArtinGaloisProofs.e_loc3.img_ex hi (w v m)
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (lev F L) ⟨g, hgF⟩
    have e : chi ρ (((⟨g, hgF⟩ : Gal F) : Gal F ⧸ lev F L).out : AbsGaloisRat) = chi ρ g := by
      rw [hl, Subgroup.coe_mul]
      exact (chi_cls ρ hρ hG h1).1 g hgF _ l.2
    show ‖(A.fin v).tr (w v m)‖ ≤ _
    rw [ofArtin_trace_eq hA hi hg, ← show chi ρ g = (ρ g).val.trace from rfl, ← e]
    exact Finset.single_le_sum (f := fun x : Gal F ⧸ lev F L => ‖chi ρ (x.out : AbsGaloisRat)‖) (fun x _ => norm_nonneg _) (Finset.mem_univ _)
  exact ⟨a, hd, hbd, ⟨1 / 2, by norm_num, hbd⟩, A, hA, hd⟩

theorem artin_datum_ae_eq_of_character_eq (hM : Main) {m : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {σ : AbsGaloisRat → GL (Fin m) ℂ} (h : ∀ g ∈ Gal F, chi ρ g = chi σ g)
    {a b : Dat F} (ha : IsBoundedArtinDatum F ρ a) (hb : IsBoundedArtinDatum F σ b) : EqAtAlmostAllPlaces a b := by
  obtain ⟨-, A, hA, hda⟩ := ha
  obtain ⟨-, B, hB, hdb⟩ := hb
  filter_upwards [hda, hdb] with v hv hv' k hk
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.GaloisClosureInductionLayers.exists_deg hM.llc (lf (F := F) v) k
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
  obtain ⟨g, hg, hgF⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
  rw [← hv w k hw hk, ← hv' w k hw hk, ofArtin_trace_eq hA hi hg, ofArtin_trace_eq hB hi hg]
  exact h g hgF

theorem character_eq_of_artin_datum_ae_eq (hG : CharactersWithLocalConditions.GalOver F L) {η η' : AbsGaloisRat → GL (Fin 1) ℂ} (h : ArtinRep F η) (h' : ArtinRep F η')
    (h1 : ∀ g ∈ Gal L, η g = 1) (h1' : ∀ g ∈ Gal L, η' g = 1) {a b : Dat F} (ha : IsBoundedArtinDatum F η a) (hb : IsBoundedArtinDatum F η' b)
    (he : EqAtAlmostAllPlaces a b) : ∀ g ∈ Gal F, chi η g = chi η' g := by
  intro γ hγ
  obtain ⟨-, A, hA, hda⟩ := ha
  obtain ⟨-, B, hB, hdb⟩ := hb
  obtain ⟨v, ⟨hv, hv', hev⟩, hd⟩ := dense L inferInstance hG _ (hda.and (hdb.and he)) γ⁻¹ (inv_mem hγ)
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
  obtain ⟨w, g, s, hg, hgF, hs, hw, hl⟩ := hd i hi
  have hdeg : LocalCorrespondence.LF.deg w⁻¹ = -((1 : ℕ) : ℤ) := by
    have : LocalCorrespondence.LF.deg w⁻¹ = -LocalCorrespondence.LF.deg w := rfl
    rw [this, hw]
    rfl
  have himg : RegularReciprocity.St.IsWeilGroupImage i w⁻¹ g⁻¹ := fun x => (w.1.1).injective (by
    rw [← hg (g⁻¹ x), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    exact (AlgEquiv.apply_symm_apply _ _).symm)
  have e : chi η g⁻¹ = chi η' g⁻¹ := by
    have e1 := hv w⁻¹ 1 hdeg one_pos
    have e2 := hv' w⁻¹ 1 hdeg one_pos
    rw [ofArtin_trace_eq hA hi himg] at e1
    rw [ofArtin_trace_eq hB hi himg] at e2
    exact e1.trans ((hev 1 one_pos).trans e2.symm)
  have key : ∀ σ : AbsGaloisRat → GL (Fin 1) ℂ, ArtinRep F σ → (∀ x ∈ Gal L, σ x = 1) → chi σ g⁻¹ = chi σ γ := by
    intro σ hσ hσ1
    have hk : s * γ⁻¹ * s⁻¹ ∈ Gal F := mul_mem (mul_mem hs (inv_mem hγ)) (inv_mem hs)
    have e0 : chi σ g = chi σ γ⁻¹ := by
      rw [show g = s * γ⁻¹ * s⁻¹ * ((s * γ⁻¹ * s⁻¹)⁻¹ * g) by group, (chi_cls σ hσ hG hσ1).1 _ hk _ hl,
        (chi_cls σ hσ hG hσ1).2 _ (inv_mem hγ) _ hs]
    rw [← (chi_unit hG hσ hσ1 hgF).1, e0, (chi_unit hG hσ hσ1 (inv_mem hγ)).1, inv_inv]
  rwa [key η h h1, key η' h' h1'] at e

theorem artin_datum_restrict (hO : OpsEx) (hK : OpsKeep) (hA : ArtinFamiliesStable) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r)
    {E : Fld} [NumberField E] (h : F ≤ E) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) {a : Dat F} (ha : IsBoundedArtinDatum F ρ a) :
    letI := ArtinGalois.Top.alg h
    IsBoundedArtinDatum E ρ (res E a) := by
  letI := ArtinGalois.Top.alg h
  obtain ⟨hg, A, hA', hd⟩ := ha
  obtain ⟨A', hR⟩ := ((hO a₀ ε r hL F E).1 A A).2.2.2.2
  exact ⟨ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_res hg, A', (hA F E h n ρ).1 A A' hρ hA' hR, ((hK a₀ ε r hL F E).2.1 A A' hR).2.2.2 _ hd⟩

theorem artin_mono {E : Fld} (h : F ≤ E) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) : ArtinRep E ρ :=
  ⟨fun a ha b hb => hρ.1 a (IntermediateField.fixingSubgroup_antitone h ha) b (IntermediateField.fixingSubgroup_antitone h hb),
    hρ.2.mono (IntermediateField.fixingSubgroup_antitone h)⟩

theorem artin_datum_of_rank_one_form (hM : Main) (hO : OpsEx) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r)
    {η : AbsGaloisRat → GL (Fin 1) ℂ} {χ : RamanujanSelberg.Form F} {c : Fam F} (hc : OfForm r χ c) (hA : OfArtin F η c) :
    IsBoundedArtinDatum F η (cuspFormDatum χ) ∧ HasDat c (cuspFormDatum χ) := by
  have hs : Sph χ.φ := ArtinGaloisProofs.GaloisClosureInductionLayers.ofForm_sph hc
  have hS : OfSum r (single χ) c := ((hO a₀ ε r hL F F).2.2.2.2.2 χ c).2 hc
  have hd := ((hM.comp a₀ ε r hL F (single χ) fun _ => hs).2 c hS).2.1
  rw [ArtinGaloisProofs.GaloisClosureInductionLayers.sumDatum_single_form] at hd
  exact ⟨⟨hM.lrs F χ hs, c, hA, hd⟩, hd⟩

end ArtinGaloisProofs.ArtinFiniteLevels
end

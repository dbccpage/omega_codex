import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open ArtinGalois.Data DworkFamily.St

noncomputable section
namespace ArtinGaloisProofs.b1_b21

theorem exists_tower_decomposition_conj_mem (hB : LemmaB1_1) (hA : CharactersWithLocalConditions.ExtensionWithPrescribedCompletions) (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld)
    (hT : ∀ l ∈ T, l.Prime) (hFs : FiniteDimensional ℚ Fs) (F0 : Fld) (hF0 : FiniteDimensional ℚ F0)
    (hTR : TotReal F0) (Z : Finset (Ideal Zb)) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ T, (l : Zb) ∉ P)
    (H : Ideal Zb → Subgroup AbsGaloisRat) (hH : ∀ P ∈ Z, H P ≤ DecompositionGroupAt P ⊓ Gal F0 ∧
      (∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ DecompositionGroupAt P ⊓ Gal F1 ≤ H P) ∧
      ∀ g ∈ DecompositionGroupAt P ⊓ Gal F0, ∀ h ∈ H P, g * h * g⁻¹ ∈ H P) :
    ∃ (m : ℕ) (t : ℕ → Fld), Tower p T T' Fs F0 m t ∧
      ∀ P ∈ Z, ∀ σ ∈ Gal F0, ∀ g ∈ DecompositionGroupAt (σ • P) ⊓ Gal (t m), σ⁻¹ * g * σ ∈ H P := by
  have : NumberField F0 := CharactersWithLocalConditions.nf F0
  let pr : Ideal Zb → ℕ := fun P => if h : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P then Classical.choose h else 0
  have hpr : ∀ P ∈ Z, (pr P).Prime ∧ ((pr P : ℕ) : Zb) ∈ P := fun P hP => by
    have := (hZ P hP).1
    have hex : ∃ q : ℕ, q.Prime ∧ (q : Zb) ∈ P := CharactersWithLocalConditions.exists_prime_under P
    have e : pr P = Classical.choose hex := dif_pos hex
    rw [e]; exact Classical.choose_spec hex
  let Q0 := Z.image pr
  have hQ0 : ∀ q ∈ Q0, q.Prime := fun q hq => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq; exact (hpr P hP).1
  have hQT : ∀ q ∈ Q0, q ∉ T := fun q hq hqT => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq; exact (hZ P hP).2 _ hqT (hpr P hP).2
  let F1c : Ideal Zb → Fld := fun P => if h : P ∈ Z then Classical.choose (hH P h).2.1 else ⊥
  have hF1c : ∀ P, FiniteDimensional ℚ (F1c P) := fun P => by
    by_cases h : P ∈ Z
    · have e : F1c P = Classical.choose (hH P h).2.1 := dif_pos h
      rw [e]; exact (Classical.choose_spec (hH P h).2.1).1
    · have e : F1c P = ⊥ := dif_neg h
      rw [e]; infer_instance
  have hdecInfGalLe : ∀ P ∈ Z, DecompositionGroupAt P ⊓ Gal (F1c P) ≤ H P := fun P h => by
    have e : F1c P = Classical.choose (hH P h).2.1 := dif_pos h
    rw [e]; exact (Classical.choose_spec (hH P h).2.1).2
  let M0 : Fld := F0 ⊔ ⨆ P ∈ Z, F1c P
  have : FiniteDimensional ℚ M0 := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨M, hMfd, hM0M, hMn⟩ := CharactersWithLocalConditions.exists_normal M0
  have hGM : ∀ P ∈ Z, Gal M ≤ Gal (F1c P) := fun P h g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx =>
    CharactersWithLocalConditions.mem_Gal.1 hg x (hM0M (le_sup_right.trans' (le_iSup₂ (f := fun P _ => F1c P) P h) hx))
  have hlocM : ∀ P ∈ Z, DecompositionGroupAt P ⊓ Gal M ≤ H P := fun P h g hg => hdecInfGalLe P h ⟨hg.1, hGM P h hg.2⟩
  have hF0M : F0 ≤ M := le_sup_left.trans hM0M
  obtain ⟨S, hS⟩ := CharactersWithLocalConditions.exists_places F0 Q0 hQ0
  obtain ⟨E, hsol, -, hEloc⟩ := hA F0 (totReal_iff' F0 hTR) S (fun _ => M) (fun _ _ =>
    ⟨hMfd, hF0M, fun g _ h hh => hMn g h hh⟩)
  obtain ⟨hF0E, hEfd, hN, hsolv⟩ := hsol
  have hEF : Gal E ≤ Gal F0 := fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (hF0E hx)
  have hEn : ∀ τ ∈ Gal F0, ∀ g ∈ Gal E, τ * g * τ⁻¹ ∈ Gal E := fun τ hτ g hg => by
    have := hN.conj_mem ⟨g, hEF hg⟩ (by rw [Subgroup.mem_subgroupOf]; exact hg) ⟨τ, hτ⟩
    rw [Subgroup.mem_subgroupOf] at this
    exact this
  obtain ⟨k, hk⟩ := @ser_term F0 E hEF hN hsolv
  obtain ⟨m, u, hu, hlay⟩ := all_layers hB p T T' Fs hT hFs F0 hF0 hTR Q0 hQ0 hQT E hEfd hEF hEn k
  refine ⟨m, u, ⟨hu.1, hu.2⟩, fun P0 hP0 σ hσ g hg => ?_⟩
  have := (hZ P0 hP0).1
  have hmax : (σ • P0).IsMaximal := smul_max σ P0
  have hq : ((pr P0 : ℕ) : Zb) ∈ σ • P0 := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hs : σ⁻¹ • ((pr P0 : ℕ) : Zb) = ((pr P0 : ℕ) : Zb) := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb σ⁻¹) _
    rw [hs]; exact (hpr P0 hP0).2
  have hgE : g ∈ Gal E := hk (hlay (σ • P0) hmax ⟨pr P0, Finset.mem_image_of_mem _ hP0, hq⟩ hg)
  have h1 : σ⁻¹ * g * σ ∈ DecompositionGroupAt P0 := (dec_conj g).1 hg.1
  have h2 : σ⁻¹ * g * σ ∈ Gal E := by
    have := hEn σ⁻¹ ((Gal F0).inv_mem hσ) g hgE
    simpa using this
  have hv : CharactersWithLocalConditions.placeUnderMaximalIdeal₃ F0 P0 ∈ S := (hS _).2 ⟨pr P0, Finset.mem_image_of_mem _ hP0,
    (CharactersWithLocalConditions.nat_mem_under F0 P0 _).2 (hpr P0 hP0).2⟩
  have e := hEloc _ hv P0 this rfl
  have h3 : σ⁻¹ * g * σ ∈ CharactersWithLocalConditions.Dec P0 ⊓ CharactersWithLocalConditions.Gal M := by
    rw [← e]; exact ⟨h1, h2⟩
  exact hlocM P0 hP0 h3

end ArtinGaloisProofs.b1_b21

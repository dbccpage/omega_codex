import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeEigenDecomposition.ElementarySymmetric
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFiniteDecomposition
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)}

def restr (Sg : Finset (RamanujanSelberg.Pl k)) (s : RamanujanSelberg.Pl k → Multiset ℂ) : {w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ := fun w => s w.1

theorem factor (Λ : Finset (RamanujanSelberg.Pl k → Multiset ℂ)) (hc : ∀ s ∈ Λ, ∀ w ∉ Sg, (s w).card = N)
    {ρ ρ' : {w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ} (hρ : ρ ∈ Λ.image (restr Sg)) (hρ' : ρ' ∈ Λ.image (restr Sg))
    (hne : ρ ≠ ρ') : ∃ B b, InHeckeTranslationAlgebra (N := N) Sg B b ∧
      ∀ s ∈ Λ, (restr Sg s = ρ → b s = 1) ∧ (restr Sg s = ρ' → b s = 0) := by
  obtain ⟨s1, hs1, rfl⟩ := Finset.mem_image.1 hρ
  obtain ⟨s2, hs2, rfl⟩ := Finset.mem_image.1 hρ'
  obtain ⟨⟨w, hw⟩, hwne⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi, hie⟩ := esymm_sep (hc s1 hs1 w hw) (hc s2 hs2 w hw) hwne
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds k N w).2.2.1
  let c : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ := fun s => √(RamanujanSelberg.q w) ^ (i * (N - i)) * (s w).esymm i
  have hd : c s1 - c s2 ≠ 0 := by
    refine sub_ne_zero.2 fun h => hie ?_
    exact mul_left_cancel₀ (sq_ne w _) h
  refine ⟨(c s1 - c s2)⁻¹ • (RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ) - c s2 • id),
    (c s1 - c s2)⁻¹ • (c - c s2 • fun _ => 1),
    heckeOperator_smul₂ _ (heckeOperator_sub (heckeOperator_of_uniformizer hw hϖ hi) (heckeOperator_smul₂ _ heckeOperator_id)), fun s _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : s w = s1 w := congrFun h ⟨w, hw⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    rw [show c s = c s1 by simp only [c, e]]
    exact inv_mul_cancel₀ hd
  · have e : s w = s2 w := congrFun h ⟨w, hw⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    rw [show c s = c s2 by simp only [c, e], sub_self, mul_zero]

theorem cuspFormHeckeDecomposition_of (hK : HeckeSystemsFiniteOrthogonal) : CuspFormHeckeDecomposition := by
  intro k _ _ N Sg F hN hAdm hF
  obtain ⟨Λ, hcard, hkill⟩ := hK k N Sg F hN hAdm hF
  set R := Λ.image (restr Sg) with hR
  have hf : ∀ ρ ρ' : {w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ, ∃ B b, ρ ∈ R → ρ' ∈ R → ρ ≠ ρ' →
      InHeckeTranslationAlgebra (N := N) Sg B b ∧ ∀ s ∈ Λ, (restr Sg s = ρ → b s = 1) ∧ (restr Sg s = ρ' → b s = 0) := by
    intro ρ ρ'
    by_cases h : ρ ∈ R ∧ ρ' ∈ R ∧ ρ ≠ ρ'
    · obtain ⟨B, b, hB⟩ := factor Λ hcard h.1 h.2.1 h.2.2
      exact ⟨B, b, fun _ _ _ => hB⟩
    · exact ⟨id, fun _ => 1, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose B b hB using hf
  let Q : ({w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ) → (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ :=
    fun ρ => ((R.erase ρ).toList).foldr (fun ρ' C => B ρ ρ' ∘ C) id
  let q : ({w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ) → (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ :=
    fun ρ s => (((R.erase ρ).toList).map fun ρ' => b ρ ρ' s).prod
  have hQ : ∀ ρ ∈ R, InHeckeTranslationAlgebra Sg (Q ρ) (q ρ) := fun ρ hρ =>
    heckeOperator_foldr_comp _ (B ρ) (b ρ) fun ρ' h' => by
      rw [Finset.mem_toList, Finset.mem_erase] at h'
      exact (hB ρ ρ' hρ h'.2 (Ne.symm h'.1)).1
  have hq : ∀ ρ ∈ R, ∀ s ∈ Λ, q ρ s = if restr Sg s = ρ then 1 else 0 := by
    intro ρ hρ s hs
    split_ifs with h
    · refine List.prod_eq_one fun x hx => ?_
      obtain ⟨ρ', h', rfl⟩ := List.mem_map.1 hx
      rw [Finset.mem_toList, Finset.mem_erase] at h'
      exact ((hB ρ ρ' hρ h'.2 (Ne.symm h'.1)).2 s hs).1 h
    · have hmem : restr Sg s ∈ R.erase ρ :=
        Finset.mem_erase.2 ⟨h, Finset.mem_image_of_mem _ hs⟩
      refine List.prod_eq_zero (List.mem_map.2 ⟨restr Sg s, Finset.mem_toList.2 hmem, ?_⟩)
      exact ((hB ρ _ hρ (Finset.mem_erase.1 hmem).2 (Ne.symm h)).2 s hs).2 rfl
  let e := R.equivFin.symm
  refine ⟨R.card, fun j => Q (e j).1 F, fun j w => if h : w ∈ Sg then 0 else (e j).1 ⟨w, h⟩, ?_, ?_, ?_⟩
  ·
    have hop := heckeOperator_sub (heckeOperator_id (Sg := Sg) (N := N)) (heckeOperator_sum R Q q hQ)
    have h0 := hkill _ _ hop fun s hs => by
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_congr rfl fun ρ hρ => hq ρ hρ s hs,
        Finset.sum_ite_eq R (restr Sg s), if_pos (Finset.mem_image_of_mem _ hs), sub_self]
    intro z
    have h1 := congrFun h0 z
    rw [Pi.sub_apply, Pi.sub_apply, id, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, sub_eq_zero] at h1
    rw [h1, ← Finset.sum_coe_sort R]
    exact (Equiv.sum_comp e (fun ρ => Q ρ.1 F z)).symm
  · intro j
    exact heckeOperator_map_inSpan (hQ _ (e j).2) F (inSpan_self F)
  · intro j hne w hw
    have hρ := (e j).2
    obtain ⟨s0, hs0, h0⟩ := Finset.mem_image.1 hρ
    simp only [dif_neg hw]
    refine ⟨?_, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · rw [← h0]; exact hcard s0 hs0 w hw
    · have hop := heckeOperator_sub (heckeOperator_comp (heckeOperator_rightTranslation_of_mem_KO hw hx) (hQ _ hρ)) (hQ _ hρ)
      have h1 := congrFun (hkill _ _ hop fun s _ => by simp) g
      simpa [sub_eq_zero] using h1
    · let c : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ := fun s => √(RamanujanSelberg.q w) ^ (i * (N - i)) * (s w).esymm i
      have hop := heckeOperator_sub (heckeOperator_comp (heckeOperator_of_uniformizer hw hϖ hi) (hQ _ hρ))
        (heckeOperator_smul₂ (√(RamanujanSelberg.q w) ^ (i * (N - i)) * ((e j).1 ⟨w, hw⟩).esymm i) (hQ _ hρ))
      have h1 := congrFun (hkill _ _ hop fun s hs => by
        rw [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hq _ hρ s hs]
        split_ifs with h
        · have e' : s w = (e j).1 ⟨w, hw⟩ := by rw [← h]; rfl
          rw [e']; ring
        · ring) g
      simpa [sub_eq_zero] using h1

theorem spectralFiniteness_of_heckeOrthogonality (h : HeckeOrthogonalityOfPremises) : Sp.FinitenessOfBrumleyThornerZaman :=
  spectralFiniteness_of_heckeDecomposition fun hB hNP hSL hST hAC hCo hFO hCI => cuspFormHeckeDecomposition_of (h hB hNP hSL hST hAC hCo hFO hCI)

end ArtinGaloisProofs.HeckeFiniteDecomposition

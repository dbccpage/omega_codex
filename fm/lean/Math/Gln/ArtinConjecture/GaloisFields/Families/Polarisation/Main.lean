import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.PolarizationAssemblyStatement
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8_pol
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam ArtinGalois.Fam.F8_pol

theorem sq_const {K : Fld} [NumberField K] {p : ℕ} [Fact p.Prime] {ρ : DworkFamily.St.Rep p 1} {g : AbsGaloisRat}
    (hR : DworkFamily.St.IsRep K ρ) (hgK : ∀ x ∈ K, g x ∈ K) (hg2 : g ^ 2 ∈ Gal K)
    (hc : ∀ x ∈ Gal K, ρ (g * x * g⁻¹) * ρ x = 1) :
    ρ (g ^ 2) * ρ (g ^ 2) = 1 ∧ ∀ h ∈ Gal K, ρ ((g * h) ^ 2) = ρ (g ^ 2) := by
  constructor
  · have := hc _ hg2
    rwa [show g * g ^ 2 * g⁻¹ = g ^ 2 by group] at this
  · intro h hh
    have hgh := conj_mem hgK hh
    have e : (g * h) ^ 2 = g * h * g⁻¹ * g ^ 2 * h := by rw [pow_two, pow_two]; group
    rw [e, hR.1 _ (mul_mem hgh hg2) _ hh, hR.1 _ hgh _ hg2, glOne_mul_comm₂ (ρ (g * h * g⁻¹)) (ρ (g ^ 2)), mul_assoc,
      hc h hh, mul_one]

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨e, he⟩ := hs; exact ih.trans he.1

theorem gal_anti {K K' : Fld} (h : K ≤ K') {x : AbsGaloisRat} (hx : x ∈ Gal K') : x ∈ Gal K := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hx ⊢
  exact fun y hy => hx y (h hy)

theorem norm_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : ‖(2 : Ql p)‖ = 1 := by
  have h := (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).2
    ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 hp)
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by simpa using h
  have e : algebraMap ℚ_[p] (PadicAlgCl p) 2 = 2 := map_ofNat _ 2
  calc ‖(2 : Ql p)‖ = ‖algebraMap ℚ_[p] (PadicAlgCl p) 2‖ := by rw [e]
    _ = 1 := by rw [← h2]; exact PadicAlgCl.norm_extends _ _

theorem isRep_of_isCentralCharacterAvatar₂ {B : Base} {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {ρ : DworkFamily.St.Rep B.p 1}
    (h : IsCentralCharacterAvatar B φ ρ) : DworkFamily.St.IsRep K ρ := by
  obtain ⟨_, _, _, hb⟩ := h
  exact hb.2.1

end ArtinGaloisProofs.F8_pol

open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam ArtinGalois.Fam.F8_pol ArtinGaloisProofs.F8_pol in
theorem ArtinGalois.Fam.F8_pol.n_join2_holds : ArtinGalois.Fam.F8_pol.PolarizationOfCentralAvatars := by
  unfold ArtinGalois.Fam.F8_pol.PolarizationOfCentralAvatars
  intro hI hII _ hUp hIns hFamilyThroughAnchor hTow hFrob
  unfold FamilyPolarisationStatement AllF
  intro B D c 𝔊 φ0 𝓕 g ω ζ hgF hgE hg2 hω1 hωm descentField1 hωζ χ x Fs hA
  have hGal : D.IsGal := 𝓕.ok.2
  have hgK : ∀ y ∈ D.K, g y ∈ D.K := fun y hy => hGal g hgF y hy
  have pos : 0 < D.N := B.fp.out.pos
  obtain ⟨H, C, hC, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnorm, -⟩ := (hFamilyThroughAnchor B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨f, hf, -⟩ := hA.2.1
  have E1 : ∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs n) ∧ IsInv (Fs n) := (hf.and hA.2.2).mono fun n h => ⟨h.1.1, h.2⟩
  obtain ⟨ρs, hρs⟩ := (hFrob B D c _ φ0 𝓕 χ x Fs hA).1
  have hsign : ∀ᶠ n in NatHyperfilter₂, ∀ ρ, IsCentralCharacterAvatar B (Fs n) ρ → ρ (g ^ 2) = 1 := by
    by_contra hneg
    have hbad : ∀ᶠ n in NatHyperfilter₂, ¬ ∀ ρ, IsCentralCharacterAvatar B (Fs n) ρ → ρ (g ^ 2) = 1 :=
      (Filter.hyperfilter ℕ).eventually_not.2 hneg
    let σ : ℕ → DworkFamily.St.Rep B.p 1 := fun n =>
      if h : ∃ ρ, IsCentralCharacterAvatar B (Fs n) ρ ∧ ρ (g ^ 2) ≠ 1 then h.choose else ρs n
    have hσ : ∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (σ n) ∧ σ n (g ^ 2) ≠ 1 := by
      filter_upwards [hbad] with n hn
      push Not at hn
      have hn' : ∃ ρ, IsCentralCharacterAvatar B (Fs n) ρ ∧ ρ (g ^ 2) ≠ 1 := hn
      simp only [σ, dif_pos hn']
      exact hn'.choose_spec
    have hmem : ArtinSoluble.ofAbsGaloisRat B.p (g ^ 2) ∈ FamilyThroughAnchor.GaloisSubgroupOfK D := by
      show ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofAbsGaloisRat B.p (g ^ 2)) ∈ D.K.fixingSubgroup
      rw [ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat]
      exact hg2
    let g0 : FamilyThroughAnchor.GaloisSubgroupOfK D := ⟨ArtinSoluble.ofAbsGaloisRat B.p (g ^ 2), hmem⟩
    have hlim := descentField1.2.2 χ x Fs σ hA (hσ.mono fun n h => h.1) (fun _ => g ^ 2) g0 (fun _ => hg2) rfl
    have hωg : ω (g ^ 2) = 1 := by
      rw [pow_two, hωm g hgF g hgF]
      rcases hω1 g with h | h <;> rw [h] <;> norm_num
    have hsm := hωζ (g ^ 2) g0 rfl
    rw [hωg] at hsm
    simp only [Int.cast_one, one_pow] at hsm
    have hlt : ‖x ((ζ g0 : 𝓕.TT) - 1)‖ < 1 := ((hnorm χ x _ hA.1).2).1 hsm
    have heq : ∀ᶠ n in NatHyperfilter₂, (σ n (g ^ 2)).val 0 0 = -1 := by
      filter_upwards [hσ, E1] with n h1 h2
      obtain ⟨hcu, polarization_condition⟩ := polarisedSatake_of_isInv hIns hGal hgF hgE h2.1 h2.2
      have hc := hI B D.K D.N (Fs n) g hIns pos hcu hgK polarization_condition (σ n) h1.1
      exact glOne_entry_eq_neg_one _ h1.2 (sq_const (isRep_of_isCentralCharacterAvatar₂ h1.1) hgK hg2 hc).1
    have hlim' : Tendsto (fun n => (σ n (g ^ 2)).val 0 0) NatHyperfilter₂ (𝓝 (-1)) :=
      tendsto_const_nhds.congr' (heq.mono fun n h => h.symm)
    have hx1 : x (ζ g0 : 𝓕.TT) = -1 := tendsto_nhds_unique hlim hlim'
    rw [map_sub, map_one, hx1, show (-1 : Ql B.p) - 1 = -2 by norm_num, norm_neg,
      norm_two B.p (by have := B.h7; omega)] at hlt
    exact lt_irrefl _ hlt
  filter_upwards [E1, hsign, hρs] with n hn hs hρn
  obtain ⟨hcu, polarization_condition⟩ := polarisedSatake_of_isInv hIns hGal hgF hgE hn.1 hn.2
  refine ⟨⟨polarization_condition, ?_⟩, ?_⟩
  · intro ρ hρ h hh
    have hc := hI B D.K D.N (Fs n) g hIns pos hcu hgK polarization_condition ρ hρ
    rw [(sq_const (isRep_of_isCentralCharacterAvatar₂ hρ) hgK hg2 hc).2 h hh]
    exact hs ρ hρ
  · intro K' _ g' φ' hR hk hg'K' hg'2 hbc
    have hKK : D.K ≤ K' := reach_le hR
    refine ⟨polSat_of_baseChange hKK hgK hg'K' hk polarization_condition hbc, ?_⟩
    intro ρ' hρ' h' hh'
    letI : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    haveI : IsTotallyComplex D.K := NumberField.isTotallyComplex_of_algebra B.E D.K
    have hagree := hII B D.K K' D.N (Fs n) φ' hIns hTow pos hR hbc (ρs n) ρ' hρn hρ'
    have hmem : (g' * h') ^ 2 ∈ Gal K' := by
      rw [show (g' * h') ^ 2 = g' * h' * g'⁻¹ * g' ^ 2 * h' by rw [pow_two, pow_two]; group]
      exact mul_mem (mul_mem (conj_mem hg'K' hh') hg'2) hh'
    rw [hagree _ hmem, show g' * h' = g * (g⁻¹ * g' * h') by group]
    have hc := hI B D.K D.N (Fs n) g hIns pos hcu hgK polarization_condition (ρs n) hρn
    rw [(sq_const (isRep_of_isCentralCharacterAvatar₂ hρn) hgK hg2 hc).2 _ (mul_mem hk (gal_anti hKK hh'))]
    exact hs _ hρn

import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.FrobeniusValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.F8c_frob
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam

theorem p_off {B : Base} {D : Datum B} {Z : Set (RamanujanSelberg.Pl D.F)} (hZ : ↑D.S0 ⊆ Z) {w : RamanujanSelberg.Pl D.K}
    (h : ¬ D.LiesAbovePlaceSet₂ Z w) {P : Ideal Zb} (hP : Lies P w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun hp => by
  have := hP.1
  have hpP : (B.p : Zb) ∈ P := by
    rw [← hP.2, Ideal.mem_comap, map_natCast] at hp
    exact hp
  have hp' : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hpP
  have hne : P.under (𝓞 D.F) ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot] at hp'
    exact B.fp.out.ne_zero (Nat.cast_eq_zero.1 hp')
  let v : RamanujanSelberg.Pl D.F := ⟨P.under (𝓞 D.F), inferInstance, hne⟩
  exact h ⟨v, hZ (D.hS0 v hp'), P, hP.1, hP.2, rfl⟩

theorem main [CanP] (hUp : Up) (hI : AutomorphicInputs) (aS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) : F8_cen.Frob := by
  intro B D c 𝔊 φ0 𝓕 χ x Fs hA
  obtain ⟨⟨-, hμ, -⟩, ⟨g, hg, -⟩, -⟩ := id hA
  refine ⟨?_, fun ρ hρ w P f hw hPf => ?_⟩
  · choose ρ hρ using fun n => show ∃ ρ : Rep B.p 1, (∃ ρ', IsCentralCharacterAvatar B (Fs n) ρ') → IsCentralCharacterAvatar B (Fs n) ρ from
      if h : ∃ ρ', IsCentralCharacterAvatar B (Fs n) ρ' then ⟨h.choose, fun _ => h.choose_spec⟩ else ⟨fun _ => 1, fun h' => absurd h' h⟩
    exact ⟨ρ, Filter.Eventually.mono hg fun n hn => hρ n (ex_cen hI aS c hμ hn.1)⟩
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlim, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨a, ha, hL⟩ := hlim χ x Fs w hA hw
  have h1 := ((hL D.N).const_mul (((-1) ^ D.N : Ql B.p)))
  rw [Polynomial.coeff_map] at h1
  rw [map_mul, map_pow, map_neg, map_one]
  refine h1.congr' ?_
  filter_upwards [ha, hρ, hw, hg] with n han hρn hwn hn
  have hCu : IsAlmostSphericalCuspForm (Fs n) := ⟨hn.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hn.1⟩
  have hv := cen_val hI hCu hρn (p_off Set.subset_union_left hwn (hPf n).1) han (hPf n).1 (hPf n).2
  have hcard : (a n).card = D.N := by
    obtain ⟨ψ, -, -, hs⟩ := han
    exact ArtinGaloisProofs.DescentRationality.sat_card hs
  rw [ArtinGaloisProofs.CharFieldExtFamilyAxis.hp_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ← hcard,
    Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton, Multiset.sum_singleton, ← hv,
    RingEquiv.symm_apply_apply]

end ArtinGaloisProofs.F8c_frob

theorem ArtinGalois.Fam.F8_cen.n_Frob_holds : ArtinGalois.Fam.F8_cen.N_Frob := by
  unfold ArtinGalois.Fam.F8_cen.N_Frob
  intro _ hUp hI _ aS hF
  exact ArtinGaloisProofs.F8c_frob.main hUp hI aS hF

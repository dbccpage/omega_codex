import Gln.ArtinConjecture.GaloisFields.Families.Polarization.SingleForm
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.FamilyPolarisation
open Filter
open scoped Pointwise
open ArtinSoluble (GQ QPlace Qb AlgebraicIntegers₃ LimitField toAbsoluteGalois ofSeq ofAbsGaloisRat 𝔾 NatHyperfilter)
open DworkFamily.St (Fld Gal)
open ArtinGalois.ZW (Fits Reached IsOf IsBase IsBaseChangeFamily)

section
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} (A : ArtinGalois.Fam.F0 D) {Bz : ArtinSoluble.Z.Base J.p}

include A in
theorem conj_K {g x : GQ} (hg : g ∈ Gal D.F) (hx : x ∈ Gal D.K) : g⁻¹ * x * g ∈ Gal D.K :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => by
    have h := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx (g z) (A.gal g hg z hz)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

theorem reached_le (R : Reached D A) : R.L ≤ LimitField.ofField J.p D.K := by
  refine LimitField.le_of_ofSeq fun s hs => ?_
  refine (ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually ⟨_, ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal D.K⟩ s).2 ?_
  filter_upwards [(R.seq s).1 hs, R.chain] with n hn hch
  have key : ∀ i ≤ R.m, R.F 0 n ≤ R.F i n := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (hch.2.1 i (by omega)).1
  exact IntermediateField.fixingSubgroup_antitone (hch.1 ▸ key R.m le_rfl) hn

include A in
theorem pol_family {L : LimitField J.p} {Λ : Type} [CommRing Λ] (X : ArtinSoluble.Z.Family Bz L Λ)
    (hL : L ≤ LimitField.ofField J.p D.K) (hS : X.S₀ = ArtinGalois.Fam.FamilyThroughAnchor.SR D) (hN : X.N = J.p)
    (hp : D.S0p) (hcyc : DworkFamily.St.cyc J.p ≤ D.K) (hfit : Bz.E.toSubgroup = J.E.fixingSubgroup) {g : 𝔾 J.p}
    (hgF : toAbsoluteGalois J.p g ∈ Gal D.F) (hgE : toAbsoluteGalois J.p g ∉ Gal J.E) (heps : (J.p : ℤ_[J.p]) ∣ ArtinSoluble.eps J.p g + 1)
    (hconj : ∀ h ∈ L, g * h * g⁻¹ ∈ L) (hsq : g * g ∈ L) (htor : ∀ w ∈ X.S₀, w ∉ ArtinSoluble.pPlaces J.p → X.Toral w)
    (hd : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ c, (toAbsoluteGalois J.p g)⁻¹ * c ∈ Gal D.K →
      (∀ h, c * h * c⁻¹ ∈ (X.π x m).G ↔ h ∈ (X.π x m).G) → Dual (X.π x m) c) : X.Polarised g where
  mu h hh := eps_cyc (IntermediateField.fixingSubgroup_antitone hcyc (hL hh))
  conj_mem := hconj
  sq := hsq
  not_mem h := hgE ((SetLike.ext_iff.1 hfit _).1 h)
  eps_c := heps
  toral := htor
  forms c' hc x hx := by
    have hgK : toAbsoluteGalois J.p g ∉ Gal D.K := fun h => hgE (IntermediateField.fixingSubgroup_antitone D.hEK h)
    have hle : ∀ᶠ m in NatHyperfilter, (X.π x m).G ≤ Gal D.K := by
      have := los (P := fun m a => a ∈ (X.π x m).G → a ∈ Gal D.K) fun s => ?_
      · exact this.mono fun m hm a ha => hm a ha
      · by_cases hs : ∀ᶠ m in NatHyperfilter, s m ∈ (X.π x m).G
        · exact ((ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually ⟨_, ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal D.K⟩ s).1 (hL ((X.field x hx s).2 hs))).mono
            fun m hm _ => hm
        · exact ((Filter.hyperfilter ℕ).eventually_not.2 hs).mono fun m hm h => absurd h hm
    have hu : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, ¬ ((X.π x m).Unr v) → v.D ⊓ Gal D.F ≤ Gal D.K := by
      have : Nonempty QPlace := by
        obtain ⟨P, hP⟩ := Ideal.exists_maximal AlgebraicIntegers₃
        exact ⟨⟨P, hP⟩⟩
      refine los fun s => ?_
      by_cases hs : ArtinSoluble.Place.ofSeq J.p s ∈ X.S₀
      · exact (eventually_decomposition_inf_gal_le A hp (hS ▸ hs)).mono fun m hm _ => hm
      · exact (X.unr x hx s hs).mono fun m hm h => absurd hm h
    filter_upwards [field_sq (X.field x hx) hconj hsq hc, coset (hL hc), hle, hu, hd x hx, X.rank x hx]
      with m ⟨hf, hm2⟩ hcK hle hu hd hrk
    refine pol_form hf hm2 ?_ (hd _ hcK hf) fun v hv => ?_
    · rw [hrk, hN]
      exact (Fact.out : J.p.Prime).odd_of_ne_two (by have := J.h7; omega)
    · by_contra h
      exact unr_form hle (IntermediateField.fixingSubgroup_antitone D.hFK) hgF hgK hcK (hu v h) hv

end
end ArtinGaloisProofs.FamilyPolarisation

open Filter in
theorem ArtinGalois.ZV.polarN_holds : ArtinGalois.ZV.PolarN := by
  unfold ArtinGalois.ZV.PolarN
  intro inst h2b h2c _ _ hzeta descentField1 htor J D c A 𝔊 φ0 𝓕 a b Sl Bz hseed hcyc hom hDN hfit X hX
  obtain ⟨ζ, hζ⟩ := (h2b J D c 𝔊 φ0 𝓕).1.exists
  have hz := hzeta J D c A 𝔊 φ0 𝓕 a b Sl Bz hseed hcyc hom hDN hfit ζ hζ
  have hT := htor J D c A 𝔊 φ0 𝓕 a b Sl Bz hseed hcyc hom hDN hfit X hX
  have hdual : ∀ g, ArtinGalois.ZX.InvolK D g → ∀ x ∈ X.pts, ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ c',
      (ArtinSoluble.toAbsoluteGalois J.p g)⁻¹ * c' ∈ DworkFamily.St.Gal D.K → ArtinGaloisProofs.FamilyPolarisation.Dual (X.π x m) c' := by
    intro g hg x hx
    obtain ⟨χ, y, Fs, hA, -, hform⟩ := hX.forms x hx
    set g0 := ArtinSoluble.toAbsoluteGalois J.p g with hg0
    have hgK : g0 ∉ DworkFamily.St.Gal D.K := fun h => hg.2.1 (IntermediateField.fixingSubgroup_antitone D.hEK h)
    have hg2 : g0 * g0 ∈ DworkFamily.St.Gal D.K := by
      rw [hg0, ← map_mul]; exact hg.2.2.2.1
    have polarization_condition := h2c J D c 𝔊 φ0 𝓕 g0 A.ω ζ hg.1 hg.2.1 (by rwa [pow_two]) A.ωpm A.ωmul hζ hz χ y Fs hA
    filter_upwards [polarization_condition, (descentField1 J D c A 𝔊 φ0 𝓕 a b Sl Bz hseed hcyc hom hDN hfit χ y Fs hA).1, hform]
      with m hp hr hm c' hc'
    exact ArtinGaloisProofs.FamilyPolarisation.dual_form hm (fun x hx => ArtinGaloisProofs.FamilyPolarisation.conj_K A hg.1 hx) hgK hg2 hc' hp.1 hr
  refine ⟨fun g hg => ?_, fun R Y hY g hg => ?_⟩
  · exact ArtinGaloisProofs.FamilyPolarisation.pol_family A X le_rfl hX.level hX.rank hseed.2.1 hcyc hfit.E hg.1 hg.2.1 hg.2.2.1
      hg.2.2.2.2 hg.2.2.2.1 hT.1 fun x hx => (hdual g hg x hx).mono fun m hm c' hc _ => hm c' hc
  · refine ArtinGaloisProofs.FamilyPolarisation.pol_family A Y (ArtinGaloisProofs.FamilyPolarisation.reached_le A R) hY.level hY.rank hseed.2.1 hcyc hfit.E
      hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.2.1 hg.2.2 (hT.2 R Y hY) fun y hy => ?_
    obtain ⟨d, -, hd⟩ := hY.d
    have hyX : y ∈ X.pts := ((hd y).1 hy).1
    obtain ⟨χ, z, Fs, -, -, hform⟩ := hX.forms y hyX
    filter_upwards [hdual g hg.1 y hyX, hY.bc y hy, X.rank y hyX, Y.rank y hy, hform]
      with m hm hbc hNX hNY hof c' hc' hf₁
    have hG : (X.π y m).G = DworkFamily.St.Gal D.K := (ArtinGaloisProofs.FamilyPolarisation.euler_sat hof).1
    refine ArtinGaloisProofs.FamilyPolarisation.dual_of_isBaseChange hbc (by rw [hNX, hNY, hX.rank, hY.rank]) ?_ hf₁ (hm c' hc')
    intro h
    have hcF : c' ∈ DworkFamily.St.Gal D.F := by
      simpa using mul_mem hg.1.1 (IntermediateField.fixingSubgroup_antitone D.hFK hc')
    rw [hG]
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · simpa [mul_assoc] using ArtinGaloisProofs.FamilyPolarisation.conj_K A hcF hh
    · simpa using ArtinGaloisProofs.FamilyPolarisation.conj_K A (inv_mem hcF) hh

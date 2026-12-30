import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.CommonBaseChange

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base}

theorem baseChange_self₃ {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) : IsCuspidalBaseChange₃ φ φ := by
  refine ⟨h.1, h.1, h.2, h.2, Filter.Eventually.of_forall fun w' w f a ho hs => ?_⟩
  obtain rfl : w' = w := liesOver_unique_above_of_eq rfl (liesOver_self w) ho.1
  obtain rfl : f = 1 :=
    Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm w') (ho.2.symm.trans (pow_one _).symm)
  simpa using hs

variable {D : Datum B} {c : Coef B}

theorem isAdmissibleAlteration_of_places {A : Alt D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {v1 : RamanujanSelberg.Pl D.F} (hv1 : v1 ∉ D.S0) {χ : Arith D}
    (hF : IsForm 0 χ φ)
    (h : ∀ v ∈ A.S0, v = v1 ∨ v ∈ D.S0 ∧ ∃ y ∉ v.asIdeal, ∀ x ∈ A.nn, x * y ∈ D.nn) : IsAdmissibleAlteration A φ := by
  intro w v hov hv _
  rcases h v hv with rfl | h
  · refine Or.inl ?_
    obtain ⟨-, ψ, h1, h2, a, ha⟩ := hF.2.2.2.1 w fun ⟨u, hu, ho⟩ => hv1 (by
      obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D ho hov
      simpa [Datum.AuxiliaryPlaceSet₂] using hu)
    exact ⟨a, ψ, h1, h2, ha⟩
  · exact Or.inr h

theorem part2 (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hFk : FamilyThroughAnchorTheorems) (hdeg : ArtinGalois.FA.F_degree) (h91 : FamilyBaseChangeTheorem)
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (w : RamanujanSelberg.Pl D.K) (hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal)
    (hun : UnrAt w φ0) : ∃ (H : 𝓕.TT[X]) (h : 𝓕.A), 𝓕.x0 h ≠ 0 ∧
    ∀ χ x Fs, 𝓕.Appr χ x Fs → x (algebraMap _ _ h) ≠ 0 → ∃ a : ℕ → Multiset ℂ,
      (∀ᶠ n in NatHyperfilter₂, SatAt w (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp B (a n)) (H.map x) := by
  obtain ⟨H0, C, rfl, hH, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have hP := (hFk B D c H0 C 𝓕.can hH).2 φ0 𝓕
  by_cases hw : D.LiesAbovePlaceSet₂ (↑D.S0) w
  swap
  · have hoff : Off D fun _ => w := ArtinGaloisProofs.AnchorFamilyExistence.off_const (n := 0) ⟨w, fun ⟨v, hv, h⟩ =>
      hw ⟨v, by simpa [Datum.AuxiliaryPlaceSet₂] using hv, h⟩⟩
    exact ⟨𝓕.FamilyHeckePolynomial fun _ => w, 1, by simp, fun χ x Fs hA _ =>
      hP.2.2.2.2.2.2.2.2.2.2.2.2.1 χ x Fs (fun _ => w) hA hoff⟩
  obtain ⟨v0, hv0, hov⟩ := hw
  have hp0 : (B.p : 𝓞 D.F) ∉ v0.asIdeal := fun h => hpw (by simpa using algebraMap_mem_of_liesOver hov h)
  have hv0P : v0 ∉ D.P := fun h => hp0 (ArtinGaloisProofs.f6_65.p_mem h)
  obtain ⟨A, A2, v1, hσ, hv1, eA, eA2, hA, hA2, hnn, hy⟩ := alts 𝓕.ok.1 hv0 hv0P hp0
  obtain ⟨hinv, hold, hμ, hδ, hna, htor⟩ := 𝓕.anc
  have hcu := cuspidal_of_isForm hold.1
  have gA : IsAdmissibleAlteration A φ0 := isAdmissibleAlteration_of_places hv1 hold.1 fun v hv => by
    rw [eA, Finset.mem_insert] at hv
    exact hv.imp id fun h => ⟨h, 1, fun h1 => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1),
      fun x hx => hnn (by simpa using hx)⟩
  have gA2 : IsAdmissibleAlteration A2 φ0 := isAdmissibleAlteration_of_places hv1 hold.1 fun v hv => by
    rw [eA2, Finset.mem_insert, Finset.mem_erase] at hv
    exact hv.imp id fun h => ⟨h.2, hy v h.1⟩
  have uA : ∀ u, ¬ A.dat.LiesAbovePlaceSet₂ (↑A.dat.S0) u → D.LiesAbovePlaceSet₂ (↑D.S0) u → UnrAt u φ0 := fun u h1 ⟨v, hv, ho⟩ =>
    absurd ⟨v, show v ∈ A.S0 by rw [eA]; exact Finset.mem_insert_of_mem hv, ho⟩ h1
  have uA2 : ∀ u, ¬ A2.dat.LiesAbovePlaceSet₂ (↑A2.dat.S0) u → D.LiesAbovePlaceSet₂ (↑D.S0) u → UnrAt u φ0 := fun u h1 ⟨v, hv, ho⟩ => by
    by_cases e : v = v0
    · subst e
      exact unr_move hI 𝓕.ok.2 hcu hinv hov ho hun
    · exact absurd ⟨v, show v ∈ A2.S0 by rw [eA2]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, hv⟩), ho⟩ h1
  have hU0 : HasLevelFixedVector D φ0 := hold.1.2.2.2.2.1
  have hUA : HasLevelFixedVector A.dat φ0 := hasLevelFixedVector_altered hI A hcu 𝓕.ok.1.1 hA.1 htor hU0 gA
  have hUA2 : HasLevelFixedVector A2.dat φ0 := hasLevelFixedVector_altered hI A2 hcu 𝓕.ok.1.1 hA2.1 htor hU0 gA2
  have fA := isForm A (fun h => absurd rfl h) hold.1 hUA uA
  have fA2 := isForm A2 (fun h => absurd rfl h) hold.1 hUA2 uA2
  obtain ⟨𝔊2, hc2⟩ := hUp.ex B A2.dat c hA2
  obtain ⟨H2, C2, rfl, hH2, -⟩ := hUp.spec B A2.dat c 𝔊2 hA2 hc2
  let φ2 : RamanujanSelberg.G A2.dat.K A2.dat.N → ℂ := φ0
  let φE : RamanujanSelberg.G A.dat.K A.dat.N → ℂ := φ0
  obtain ⟨𝓕2, e2⟩ := (hFk B A2.dat c H2 C2 hc2 hH2).1 (car A2 𝓕.χ0) φ2 hA2 𝓕.ok.2
    (anchor A2 𝓕.anc hUA2 uA2) (eigenvalues_integral_changed_datum hUp hI hS hμ hδ hP.2.2.2.1 hold.1 A2 hA2 fA2) (ico hI 𝓕 hcu A2 gA2)
  have unrA : ∀ u, ¬ A.dat.LiesAbovePlaceSet₂ (↑A.dat.S0) u → ArtinGalois.Aut.Unr u φ0 := fun u hu =>
    fA.2.2.2.1 u fun ⟨v, hv, ho⟩ => hu ⟨v, by simpa [Datum.AuxiliaryPlaceSet₂] using hv, ho⟩
  have le1 : ContainsBadPlacesAbove D A.dat := fun v' v ho hv => by
    obtain rfl : v' = v := liesOver_unique_above_of_eq rfl (liesOver_self v) ho
    exact eA.symm.subset (Finset.mem_insert_of_mem hv)
  have key : ∀ v : RamanujanSelberg.Pl D.F, v ∈ A2.S0 → v ∈ A.S0 := fun v hv => by
    rw [eA2, Finset.mem_insert, Finset.mem_erase] at hv
    rw [eA, Finset.mem_insert]
    exact hv.imp id And.right
  have le2 : ContainsBadPlacesAbove A2.dat A.dat := fun v' v ho hv => by
    obtain rfl : v' = v := liesOver_unique_above_of_eq rfl (liesOver_self v) ho
    exact key v' hv
  obtain ⟨𝔊E, hcE⟩ := hUp.ex B A.dat c hA
  obtain ⟨⟨𝓕E, hμE⟩, un1⟩ := (h91 B D c C.loci φ0 𝓕 A.dat (alteredLiesOver A) le1 hA 𝓕.ok.2 φE (baseChange_self₃ hcu) hUA unrA hna).2
    𝔊E hcE
  obtain ⟨f, hf, -⟩ := un1 𝓕E hμE
  obtain ⟨f2, hf2, -⟩ := ((h91 B A2.dat c C2.loci φ2 𝓕2 A.dat (alteredLiesOverAltered A2 A hσ) le2 hA 𝓕.ok.2 φE (baseChange_self₃ hcu)
    hUA unrA hna).2 𝔊E hcE).2 𝓕E (fun g => by rw [hμE g, e2]; rfl)
  refine read hUp hS hFk hσ 𝓕 𝓕2 𝓕E hf hf2 (part1 hUp hS hFk hdeg 𝓕2 (alteredLiesOverAltered A2 A hσ) 𝓕E f2 rfl rfl hf2) w ?_
  have key2 : ∀ v : RamanujanSelberg.Pl D.F, v ∈ A2.S0 → v ≠ v0 := fun v h3 e => by
    rw [eA2, Finset.mem_insert, Finset.mem_erase] at h3
    rcases h3 with h3 | h3
    · exact hv1 (h3 ▸ e ▸ hv0)
    · exact h3.1 e
  refine ArtinGaloisProofs.AnchorFamilyExistence.off_const (D := A2.dat) (n := 0) ⟨w, ?_⟩
  rintro ⟨v, hv, ho⟩
  have hv' : v ∈ A2.dat.S0 := by simpa [Datum.AuxiliaryPlaceSet₂] using hv
  exact key2 v hv' (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D ho hov)

end ArtinGaloisProofs.F9_two

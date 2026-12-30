import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.PlaceOrbits
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinGalois.ReciprocityTheoremAssembly

namespace ArtinGaloisProofs.RayClassCharacter

theorem r11_2b_of_ray (hR : ExistsRayClassCharacter) : PrimeWithUnitPowerResidues := by
  intro hin p _ hp2 F hFfix S u l x n hS hu huS hgen hn hl hlS hfix hmov
  obtain ⟨U, hU, eU⟩ := ArtinSoluble.R.Setting.Aux.exists_comap (U := F) hFfix
  have hF : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ U := fun g => (SetLike.ext_iff.1 eU g).symm
  have hF1 : ∀ g, toAbsoluteGalois p g = 1 → g ∈ F := fun g h => (hF g).2 (by rw [h]; exact one_mem _)
  have hst := hS.1.stable
  have hfin := hS.1.finite
  have hpP := hS.1.pPlaces_subset
  have hSfix := hS.2.1
  have hcl := hS.2.2
  let SQ : Set QPlace := {v | Place.ofQ p v ∈ S}
  obtain ⟨vu, hvu, ⟨gu, hgu1, rfl⟩, hDu, hIu, -⟩ := hin.Place_IsFixed_exists_qPlace hu.1
  obtain ⟨vl, hvl, ⟨gl, hgl1, rfl⟩, hDl, hIl, -⟩ := hin.Place_IsFixed_exists_qPlace hl.1
  have inF : ∀ y, InF F y ↔ IsFixedBySubgroup₂ U y := fun y =>
    ⟨fun h σ hσ => by simpa using h (ofAbsGaloisRat p σ) ((hF _).2 (by simpa using hσ)),
     fun h g hg => h _ ((hF g).1 hg)⟩
  have sunit : ∀ (T : Set (Place p)) (TQ : Set QPlace), (∀ v, Place.ofQ p v ∈ T ↔ v ∈ TQ) →
      ∀ y, IsSUnit₂ F T y ↔ IsFixedSUnit U TQ y := fun T TQ hT y =>
    ⟨fun ⟨a, b, c⟩ => ⟨(inF y).1 a, b, fun v hv => c v (mt (hT v).1 hv)⟩,
     fun ⟨a, b, c⟩ => ⟨(inF y).2 a, b, fun v hv => c v (mt (hT v).2 hv)⟩⟩
  have gen : ∀ g0 : 𝔾 p, toAbsoluteGalois p g0 = 1 → ∀ v y, Gen F S (g0 • Place.ofQ p v) y → GeneratesPrimeInSIntegers U SQ v y := by
    intro g0 h0 v y hy
    refine ⟨(sunit _ _ (fun w => or_congr Iff.rfl (mem_prime_iff hF h0 v w)) y).1 hy.1, fun w hw => ?_⟩
    obtain ⟨a, b, c⟩ := hy.2 w ((mem_prime_iff hF h0 v w).2 hw)
    exact ⟨a, b, fun z hz => c z ((inF z).2 hz)⟩
  have stableQ : ∀ σ ∈ U, ∀ v ∈ SQ, σ • v ∈ SQ := fun σ hσ v hv => by
    show Place.ofQ p (σ • v) ∈ S
    rw [← smul_ofQ]
    exact hst _ ((hF _).2 (by simpa using hσ)) _ hv
  have finQ : (QPlace.char '' SQ).Finite := by
    refine (hfin.preimage (f := fun m : ℕ => Filter.Germ.const m) (fun a _ b _ h => const_inj h)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hv, char_ofQ v⟩
  have pQ : ∀ v : QPlace, v.char = p → v ∈ SQ := fun v h =>
    hpP (show (Place.ofQ p v).char = _ by rw [char_ofQ, h])
  have clQ : ∀ v : QPlace, v.char ≠ p → v ∉ SQ → ∃ y, GeneratesPrimeInSIntegers U SQ v y := fun v hvp hv => by
    obtain ⟨y, hy⟩ := hcl (Place.ofQ p v) ⟨⟨v.char, char_ofQ v⟩,
      fun h => hvp (const_inj ((char_ofQ v).symm.trans h))⟩ hv
    exact ⟨y, gen 1 (map_one _) v y (by rwa [one_smul])⟩
  have vuc : vu.char ≠ p := fun h => hu.2 (show (gu • Place.ofQ p vu).char = _ by rw [hvu, h])
  have vlc : vl.char ≠ p := fun h => hl.2 (show (gl • Place.ofQ p vl).char = _ by rw [hvl, h])
  have vuS : vu ∉ SQ := fun h => huS (hst gu (hF1 gu hgu1) _ h)
  have vlS : vl ∉ SQ := fun h => hlS (Or.inl (hst gl (hF1 gl hgl1) _ h))
  have vlo : vl ∉ orb U vu := fun h => by
    obtain ⟨g, hg, e⟩ := (mem_prime_iff hF hgu1 vu vl).2 h
    exact hlS (Or.inr ⟨gl * g, mul_mem (hF1 gl hgl1) hg, by rw [mul_smul, e]⟩)
  have fixQ : ∀ σ ∈ U, σ ∈ vl.D → ∀ y : Qb, IsFixedSUnit U SQ (y ^ p ^ n) → σ y = y := by
    intro σ hσ hσD y hy
    obtain ⟨g, hgD, rfl⟩ := hDl.surjOn hσD
    exact hfix g hgD ((hF g).2 hσ) y ((sunit S SQ (fun _ => Iff.rfl) _).2 hy)
  have movQ : ∃ σ ∈ U, σ ∈ vl.D ∧ ∃ y : Qb, y ^ p = x ∧ σ y ≠ y := by
    obtain ⟨g, hgD, hgF, y, hy, hne⟩ := hmov
    exact ⟨toAbsoluteGalois p g, (hF g).1 hgF, hDl.mapsTo hgD, y, hy, hne⟩
  obtain ⟨χ, hsurj, hopen, hSsplit, huI, huD, hlI, hunr⟩ := hR p hp2 U hU SQ vu vl x n stableQ finQ pQ clQ
    vuc vuS (gen gu hgu1 vu x hgen) hn vlc vlS vlo fixQ movQ
  let r : F.toSubgroup →* U :=
    ((toAbsoluteGalois p).toMonoidHom.comp F.toSubgroup.subtype).codRestrict U (fun g => (hF g).1 g.2)
  have hrc : Continuous r := Continuous.subtype_mk ((toAbsoluteGalois p).continuous.comp continuous_subtype_val) _
  have lift : ∀ σ : U, ∀ g : 𝔾 p, toAbsoluteGalois p g = σ → ∃ g' : F.toSubgroup, (g' : 𝔾 p) = g ∧ r g' = σ :=
    fun σ g hg => ⟨⟨g, (hF g).2 (hg ▸ σ.2)⟩, rfl, Subtype.ext hg⟩
  have r1 : ∀ g : F.toSubgroup, toAbsoluteGalois p g = 1 → χ (r g) = 1 := fun g h => by
    rw [show r g = 1 from Subtype.ext h, map_one]
  refine ⟨⟨χ.comp r, ?_, ?_, r1⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    obtain ⟨σ, rfl⟩ := hsurj a
    obtain ⟨g', -, e⟩ := lift σ (ofAbsGaloisRat p σ) (toAbsGaloisRat_ofAbsGaloisRat _)
    exact ⟨g', by simp [e]⟩
  · rw [← MonoidHom.comap_ker]
    exact hopen.preimage hrc
  · intro w hw g hg
    obtain ⟨v', -, ⟨g0, h0, rfl⟩, hD, -, -⟩ := hin.Place_IsFixed_exists_qPlace (hSfix _ hw)
    have hv' : v' ∈ SQ := by
      have := hst g0⁻¹ (hF1 _ (by simp [h0])) _ hw
      rwa [inv_smul_smul] at this
    exact hSsplit v' hv' (r g) (hD.mapsTo hg)
  · intro g hg
    exact huI (r g) (hIu.mapsTo hg)
  · intro a
    obtain ⟨σ, hσD, rfl⟩ := huD a
    obtain ⟨g, hgD, hg⟩ := hDu.surjOn hσD
    obtain ⟨g', rfl, e⟩ := lift σ g hg
    exact ⟨g', hgD, by simp [e]⟩
  · intro a
    obtain ⟨σ, hσI, rfl⟩ := hlI a
    obtain ⟨g, hgI, hg⟩ := hIl.surjOn hσI
    obtain ⟨g', rfl, e⟩ := lift σ g hg
    exact ⟨g', hgI, by simp [e]⟩
  · intro w hw g hg
    by_cases hfx : w.IsFixed
    · obtain ⟨v', -, ⟨g0, h0, rfl⟩, -, hI, -⟩ := hin.Place_IsFixed_exists_qPlace hfx
      refine hunr v' (fun h => hw ?_) (r g) (hI.mapsTo hg)
      obtain ⟨k, hk, e⟩ := (mem_prime_iff hF hgl1 vl v').2 h
      exact ⟨g0 * k, mul_mem (hF1 g0 h0) hk, by rw [mul_smul, e]⟩
    · exact r1 g (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hfx hg)

end ArtinGaloisProofs.RayClassCharacter

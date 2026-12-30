import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyLevel.LevelPlaces
set_option autoImplicit false
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FamilyLevelEulerPolynomial
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor Lies PlaceLiesAbove)

variable {J : ArtinGalois.Fam.Base} (D : Datum J)

theorem pPlaces_subset_levelPlaces : ArtinSoluble.pPlaces J.p ⊆ FamilyThroughAnchor.SR D := by
  intro x hx
  obtain ⟨g, v, rfl⟩ := x.exists_eq_smul_ofSeq
  obtain ⟨s, hs⟩ := (ArtinSoluble.LimitField.ofField J.p D.K).exists_ofSeq g⁻¹
  rw [inv_inv] at hs
  let v' : ℕ → ArtinSoluble.QPlace := fun m => (s m)⁻¹ • v m
  have he : g • ArtinSoluble.Place.ofSeq J.p v = (g * ArtinSoluble.ofSeq J.p s) • ArtinSoluble.Place.ofSeq J.p v' := by
    rw [mul_smul, ArtinSoluble.Place.ofSeq_smul]
    congr 2
    funext m
    simp [v']
  have hch : ∀ᶠ m in ArtinSoluble.NatHyperfilter, (v' m).char = J.p := by
    have hx' : (g • ArtinSoluble.Place.ofSeq J.p v).char = (Filter.Germ.const J.p : Filter.Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ) := hx
    rw [he, ArtinSoluble.Place.Aux.char_eq] at hx'
    exact Filter.Germ.coe_eq.1 hx'
  have hex : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ u ∈ D.S0, Lies (v' m).ideal u := by
    filter_upwards [hch] with m hm
    have hmem : (J.p : 𝓞 D.F) ∈ (v' m).ideal.under (𝓞 D.F) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact ((v' m).natCast_mem_iff _).2 (hm ▸ dvd_rfl)
    have hne : (v' m).ideal.under (𝓞 D.F) ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.2 (Fact.out : J.p.Prime).ne_zero) hmem
    let u : RamanujanSelberg.Pl D.F := ⟨(v' m).ideal.under (𝓞 D.F), Ideal.comap_isPrime _ _, hne⟩
    exact ⟨u, D.hS0 u hmem, (v' m).isMaximal, rfl⟩
  obtain ⟨u, hu, hlu⟩ := ultrafilter_exists_mem_finset D.S0 (fun u m => Lies (v' m).ideal u) hex
  obtain ⟨m0, hm0⟩ := hlu.exists
  let v'' : ℕ → ArtinSoluble.QPlace := fun m => if Lies (v' m).ideal u then v' m else v' m0
  have e : ArtinSoluble.Place.ofSeq J.p v' = ArtinSoluble.Place.ofSeq J.p v'' :=
    ArtinSoluble.Place.ofSeq_congr (hlu.mono fun m hm => by simp [v'', hm])
  refine ⟨g * ArtinSoluble.ofSeq J.p s, v'', hs, by rw [he, e], Or.inl ⟨u, hu, fun n => ?_⟩⟩
  by_cases hn : Lies (v' n).ideal u
  · simp [v'', hn]
  · simp [v'', hn, hm0]

theorem levelPlaces_char_finite : (ArtinSoluble.Place.char '' FamilyThroughAnchor.SR D).Finite := by
  refine ((D.S0.finite_toSet.image fun s => (Filter.Germ.const (placeResidueChar s) : Filter.Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ)).union
    (Set.finite_range fun i : Fin D.r => ((fun n => placeResidueChar (D.q i n) : ℕ → ℕ) : Filter.Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ))).subset ?_
  rintro _ ⟨x, ⟨g, v, hg, rfl, hc⟩, rfl⟩
  rw [ArtinSoluble.Place.Aux.char_eq]
  rcases hc with ⟨s, hs, hls⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨s, hs, ?_⟩
    show ((fun _ => placeResidueChar s : ℕ → ℕ) : Filter.Germ (ArtinSoluble.NatHyperfilter : Filter ℕ) ℕ) = _
    congr 1
    funext n
    exact (char_of_lies (hls n)).symm
  · exact Or.inr ⟨i, Filter.Germ.coe_eq.2 (hi.mono fun n hn => (char_of_lies hn).symm)⟩

theorem levelPlaces_isLevel (L : ArtinSoluble.LimitField J.p) (hL : ∀ g, g ∈ L ↔ ArtinSoluble.toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) :
    ArtinSoluble.IsLevel (L : Subgroup (ArtinSoluble.𝔾 J.p)) (FamilyThroughAnchor.SR D) where
  stable := by
    intro k hk w hw
    obtain ⟨g, v, hg, rfl, h⟩ := hw
    exact ⟨k * g, v, (FamilyThroughAnchor.GaloisSubgroupOfK D).mul_mem ((mem_galoisSubgroup_iff_fixingSubgroup D k).2 ((hL k).1 hk)) hg, by rw [mul_smul], h⟩
  finite := levelPlaces_char_finite D
  pPlaces_subset := pPlaces_subset_levelPlaces D

end ArtinGaloisProofs.FamilyLevelEulerPolynomial

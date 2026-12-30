import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation TameTaylorWilesSystems
open IsDedekindDomain RankTwoModularityLifting.PrimeTypeCoefficientField

noncomputable section
namespace DerivedPatching
namespace PlaceRepresentatives₂
variable {l : ℕ} [Fact l.Prime]

open WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A in
theorem fin_le {F : Fld} (h : CM (kp F) F) : finrank ℚ F ≤ 2 * finrank ℚ (kp F) := by
  have fF := h.fd
  have fk := UnitaryFormTowers.finiteDimensional_realSubfield₂ F
  have e := Subgroup.relIndex_mul_index (Gal_anti h.le)
  rw [gal_index, gal_index] at e
  have r2 : (Gal F).relIndex (Gal (kp F)) ≤ 2 := by
    by_cases hh : ∃ c ∈ Gal (kp F), c ∉ Gal F
    · obtain ⟨c, hc, hn⟩ := hh
      refine (Subgroup.index_eq_two_iff.2 ⟨⟨c, hc⟩, fun b => ?_⟩).le
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
      by_cases hb : (b : G) ∈ Gal F
      · exact Or.inr ⟨hb, fun hm => hn (by simpa using mul_mem (inv_mem hb) hm)⟩
      · exact Or.inl ⟨h.two _ b.2 _ hc hb hn, hb⟩
    · push_neg at hh
      rw [Subgroup.relIndex_eq_one.2 hh]; omega
  rw [← e]; exact Nat.mul_le_mul_right _ r2

variable (l) in
theorem fin_l (F : Fld) [NumberField F] : {w : TameTaylorWilesSystems.Pl F | (l : 𝓞 F) ∈ w.asIdeal}.Finite ∧
    ∀ s : Finset (TameTaylorWilesSystems.Pl F), (∀ w ∈ s, (l : 𝓞 F) ∈ w.asIdeal) → s.card ≤ finrank ℚ F := by
  have pl : (l : ℕ).Prime := Fact.out
  have hne : Ideal.span {(l : ℤ)} ≠ ⊥ := by simp [pl.ne_zero]
  have hM : (Ideal.span {(l : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime l
  have mem : ∀ w : TameTaylorWilesSystems.Pl F, (l : 𝓞 F) ∈ w.asIdeal →
      w.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := fun w hw => by
    rw [IsDedekindDomain.mem_primesOverFinset_iff hne]
    refine ⟨w.isPrime, ⟨hM.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) ?_⟩⟩
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    simpa using hw
  refine ⟨Set.Finite.of_injOn (f := fun w : TameTaylorWilesSystems.Pl F => w.asIdeal) (t := ↑(IsDedekindDomain.primesOverFinset
    (Ideal.span {(l : ℤ)}) (𝓞 F))) (fun w hw => mem w hw) (fun a _ b _ h => HeightOneSpectrum.ext h)
    (Finset.finite_toSet _), fun s hs => ?_⟩
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hne)
  exact Finset.card_le_card_of_injOn (fun w => w.asIdeal) (fun w hw => mem w (hs w hw))
    (fun a _ b _ h => HeightOneSpectrum.ext h)

def Lw (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] : Finset (TameTaylorWilesSystems.Pl F) := (fin_l l F).1.toFinset

variable {F : Fld} [NumberField F] {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)}

theorem mem_places_over_l_iff {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (ov : TameTaylorWilesSystems.Ov w P) : w ∈ Lw l F ↔ (l : Zb) ∈ P := by
  rw [Lw, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← ov.2, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem mem_union_places_iff_of_over (hF : kp F ≤ F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (ov : TameTaylorWilesSystems.Ov w P) :
    w ∈ D ∪ Lw l F ↔ P ∈ U ∨ (l : Zb) ∈ P := by
  rw [Finset.mem_union, mem_places_over_l_iff ov, und]
  refine or_congr_left ⟨fun ⟨P₁, h, o⟩ => ?_, fun h => ⟨P, h, ov⟩⟩
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver o ov
  exact lv.inv _ h g (Gal_anti hF hg)

theorem exists_place_under₅ {P : Ideal Zb} (hP : P.IsMaximal) : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P :=
  ⟨⟨P.under (𝓞 F), inferInstance, under_ne_bot F P⟩, hP, rfl⟩

theorem over_place_of_same {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (ov : TameTaylorWilesSystems.Ov w P) (s : Same F P P') : TameTaylorWilesSystems.Ov w P' := by
  obtain ⟨g, hg, rfl⟩ := s
  have := ov.1
  exact ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g),
    (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul hg).trans ov.2⟩

theorem place_eq_of_over₂ {w w' : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) (h' : TameTaylorWilesSystems.Ov w' P) : w = w' :=
  HeightOneSpectrum.ext (h.2.symm.trans h'.2)

def PlaceRepresentativeSet (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) : Finset (Ideal Zb) :=
  (D ∪ Lw l F).image pv

theorem reps_T : GreenbergWilesCohomology.Reps F (PlaceRepresentativeSet l F D) := by
  refine ⟨fun P hP => ?_, fun P hP P' hP' s => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hP; exact (ov_pv_self w).1
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 hP'
    rw [place_eq_of_over₂ (over_place_of_same (ov_pv_self w) s) (ov_pv_self w')]

theorem out_iff (hF : kp F ≤ F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : IsPlacesUnder U D) {P : Ideal Zb} (hP : P.IsMaximal) :
    GreenbergWilesCohomology.Out F (PlaceRepresentativeSet l F D) P ↔ P ∉ U ∧ (l : Zb) ∉ P := by
  obtain ⟨w, ov⟩ := exists_place_under₅ (F := F) hP
  have key : GreenbergWilesCohomology.Out F (PlaceRepresentativeSet l F D) P ↔ w ∉ D ∪ Lw l F := by
    rw [← not_iff_not, not_not, not_out]
    constructor
    · rintro ⟨P', h, s⟩
      obtain ⟨w', h', rfl⟩ := Finset.mem_image.1 h
      rwa [place_eq_of_over₂ ov (over_place_of_same (ov_pv_self w') s)]
    · exact fun h => ⟨pv w, Finset.mem_image_of_mem _ h, UnitaryFormTowers.same_place_of_liesOver (ov_pv_self w) ov⟩
  rw [key, mem_union_places_iff_of_over hF lv und ov, not_or]

theorem mem_T (hF : kp F ≤ F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : IsPlacesUnder U D) {P : Ideal Zb} (h : P ∈ PlaceRepresentativeSet l F D) :
    P.IsMaximal ∧ (P ∈ U ∨ (l : Zb) ∈ P) := by
  obtain ⟨w, h', rfl⟩ := Finset.mem_image.1 h
  exact ⟨(ov_pv_self w).1, (mem_union_places_iff_of_over hF lv und (ov_pv_self w)).1 h'⟩

theorem ne_T : (PlaceRepresentativeSet l F D).Nonempty := by
  obtain ⟨P₀, m₀, l₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w, ov⟩ := exists_place_under₅ (F := F) m₀
  exact ⟨pv w, Finset.mem_image_of_mem _ (Finset.mem_union_right _ ((mem_places_over_l_iff ov).2 l₀))⟩

theorem card_T (hCM : CM (kp F) F) : ((PlaceRepresentativeSet l F D).filter fun P => (l : Zb) ∈ P).card ≤ 2 * finrank ℚ (kp F) := by
  refine le_trans ?_ (fin_le hCM)
  refine le_trans (Finset.card_le_card (t := (Lw l F).image pv) fun P hP => ?_)
    (Finset.card_image_le.trans ((fin_l l F).2 _ fun w hw => ?_))
  · obtain ⟨hT, hl⟩ := Finset.mem_filter.1 hP
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hT
    exact Finset.mem_image_of_mem _ ((mem_places_over_l_iff (ov_pv_self w)).2 hl)
  · simpa [Lw] using hw
end PlaceRepresentatives₂
end DerivedPatching

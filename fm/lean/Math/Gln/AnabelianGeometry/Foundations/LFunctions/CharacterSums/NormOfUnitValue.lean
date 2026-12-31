import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.HeckeCharacter

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem card_residueField_eq_pow_deg {F' K' : Type} [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (V : B.HPlace F' K') (hd : 0 < V.deg) :
    Finite (IsLocalRing.ResidueField V.1) ∧
      Nat.card (IsLocalRing.ResidueField V.1) = Fintype.card F' ^ V.deg := by
  classical
  have : Module.Finite F' (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold B.HPlace.deg at hd; omega)
  have : Finite (V.ring ⧸ (V.max).comap V.ring.subtype) := Module.finite_of_finite F'
  let ψ : V.1 → (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    fun r => Submodule.Quotient.mk ⟨(r : K'), r.2⟩
  have hψ : ∀ r s : V.1, ψ r = ψ s ↔ V.1.valuation ((r : K') - s) < 1 := by
    intro r s
    rw [Submodule.Quotient.eq]
    simp [Submodule.mem_comap, B.HPlace.max]
  have hsurj : Function.Surjective (IsLocalRing.residue V.1) := Ideal.Quotient.mk_surjective
  have hres : ∀ r s : V.1, IsLocalRing.residue V.1 r = IsLocalRing.residue V.1 s ↔
      V.1.valuation ((r : K') - s) < 1 := by
    intro r s
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    simp
  let φ : IsLocalRing.ResidueField V.1 → _ := fun y => ψ (Classical.choose (hsurj y))
  have hφ : Function.Bijective φ := by
    constructor
    · intro y z h
      rw [← Classical.choose_spec (hsurj y), ← Classical.choose_spec (hsurj z)]
      exact (hres _ _).2 ((hψ _ _).1 h)
    · intro w
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      refine ⟨IsLocalRing.residue V.1 ⟨a, ha⟩, ?_⟩
      have hc := Classical.choose_spec (hsurj (IsLocalRing.residue V.1 ⟨a, ha⟩))
      exact (hψ _ ⟨a, ha⟩).2 ((hres _ _).1 hc)
  have hcard : Nat.card (IsLocalRing.ResidueField V.1) =
      Nat.card (V.ring ⧸ (V.max).comap V.ring.subtype) := Nat.card_eq_of_bijective φ hφ
  refine ⟨Finite.of_injective φ hφ.1, ?_⟩
  rw [hcard, Module.natCard_eq_pow_finrank (K := F'), Nat.card_eq_fintype_card]
  rfl

theorem exists_const_valuation_norm_sub_lt_one {F' K' : Type} [Field F'] [Fintype F'] [Field K'] [Algebra F' K']
    (V : B.HPlace F' K') (hd : 0 < V.deg) {y : K'} (hy : V.1.valuation y = 1) :
    ∃ c : F'ˣ, V.1.valuation (y ^ ((Fintype.card F' ^ V.deg - 1) / (Fintype.card F' - 1)) -
      algebraMap F' K' (c : F')) < 1 := by
  classical
  obtain ⟨hfin, hcard⟩ := card_residueField_eq_pow_deg V hd
  letI : Fintype (IsLocalRing.ResidueField V.1) := Fintype.ofFinite _
  set q := Fintype.card F' with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  set e := (q ^ V.deg - 1) / (q - 1) with he
  have hdvd : q - 1 ∣ q ^ V.deg - 1 := by
    exact Nat.sub_one_dvd_pow_sub_one q V.deg
  have hemul : e * (q - 1) = q ^ V.deg - 1 := Nat.div_mul_cancel hdvd
  have hyV : y ∈ V.1 := (V.1.valuation_le_one_iff y).1 (le_of_eq hy)
  set yb := IsLocalRing.residue V.1 ⟨y, hyV⟩ with hyb
  have hyb0 : yb ≠ 0 := by
    intro h
    rw [hyb, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h
    simp only at h
    rw [hy] at h
    exact lt_irrefl _ h
  have hcardF : Fintype.card (IsLocalRing.ResidueField V.1) = q ^ V.deg := by
    rw [Fintype.card_eq_nat_card, hcard]
  have ha : (yb ^ e) ^ (q - 1) = 1 := by
    rw [← pow_mul, hemul, ← hcardF]
    exact FiniteField.pow_card_sub_one_eq_one yb hyb0
  let ι : F' →+* IsLocalRing.ResidueField V.1 :=
    (IsLocalRing.residue V.1).comp ((algebraMap F' K').codRestrict V.1.toSubring V.2.1)
  have hι : ∀ c : F', ι c = IsLocalRing.residue V.1 ⟨algebraMap F' K' c, V.2.1 c⟩ := fun c => rfl
  have hιinj : Function.Injective ι := ι.injective
  set R := Polynomial.nthRootsFinset (q - 1) (1 : IsLocalRing.ResidueField V.1) with hR
  have hRcard : R.card ≤ q - 1 := by
    rw [hR, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  set Im := (Finset.univ.filter fun c : F' => c ≠ 0).image ι with hIm
  have hImcard : Im.card = q - 1 := by
    rw [hIm, Finset.card_image_of_injective _ hιinj, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
  have hsub : Im ⊆ R := by
    intro x hx
    rw [hIm, Finset.mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [Finset.mem_filter] at hc
    rw [hR, Polynomial.mem_nthRootsFinset (by omega), ← map_pow, hq,
      FiniteField.pow_card_sub_one_eq_one c hc.2, map_one]
  have hEq : Im = R := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : yb ^ e ∈ R := by
    rw [hR, Polynomial.mem_nthRootsFinset (by omega)]
    exact ha
  rw [← hEq, hIm, Finset.mem_image] at hmem
  obtain ⟨c, hc, hce⟩ := hmem
  rw [Finset.mem_filter] at hc
  refine ⟨Units.mk0 c hc.2, ?_⟩
  have h0 : IsLocalRing.residue V.1 (⟨y, hyV⟩ ^ e - ⟨algebraMap F' K' c, V.2.1 c⟩) = 0 := by
    rw [map_sub, map_pow, ← hyb, ← hι, hce, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
  simpa using h0

theorem existsResidueNorms_holds : ExistsResidueNorms := by
  intro F' K' _ _ _ _ Si y hF hy hSi
  classical
  refine ⟨fun V => if h : V ∉ Si ∧ 0 < V.deg then
    Classical.choose (exists_const_valuation_norm_sub_lt_one V h.2 (hSi V h.1)) else 1, ?_⟩
  intro V hV hd
  simp only [dif_pos (show V ∉ Si ∧ 0 < V.deg from ⟨hV, hd⟩)]
  exact Classical.choose_spec (exists_const_valuation_norm_sub_lt_one V hd (hSi V hV))

end PuncturedLineFrobeniusOrbits
end G
end PadicSections

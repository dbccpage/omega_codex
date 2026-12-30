import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : EisensteinSums.St_bd → PlacesOverLevelProperties → St_pt → InfinitelyManyPrimeNormPlaces → TermLiftsExist → TermsLinearlyIndependent → MultisetSolutionUnique → SeparationAtDegreeOnePlaces → St_sep := by
  intro hbd hov hpt hpm heD hli h3u h5 F K _ _ _ _ _ N S c D n n' hTri hS hc hD H
  obtain ⟨hPr, hFK, M, _, _, _, hGal, hFM, ⟨o⟩, hg⟩ := hTri
  obtain ⟨ov1, ov2, ov3, ov4, ov5⟩ := hov
  have hN0 : N ≠ 0 := hS.1
  have hdM : discr M ≠ 0 := NumberField.discr_ne_zero M
  have hN₁0 : N * (discr M).natAbs ≠ 0 := mul_ne_zero hN0 (Int.natAbs_ne_zero.2 hdM)
  have h6 : (6 : ℤ) ∣ N := dvd_trans (dvd_mul_right _ _) hS.2.1
  have hM6 : 6 * discr M ∣ ((N * (discr M).natAbs : ℕ) : ℤ) := by
    push_cast
    exact mul_dvd_mul h6 ((dvd_abs _ _).2 dvd_rfl)
  have hdiv : N ∣ N * (discr M).natAbs := dvd_mul_right _ _
  generalize N * (discr M).natAbs = N₁ at hN₁0 hM6 hdiv
  have hK6 : 6 * discr K ∣ (N₁ : ℤ) := @ov2 K M _ _ _ _ o.toRingHom.toAlgebra N₁ hM6
  have hF6 : 6 * discr F ∣ (N₁ : ℤ) := ov2 F M N₁ hM6
  obtain ⟨SM, hSM⟩ := ov1 M N₁ hN₁0 hM6
  obtain ⟨S₁, hS₁⟩ := ov1 K N₁ hN₁0 hK6
  obtain ⟨S₀, hS₀⟩ := ov1 F N₁ hN₁0 hF6
  have hsub : S ⊆ S₁ := ov4 K N N₁ S S₁ hS hS₁ hdiv
  have hOv := @ov3 K M _ _ _ _ o.toRingHom.toAlgebra N₁ S₁ SM hS₁ hSM
  have hSt := hg o N₁ S₁ SM hS₁ hSM
  obtain ⟨Dl, hDl, exists_place_above₆, hne⟩ := @heD K M _ _ _ _ o.toRingHom.toAlgebra S S₁ SM hsub hSt hOv
  have hL : IsLiftOfTerms o S SM Dl := fun x u hu => hDl x u hu
  obtain ⟨u₀, hu₀p, hu₀S⟩ := (hpm M).exists_notMem_finset SM
  have hu₀P : HasResidueDegreeOne F u₀ := (hpt F M).2.2.1 u₀ hu₀p
  have hStg : ExcludedPlaceSets N N₁ S S₀ S₁ SM := ⟨hS, hdiv, hS₀, hS₁, hSM⟩
  have key := h5 F K M o N N₁ S S₀ S₁ SM c D n n' Dl u₀ hStg hPr hFM hg hc hD H hL exists_place_above₆ hu₀S hu₀P
  have hLI : LinearIndependent ℂ (fM F SM) :=
    hli F M S₀ SM (hPr N₁ S₀ hS₀) (ov3 F M N₁ S₀ SM hS₀ hSM) (hFM N₁ S₀ SM hS₀ hSM)
  obtain ⟨B₀, ⟨A₀, hA₀, hA₀e⟩, -⟩ := key ∅
  have hfin := (hbd _ _ Dl exists_place_above₆).2 hne (B₀.bind Dl)
  by_contra hcon
  have hfail : ∀ B : Multiset (ShiftedCuspidalTerm S), ∃ v, v ∉ S ∧ HasResidueDegreeOne F v ∧ evO B v ≠ ten (c v) (D v) := by
    intro B
    by_contra hB
    push_neg at hB
    refine hcon ⟨B.map Subtype.val, ?_, fun v hv hp => hB v hv hp⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
    exact y.2 y.1 (Multiset.mem_singleton_self _)
  choose vf hvf using hfail
  obtain ⟨B, ⟨A, hA, hAe⟩, hB⟩ := key (hfin.toFinset.image vf)
  have hBU : B.bind Dl = B₀.bind Dl := h3u _ _ (fM F SM) A A₀ _ _ _ hLI hA hA₀ hAe hA₀e
  have hmem : B ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact hBU
  exact (hvf B).2.2 (hB _ (Finset.mem_image_of_mem vf hmem) (hvf B).1 (hvf B).2.1)

end GeneralLinearForms.Proofs₂.SeparationTheorem

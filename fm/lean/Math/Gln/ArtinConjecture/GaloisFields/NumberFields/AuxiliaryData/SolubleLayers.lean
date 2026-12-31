import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.DerivedSeries

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGaloisProofs.SolvableLayersSL2

noncomputable section

theorem ArtinGalois.BNodes32.layersL_holds : ArtinGalois.BNodes32.LayersL := by
  unfold ArtinGalois.BNodes32.LayersL ArtinGaloisProofs.DataTransportSubfield.LayersL
  intro d1 d2 L0 l3 hL0 hL _ M hM
  obtain ⟨hkM, hMN, m, hm⟩ := hM
  have : FiniteDimensional ℚ L0 := hL0.1
  have : (Gal L0).Normal := normal_gal L0 hL0
  set H : Subgroup AbsGaloisRat := Gal M ⊔ Gal L0 with hHdef
  have hopen : IsOpen (H : Set AbsGaloisRat) :=
    Subgroup.isOpen_mono le_sup_right (IntermediateField.fixingSubgroup_isOpen L0)
  set K0 : Fld := IntermediateField.fixedField H with hK0def
  have e : Gal K0 = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hopen⟩
  have hK0L0 : K0 ≤ L0 := le_of_gal (e ▸ le_sup_right)
  have hKM : K0 ≤ M := le_of_gal (e ▸ le_sup_left)
  refine ⟨K0, le_antisymm (sup_le hKM hkM) (le_of_gal ?_), ?_⟩
  · intro g hg
    rw [gal_sup', e] at hg
    obtain ⟨hgH, hgB⟩ := Subgroup.mem_inf.1 hg
    have hs : g ∈ ((Gal M ⊔ Gal L0 : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := hgH
    rw [Subgroup.mul_normal] at hs
    obtain ⟨h, hh, a, ha, rfl⟩ := hs
    have hhB : h ∈ Gal d2.k' := gal_anti hkM hh
    have haB : a ∈ Gal d2.k' := by
      have := (Gal d2.k').mul_mem ((Gal d2.k').inv_mem hhB) hgB
      simpa using this
    have haN : a ∈ Gal (L0 ⊔ d2.k') := by
      rw [gal_sup']
      exact Subgroup.mem_inf.2 ⟨ha, haB⟩
    exact (Gal M).mul_mem hh (gal_anti hMN haN)
  · unfold ArtinGalois.BEnd.Sol
    refine ⟨?_, ?_⟩
    · rw [hL]
      exact hK0L0.trans (le_sup_left.trans le_sup_left)
    · obtain ⟨n1, h1⟩ := cube_solv
      obtain ⟨n2, h2⟩ := sqrt_solv (l3 : ℚ)
      refine ⟨m + (n1 + n2), ?_⟩
      rw [map_subtype_derived, e, hL, gal_sup', gal_sup']
      have hm' : (Gal M).lowerCentralSeries m ≤ Gal L0 := hm.trans (gal_anti le_sup_left)
      have hA : D H (m + (n1 + n2)) ≤ Gal L0 :=
        (D_antitone H (by omega)).trans (key (Gal M) (Gal L0) m hm')
      have hT : ∀ n, n ≤ m + (n1 + n2) → D H (m + (n1 + n2)) ≤ derivedSeries AbsGaloisRat n := by
        intro n hn
        rw [← D_top]
        exact (D_antitone H hn).trans (D_mono le_top n)
      exact le_inf (le_inf hA ((hT n1 (by omega)).trans h1)) ((hT n2 (by omega)).trans h2)

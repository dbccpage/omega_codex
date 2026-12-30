import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.QuadraticRamification

set_option autoImplicit false
open NumberField
open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10 DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem L1_stable (L0 : Fld) (hL0 : FinGal L0) : ∀ g : AbsGaloisRat, ∀ x ∈ L0 ⊔ cubeRootTwoSplittingField, g x ∈ L0 ⊔ cubeRootTwoSplittingField :=
  sup_stable _ _ (stable_of_finiteGalois L0 hL0) cubeRootTwoSplittingField_stable

theorem L1_fd (L0 : Fld) (hL0 : FinGal L0) : FiniteDimensional ℚ ↥(L0 ⊔ cubeRootTwoSplittingField) := by
  have := hL0.1
  have := finiteDimensional_cubeRootTwoSplittingField
  infer_instance

def d1L (L0 : Fld) (hL0 : FinGal L0) (l3 : ℕ) : I1 where
  Q' := ⊥
  fdQ := inferInstance
  real := fun c _ x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact c.commutes q
  L := L0 ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ)
  fdL := by
    have := L1_fd L0 hL0
    infer_instance
  le := bot_le
  gal := fun g _ x hx => sup_stable _ _ (L1_stable L0 hL0) (map_mem_sqrtField _) g x hx
  cube := le_sup_right.trans le_sup_left

theorem hasL3_A (L0 : Fld) (hL0 : FinGal L0) (l3 : ℕ) (hl : l3.Prime) (hu : UnrIn (L0 ⊔ cubeRootTwoSplittingField) l3)
    (hs : ArtinGalois.Data.sq (l3 : ℚ) ∉ L0 ⊔ cubeRootTwoSplittingField) : ArtinGalois.BNodes31.IsAdjoinSqrtPrime (d1L L0 hL0 l3) :=
  ⟨L0 ⊔ cubeRootTwoSplittingField, l3, hl, hu, le_sup_right, bot_le, fun g _ x hx => L1_stable L0 hL0 g x hx, rfl, hs⟩

theorem exists_datum_totallyReal_subfield (L0 K0 : Fld) (hL0 : FinGal L0) (hK : K0 ≤ L0) (hLay : ArtinGalois.Aut.Layer K0) (l3 : ℕ)
    (hl : l3.Prime) (hu : UnrIn (L0 ⊔ cubeRootTwoSplittingField) l3) (hs : ArtinGalois.Data.sq (l3 : ℚ) ∉ L0 ⊔ cubeRootTwoSplittingField) :
    ∃ d1' : I1, d1'.L ≤ L0 ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ) ∧ d1'.Q' ≤ K0 ∧ ArtinGalois.BEnd.Sol K0 d1'.L ∧
      ArtinGalois.BNodes31.IsAdjoinSqrtPrime d1' := by
  obtain ⟨F0, N, hF0, hreal, hF0K, hsol, hgal⟩ := hLay
  have hKN : K0 ≤ N := hsol.1
  have fdL0 := hL0.1
  have hst1 : ∀ g ∈ CharactersWithLocalConditions.Gal F0, ∀ x ∈ (N ⊓ L0) ⊔ cubeRootTwoSplittingField, g x ∈ (N ⊓ L0) ⊔ cubeRootTwoSplittingField := by
    intro g hg x hx
    have hA : (N ⊓ L0).map (g : Qb →ₐ[ℚ] Qb) ≤ N ⊓ L0 := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨galOver_stable hgal g hg y hy.1, stable_of_finiteGalois L0 hL0 g y hy.2⟩
    have hB := stable_map cubeRootTwoSplittingField_stable g
    have : ((N ⊓ L0) ⊔ cubeRootTwoSplittingField).map (g : Qb →ₐ[ℚ] Qb) ≤ (N ⊓ L0) ⊔ cubeRootTwoSplittingField := by
      rw [IntermediateField.map_sup]; exact sup_le_sup hA hB
    exact this ⟨x, hx, rfl⟩
  have hle1 : (N ⊓ L0) ⊔ cubeRootTwoSplittingField ≤ L0 ⊔ cubeRootTwoSplittingField := sup_le_sup_right inf_le_right _
  have hF0L : F0 ≤ (N ⊓ L0) ⊔ cubeRootTwoSplittingField := (hF0K.trans (le_inf hKN hK)).trans le_sup_left
  let d1' : I1 :=
    { Q' := F0, fdQ := fd_of_le hL0.1 (hF0K.trans hK), real := totReal_of hreal,
      L := (N ⊓ L0) ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ)
      fdL := by
        have : FiniteDimensional ℚ ↥(N ⊓ L0) := fd_of_le hL0.1 inf_le_right
        have := finiteDimensional_cubeRootTwoSplittingField
        infer_instance
      le := hF0L.trans le_sup_left
      gal := fun g hg x hx => by
        have h1 : ((N ⊓ L0) ⊔ cubeRootTwoSplittingField).map (g : Qb →ₐ[ℚ] Qb) ≤ (N ⊓ L0) ⊔ cubeRootTwoSplittingField := by
          rintro _ ⟨y, hy, rfl⟩; exact hst1 g hg y hy
        have h2 : ((N ⊓ L0) ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ)).map (g : Qb →ₐ[ℚ] Qb) ≤
            (N ⊓ L0) ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ) := by
          rw [IntermediateField.map_sup]; exact sup_le_sup h1 (stable_map (map_mem_sqrtField _) g)
        exact h2 ⟨x, hx, rfl⟩
      cube := le_sup_right.trans le_sup_left }
  refine ⟨d1', sup_le_sup_right hle1 _, hF0K, ?_, ?_⟩
  · refine ⟨(le_inf hKN hK).trans (le_sup_left.trans le_sup_left), ?_⟩
    obtain ⟨a, ha⟩ := sol_N hsol
    obtain ⟨b, hb⟩ := cube_der
    refine ⟨a + b + 1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hGq : (g : AbsGaloisRat) ∈ derivedSeries AbsGaloisRat (a + b + 1) :=
      map_derivedSeries_le_derivedSeries (CharactersWithLocalConditions.Gal K0).subtype (a + b + 1) ⟨g, hg, rfl⟩
    show (g : AbsGaloisRat) ∈ ((N ⊓ L0) ⊔ cubeRootTwoSplittingField ⊔ sqrtF (l3 : ℚ)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_sup]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact IntermediateField.fixingSubgroup_antitone inf_le_left
        (ha ⟨g, der_anti (by omega : a ≤ a + b + 1) hg, rfl⟩)
    · exact hb (der_anti (by omega : b ≤ a + b + 1) hGq)
    · exact der_sqrt _ (der_anti (by omega : 1 ≤ a + b + 1) hGq)
  · exact ⟨(N ⊓ L0) ⊔ cubeRootTwoSplittingField, l3, hl, unrIn_mono hle1 hu, le_sup_right, hF0L, hst1, rfl,
      fun h => hs (hle1 h)⟩

end ArtinGaloisProofs.SolvableLayerTower

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.LefschetzTraceInvariance
open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {ι : Type} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{0} R) c}

theorem exists_cycle {i l : ι} (hl : c.next i = l) (x : K.X i) (hx : (K.d i l).hom x = 0) :
    ∃ z, (K.iCycles i).hom z = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _ (K.iCycles_d i l))
    (K.cyclesIsKernel i l hl)) x hx

theorem homologyπ_eq_zero {i j : ι} (hj : c.prev i = j) (z : K.cycles i) :
    (K.homologyπ i).hom z = 0 ↔ ∃ y, (K.d j i).hom y = (K.iCycles i).hom z := by
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ j i)) (K.homologyIsCokernel j i hj)) z hz
    exact ⟨y, by rw [← hy]; exact (ConcreteCategory.congr_hom (K.toCycles_i j i) y).symm⟩
  · rintro ⟨y, hy⟩
    have : (K.toCycles j i).hom y = z := (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
      ((ConcreteCategory.congr_hom (K.toCycles_i j i) y).trans hy)
    rw [← this]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ j i) y

theorem homology_cases {i l : ι} (hl : c.next i = l) (h : K.homology i) :
    ∃ z : K.cycles i, (K.homologyπ i).hom z = h ∧ (K.d i l).hom ((K.iCycles i).hom z) = 0 := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance h
  exact ⟨z, hz, ConcreteCategory.congr_hom (K.iCycles_d i l) z⟩

theorem exactAt_elem {i j l : ι} (hj : c.prev i = j) (hl : c.next i = l) :
    K.ExactAt i ↔ ∀ x, (K.d i l).hom x = 0 → ∃ y, (K.d j i).hom y = x := by
  rw [K.exactAt_iff' j i l hj hl, ShortComplex.moduleCat_exact_iff]
  rfl

theorem subsingleton_homology_iff {i j l : ι} (hj : c.prev i = j) (hl : c.next i = l) :
    Subsingleton (K.homology i) ↔ ∀ x, (K.d i l).hom x = 0 → ∃ y, (K.d j i).hom y = x := by
  rw [← ModuleCat.isZero_iff_subsingleton, ← K.exactAt_iff_isZero_homology, exactAt_elem hj hl]

theorem isIso_homologyMap_iff (f : K ⟶ L) {i j l : ι} (hj : c.prev i = j) (hl : c.next i = l) :
    IsIso (homologyMap f i) ↔
      (∀ x, (K.d i l).hom x = 0 → (∃ z, (L.d j i).hom z = (f.f i).hom x) → ∃ y, (K.d j i).hom y = x) ∧
      (∀ y, (L.d i l).hom y = 0 → ∃ x z, (K.d i l).hom x = 0 ∧ (f.f i).hom x + (L.d j i).hom z = y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have nat : ∀ z : K.cycles i, (homologyMap f i).hom ((K.homologyπ i).hom z) = (L.homologyπ i).hom ((cyclesMap f i).hom z) :=
    fun z => ConcreteCategory.congr_hom (homologyπ_naturality f i) z
  have nati : ∀ z : K.cycles i, (L.iCycles i).hom ((cyclesMap f i).hom z) = (f.f i).hom ((K.iCycles i).hom z) :=
    fun z => ConcreteCategory.congr_hom (cyclesMap_i f i) z
  constructor
  · intro H
    refine ⟨fun x hx hz => ?_, fun y hy => ?_⟩
    · obtain ⟨z, rfl⟩ := exists_cycle hl x hx
      refine (homologyπ_eq_zero hj z).1 (H.1 ?_)
      show (homologyMap f i).hom _ = (homologyMap f i).hom 0
      rw [map_zero, nat, homologyπ_eq_zero hj, nati]
      exact hz
    · obtain ⟨w, rfl⟩ := exists_cycle hl y hy
      obtain ⟨h, hh⟩ := H.2 ((L.homologyπ i).hom w)
      obtain ⟨z, rfl, hz⟩ := homology_cases hl h
      have : (L.homologyπ i).hom (w - (cyclesMap f i).hom z) = 0 := by
        rw [map_sub, ← nat]; exact sub_eq_zero.2 hh.symm
      obtain ⟨u, hu⟩ := (homologyπ_eq_zero hj _).1 this
      exact ⟨_, u, hz, by rw [hu, map_sub, nati, add_sub_cancel]⟩
  · rintro ⟨hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero (homologyMap f i).hom).2 fun h hh => ?_, fun h => ?_⟩
    · obtain ⟨z, rfl, hz⟩ := homology_cases hl h
      rw [nat, homologyπ_eq_zero hj, nati] at hh
      exact (homologyπ_eq_zero hj z).2 (hi _ hz hh)
    · obtain ⟨w, rfl, hw⟩ := homology_cases hl h
      obtain ⟨x, u, hx, hu⟩ := hs _ hw
      obtain ⟨z, rfl⟩ := exists_cycle hl x hx
      refine ⟨(K.homologyπ i).hom z, ?_⟩
      show (homologyMap f i).hom _ = _
      rw [nat, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero hj, map_sub, nati, ← hu]
      exact ⟨-u, by rw [map_neg]; abel⟩

end ArtinAllFieldsProofs.LefschetzTraceInvariance

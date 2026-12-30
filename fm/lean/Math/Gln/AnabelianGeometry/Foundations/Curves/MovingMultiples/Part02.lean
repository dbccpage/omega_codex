import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.DeterminantCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem nonspecial_of_valueMatrix_invertible : NonspecialOfValueMatrixInvertible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hg1 : 1 ≤ C.g := hC.2.2.1
  have hN : ((2 * C.g - 1 : ℕ) : ℤ) = 2 * (C.g : ℤ) - 1 := by omega
  have hsp := hC.2.2.2.2.2.2.2.2.2.2 (2 * C.g - 1)
  rw [hN] at hsp
  obtain ⟨b, hb, hbsp, hli⟩ := exists_linearIndependent Ω ((B.LSp (C.nInf (2 * (C.g : ℤ) - 1)) : Set C.F) ∩ C.F₀)
  rw [← hsp] at hbsp
  have hfd := (hC.2.1.1 (C.nInf (2 * (C.g : ℤ) - 1))).1
  let v : b → B.LSp (C.nInf (2 * (C.g : ℤ) - 1)) := fun i => ⟨i, (hb i.2).1⟩
  have hliv : LinearIndependent Ω v := by
    apply LinearIndependent.of_comp (B.LSp (C.nInf (2 * (C.g : ℤ) - 1))).subtype
    exact hli
  have hfin : Finite b := hliv.finite
  have := Fintype.ofFinite b
  have hcard : Fintype.card b = C.g := by
    have h1 := finrank_span_set_eq_card hli
    rw [hbsp] at h1
    have e := ell_multiple_infinity C hC (2 * (C.g : ℤ) - 1) le_rfl
    unfold Cv.ℓ at e
    rw [Set.toFinset_card] at h1
    omega
  let e : b ≃ Fin C.g := Fintype.equivFinOfCardEq hcard
  let f : Fin C.g → C.F := fun a => ((e.symm a : b) : C.F)
  have hrange : Set.range f = b := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact (e.symm a).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [f]⟩
  have hreg : ∀ a, ∀ V : C.CurvePlace₂, V ≠ C.inf → f a ∈ V.1 := fun a V hV =>
    mem_place_of_mem_riemannRochSpace hF V (hb (e.symm a).2).1 (nInf_apply_of_ne C _ hV)
  refine ⟨f, fun a => ⟨(hb (e.symm a).2).2, (hb (e.symm a).2).1, hreg a⟩,
    hli.comp _ e.symm.injective, fun Q hQ hdet => ?_⟩
  exact ell_eq_zero_of_det_placeValue_ne_zero C hC _ f (by rw [hrange]; exact hbsp) hreg Q hQ hdet

end PadicSections.G.ThetaVarieties

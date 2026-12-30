import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Semicontinuity
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem effective_eq_of_ell_eq_one_of_sub_principal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hunif : ∀ V : C.CurvePlace₂, ∃ t : C.F, B.IsUnif V t) {E E' : C.Dv} (hE : ∀ V, 0 ≤ E V)
    (hE' : ∀ V, 0 ≤ E' V) (hl : C.ℓ E = 1) (hpr : E' - E ∈ B.Prin Ω C.F) : E' = E := by
  obtain ⟨f, hf0, hfd⟩ := hpr
  have hin : B.InL E f := PadicSections.V.inL_of_forall_add_nonneg hfd (fun V => by
    simp only [Finsupp.sub_apply]
    linarith [hE' V])
  have h0 := PadicSections.V.divisor_eq_zero_of_finrank_lSp_eq_one hunif hl hE (Submodule.subset_span hin) hf0 hfd
  exact sub_eq_zero.1 h0

theorem EP_apply_nonneg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (P : Fin C.g → C.CurvePlace₂) (V : C.CurvePlace₂) : 0 ≤ C.PlaceSumDivisor₂ P V := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> omega

theorem exists_sum_single_eq_of_nonneg {α : Type} (n : ℕ) : ∀ (E : α →₀ ℤ), (∀ V, 0 ≤ E V) →
    E.sum (fun _ m => m) = n → ∃ Q : Fin n → α, ∑ j, Finsupp.single (Q j) 1 = E := by
  induction n with
  | zero =>
    intro E hE hs
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    symm
    ext V
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hV
    have hmem : V ∈ E.support := Finsupp.mem_support_iff.2 hV
    unfold Finsupp.sum at hs
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hE W)).1 (by exact_mod_cast hs) V hmem
    exact hV h0
  | succ n ih =>
    intro E hE hs
    have hne : E ≠ 0 := by
      rintro rfl
      simp at hs
      omega
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finsupp.ext h)
    have hpos : 1 ≤ E V := by have := hE V; omega
    have hE' : ∀ W, 0 ≤ (E - Finsupp.single V (1 : ℤ)) W := by
      intro W
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · have := hE W; omega
    have hs' : (E - Finsupp.single V (1 : ℤ)).sum (fun _ m => m) = n := by
      rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hs]
      push_cast
      ring
    obtain ⟨Q', hQ'⟩ := ih _ hE' hs'
    refine ⟨Fin.cons V Q', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hQ']
    abel

end PadicSections.G.ThetaVarieties

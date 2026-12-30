import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.EffectivePushforward
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.DivisorPushforward
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem EP_apply_eq_ite (P : Fin C.g → C.CurvePlace₂) (x : C.CurvePlace₂) (j : Fin C.g) (hu : ∀ i, P i = x → i = j) :
    C.PlaceSumDivisor₂ P x = if x = P j then 1 else 0 := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x = P j
  · rw [if_pos hx, Finset.sum_eq_single j]
    · rw [hx, Finsupp.single_apply, if_pos rfl]
    · intro i _ hij
      rw [Finsupp.single_apply, if_neg]
      intro h; exact hij (hu i h)
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finsupp.single_apply, if_neg]
    intro h; apply hx; rw [← h, hu i h]

theorem tupleDivisor_apply_eq_zero_of_forall_ne (P : Fin C.g → C.CurvePlace₂) (x : C.CurvePlace₂) (hn : ∀ i, P i ≠ x) : C.PlaceSumDivisor₂ P x = 0 := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.single_apply, if_neg (hn i)]

theorem EP_nonneg₂ (P : Fin C.g → C.CurvePlace₂) : 0 ≤ C.PlaceSumDivisor₂ P := by
  unfold Cv.PlaceSumDivisor₂
  exact Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one

theorem mapDomain_EP_eq_of_apply_eq (rp : C.CurvePlace₂ → C.CurvePlace₂) (P Q : Fin C.g → C.CurvePlace₂) (hQ : ∀ j, rp (Q j) = P j) :
    Finsupp.mapDomain rp (C.PlaceSumDivisor₂ Q) = C.PlaceSumDivisor₂ P := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.mapDomain_finsetSum]
  simp only [Finsupp.mapDomain_single, hQ]

theorem mem_range_algebraMap_of_ell_eq_one [IsAlgClosed Ω] (_hF : B.IsFunField Ω C.F) {D : C.Dv} (hD : 0 ≤ D)
    (hl : C.ℓ D = 1) {g : C.F} (hg : g ∈ B.LSp D) : g ∈ Set.range (algebraMap Ω C.F) := by
  have h1 : (1 : C.F) ∈ B.LSp D := by
    have := mem_of_eff (isDivOf_algebraMap_zero₈ (F := C.F) (1 : Ω) one_ne_zero)
      (D := D) (by rw [zero_add]; exact hD)
    rwa [map_one] at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : B.LSp D)
    (fun h => one_ne_zero (congrArg Subtype.val h))).1 hl ⟨g, hg⟩
  have : c • (1 : C.F) = g := congrArg Subtype.val hc
  exact ⟨c, by rw [← this, Algebra.smul_def, mul_one]⟩

theorem torsion_finsupp_eq_zero_of_nsmul_eq_zero {α : Type} {m : ℕ} (hm : m ≠ 0) {D : α →₀ ℤ} (h : m • D = 0) : D = 0 := by
  ext x
  have := congrArg (fun E => E x) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (by exact_mod_cast h') hm
  · simpa using h'

end PadicSections.G.ThetaVarieties

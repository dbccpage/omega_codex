import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_deg_eq_riemannRochSpace_sub_eq_bot (hF : IsFunField k F) (hfin : ∀ D : HDiv k F, FiniteDimensional k (LSp D)) :
    ∀ (n : ℕ) (T : Finset (HDiv k F)), (∀ D ∈ T, Module.finrank k (LSp D) ≤ n) →
      ∃ A : HDiv k F, A.deg = n ∧ ∀ D ∈ T, LSp (D - A) = ⊥ := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT
    refine ⟨0, V.CPMove_deg_zero, fun D hD => ?_⟩
    have := hfin D
    rw [sub_zero]
    exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hT D hD))
  | succ n ih =>
    intro T hT
    let S : Finset (HPlace k F) := T.biUnion (fun D =>
      if h : LSp D ≠ ⊥ then (finite_basePoints hF h).choose else ∅)
    have hinf : Infinite (HPlace k F) := (V.CBaseT_base k F hF).2.2.2.2.1
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
    obtain ⟨A', hA'd, hA'⟩ := ih (T.image (fun D => D - Finsupp.single x 1)) (by
      intro D' hD'
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hD'
      by_cases hb : LSp D ≠ ⊥
      · have hxS : x ∉ (finite_basePoints hF hb).choose := by
          intro hm
          apply hx
          refine Finset.mem_biUnion.2 ⟨D, hD, ?_⟩
          rw [dif_pos hb]; exact hm
        have hlt := (finite_basePoints hF hb).choose_spec x hxS
        have := hfin D
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := hT D hD
        omega
      · push Not at hb
        have hle : LSp (D - Finsupp.single x 1) ≤ LSp D :=
          K.riemannRochSpace_mono₈ (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one))
        rw [hb, le_bot_iff] at hle
        rw [hle, finrank_bot]; omega)
    refine ⟨A' + Finsupp.single x 1, ?_, fun D hD => ?_⟩
    · rw [V.CPMove_deg_add, hA'd, divisor_deg_single₂ hF]; push_cast; ring
    · have := hA' (D - Finsupp.single x 1) (Finset.mem_image_of_mem _ hD)
      have e : D - (A' + Finsupp.single x 1) = D - Finsupp.single x 1 - A' := by abel
      rwa [e]

theorem exists_translate_not_hasNonzeroRiemannRochSpace (hF : IsFunField k F) {BB : HDiv k F} (hBB : IsHalfCanonicalDivisor BB) (T : Finset (HDiv k F))
    (hT : ∀ v ∈ T, v.deg = 0) : ∃ s : HDiv k F, s.deg = 0 ∧ ∀ v ∈ T, ¬ HasNonzeroRiemannRochSpace BB (v + s) := by
  classical
  obtain ⟨g, hfin, hRR, hg0, hBBd⟩ := exists_genus_of_halfCanonical hF hBB
  have hinf : Infinite (HPlace k F) := (V.CBaseT_base k F hF).2.2.2.2.1
  obtain ⟨x0⟩ : Nonempty (HPlace k F) := inferInstance
  let G : HDiv k F := Finsupp.single x0 g
  obtain ⟨A, hAd, hA⟩ := exists_deg_eq_riemannRochSpace_sub_eq_bot hF hfin g.toNat (T.image (fun v => BB + v + G)) (by
    intro D hD
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hD
    have hdeg : (BB + v + G).deg = 2 * g - 1 := by
      rw [V.CPMove_deg_add, V.CPMove_deg_add, hBBd, hT v hv, divisor_deg_single₂ hF]; ring
    have := finrank_riemannRochSpace_of_lt_deg₂ hF hRR hBBd (BB + v + G) (by omega)
    rw [hdeg] at this
    omega)
  refine ⟨G - A, ?_, fun v hv => ?_⟩
  · rw [V.CPMove_deg_sub, divisor_deg_single₂ hF, hAd]; omega
  · unfold HasNonzeroRiemannRochSpace
    have e : BB + (v + (G - A)) = BB + v + G - A := by abel
    rw [e, hA _ (Finset.mem_image_of_mem _ hv)]
    exact fun h => h rfl

end

end G
end PadicSections

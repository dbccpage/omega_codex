import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.PureDivisibility

namespace PadicSections.G.SpanSaturation₂

open PadicSections.G.PureSubgroupDivisibility

theorem span_sat {l N : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module.Finite ℤ H]
    [Module.IsTorsionFree ℤ H] (r : H →+ (Fin N → ℤ_[l]))
    (hr : ∀ u, (∀ i, (l : ℤ_[l]) ∣ r u i) → ∃ u', u = l • u') (v : Fin N → ℤ_[l])
    (hv : (l : ℤ_[l]) • v ∈ Submodule.span ℤ_[l] (Set.range r)) :
    v ∈ Submodule.span ℤ_[l] (Set.range r) := by
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := H)
  have hspan : Submodule.span ℤ_[l] (Set.range r) =
      Submodule.span ℤ_[l] (Set.range (fun j => r (b j))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [← b.sum_repr h, map_sum]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[l]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩)
  rw [hspan] at hv ⊢
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[l]).mp hv
  let a : Fin k → ℤ := fun j => ((PadicInt.toZMod (c j)).val : ℤ)
  have hat : ∀ j, (a j : ℤ_[l]) = ((PadicInt.toZMod (c j)).val : ℤ_[l]) := fun j => by
    simp [a]
  have ha : ∀ i, (l : ℤ_[l]) ∣ r (∑ j, a j • b j) i := by
    intro i
    rw [r_sum]
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
    have e : ∑ j, (a j : ℤ_[l]) * r (b j) i =
        (l : ℤ_[l]) * v i - ∑ j, (c j - (a j : ℤ_[l])) * r (b j) i := by
      rw [← hci]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine dvd_sub (dvd_mul_right _ _) (Finset.dvd_sum fun j _ => ?_)
    apply Dvd.dvd.mul_right
    rw [hat]
    exact dvd_sub_val (c j)
  have hd := pure_dvd r hr b b.linearIndependent (fun w _ => by rw [b.span_eq]; trivial) a ha
  have hcd : ∀ j, ∃ d : ℤ_[l], c j = (l : ℤ_[l]) * d := fun j => by
    obtain ⟨e, he⟩ := hd j
    obtain ⟨f, hf⟩ := dvd_sub_val (c j)
    refine ⟨f + e, ?_⟩
    have hae : (a j : ℤ_[l]) = (l : ℤ_[l]) * e := by rw [he]; push_cast; ring
    have ht := hat j
    linear_combination hf - ht + hae
  choose d hd' using hcd
  have hl0 : (l : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have h0 : (l : ℤ_[l]) • (v - ∑ j, d j • r (b j)) = 0 := by
    rw [smul_sub, ← hc, Finset.smul_sum]
    simp_rw [hd', mul_smul, sub_self]
  have h1 : v - ∑ j, d j • r (b j) = 0 := by
    funext i
    have := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hl0
  rw [sub_eq_zero.mp h1]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

end PadicSections.G.SpanSaturation₂

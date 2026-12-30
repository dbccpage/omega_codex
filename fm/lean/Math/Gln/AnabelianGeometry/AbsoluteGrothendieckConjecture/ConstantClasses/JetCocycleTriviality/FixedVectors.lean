import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.SubspaceDescent

namespace AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix PowerSeries
noncomputable section

variable {K : Type} [Field K] [CharZero K] {V : Type} [AddCommGroup V] [Module K⟦X⟧ V]

open Classical in
theorem exists_eq_sum_C_smul_of_card_le (Θ : V →ₗ[K⟦X⟧] V) {N : ℕ} (v : Fin N → V) (w : Fin N → ℕ)
    (hv2 : ∀ l, Θ (v l) = (w l : K⟦X⟧) • v l) (u : V) (hu : Θ u = u) : ∀ (n : ℕ) (x : Fin N → K),
    u = ∑ l, (C (x l) : K⟦X⟧) • v l → (Finset.univ.filter fun l => w l ≠ 1 ∧ x l ≠ 0).card ≤ n →
    ∃ x : Fin N → K, (∀ l, w l ≠ 1 → x l = 0) ∧ u = ∑ l, (C (x l) : K⟦X⟧) • v l := by
  intro n
  induction n with
  | zero =>
    intro x hx hn
    refine ⟨x, fun l hl => ?_, hx⟩
    by_contra h
    have := Finset.card_pos.mpr
      ⟨l, (Finset.mem_filter (p := fun l => w l ≠ 1 ∧ x l ≠ 0)).mpr ⟨Finset.mem_univ l, hl, h⟩⟩
    omega
  | succ n ih =>
    intro x hx hn
    by_cases h : ∀ l, w l ≠ 1 → x l = 0
    · exact ⟨x, h, hx⟩
    push Not at h
    obtain ⟨l0, h1, h2⟩ := h
    have ht : (1 : K) - w l0 ≠ 0 := sub_ne_zero.mpr fun h => h1 (by exact_mod_cast h.symm)
    refine ih (fun l => (1 - (w l0 : K))⁻¹ * (x l * (w l - w l0))) ?_ ?_
    · have e1 : (C ((1 : K) - w l0) : K⟦X⟧) • u = ∑ l, (C (x l * (w l - w l0)) : K⟦X⟧) • v l := by
        rw [map_sub, map_one, sub_smul, one_smul]
        nth_rewrite 1 [← hu]
        rw [hx, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hv2, smul_smul, smul_smul, ← sub_smul]
        congr 1
        simp only [map_mul, map_sub, map_natCast]; ring
      have e2 : u = (C ((1 : K) - w l0)⁻¹ : K⟦X⟧) • (C ((1 : K) - w l0) : K⟦X⟧) • u := by
        rw [smul_smul, ← map_mul, inv_mul_cancel₀ ht, map_one, one_smul]
      rw [e2, e1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, ← map_mul]
    · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
      refine (Finset.ssubset_iff_of_subset fun l hl => ?_).mpr ⟨l0, by simp [h1, h2], by simp⟩
      obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, h3, fun h => h4 (by simp [h])⟩

def weightOneCoordinates {m N : ℕ} (e : Fin m → V) (v : Fin N → V) (w : Fin N → ℕ) : Submodule K (Fin N → K) where
  carrier := {x | (∀ l, w l ≠ 1 → x l = 0) ∧
    ∃ f : Fin m → K⟦X⟧, ∑ i, f i • e i = ∑ l, (C (x l) : K⟦X⟧) • v l}
  zero_mem' := ⟨fun _ _ => rfl, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨h1, f, hf⟩ ⟨h2, g, hg⟩
    refine ⟨fun l hl => by simp [h1 l hl, h2 l hl], f + g, ?_⟩
    simp [add_smul, Finset.sum_add_distrib, hf, hg]
  smul_mem' := by
    rintro t x ⟨h1, f, hf⟩
    refine ⟨fun l hl => by simp [h1 l hl], fun i => C t * f i, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, ← Finset.smul_sum, hf]

end
end AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.ThetaVarieties

open Classical

def ResidueExtendedByZero {Ω : Type} [Field Ω] (s : Sp Ω) (a : Ω) : Ω :=
  if h : a ∈ s.w then s.ρ ⟨a, h⟩ else 0

theorem residueExtendedByZero_of {Ω : Type} [Field Ω] (s : Sp Ω) {a : Ω} (h : a ∈ s.w) :
    ResidueExtendedByZero s a = s.ρ ⟨a, h⟩ := by
  unfold ResidueExtendedByZero; rw [dif_pos h]

theorem residueExtendedByZero_zero {Ω : Type} [Field Ω] (s : Sp Ω) : ResidueExtendedByZero s 0 = 0 := by
  rw [residueExtendedByZero_of s s.w.zero_mem]; exact map_zero s.ρ

theorem residueExtendedByZero_one {Ω : Type} [Field Ω] (s : Sp Ω) : ResidueExtendedByZero s 1 = 1 := by
  rw [residueExtendedByZero_of s s.w.one_mem]; exact map_one s.ρ

theorem exists_integral_basis_linearIndependent_residue {Ω : Type} [Field Ω] (s : Sp Ω) {κ : Type} [Fintype κ] :
    ∀ (n : ℕ) (W : Submodule Ω (κ → Ω)), Module.finrank Ω W = n →
    ∃ (d : ℕ) (r : Fin d → κ → Ω), Submodule.span Ω (Set.range r) = W ∧ LinearIndependent Ω r ∧
      (∀ i j, r i j ∈ s.w) ∧ LinearIndependent Ω (fun i j => ResidueExtendedByZero s (r i j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW
  by_cases hbot : W = ⊥
  · subst hbot
    exact ⟨0, Fin.elim0, by simp, linearIndependent_empty_type, fun i => i.elim0,
      linearIndependent_empty_type⟩
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hne : ∃ j, x j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  obtain ⟨j0, hj0⟩ := hne
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => s.w.valuation (x j))
    ⟨j0, Finset.mem_univ _⟩
  have hxk : x k ≠ 0 := by
    intro h0
    have := hk j0 (Finset.mem_univ _)
    rw [h0, Valuation.map_zero] at this
    exact hj0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  set b : κ → Ω := (x k)⁻¹ • x with hb
  have hbk : b k = 1 := by simp [b, hxk]
  have hbw : ∀ j, b j ∈ s.w := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [b, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 (by simpa using hxk)), mul_one]
    exact hk j (Finset.mem_univ _)
  let π : (κ → Ω) →ₗ[Ω] Ω := LinearMap.proj k
  have hπ : ∀ y, π y = y k := fun _ => rfl
  let W₁ := W ⊓ LinearMap.ker π
  have hbW : b ∈ W := W.smul_mem _ hxW
  have hlt : Module.finrank Ω W₁ < n := by
    rw [← hW]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro h
    have h1 : b ∈ W₁ := h ▸ hbW
    have h2 := h1.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, hπ, hbk] at h2
    exact one_ne_zero h2
  obtain ⟨d, r', hsp, hli, hw, hlr⟩ := ih _ hlt W₁ rfl
  have hr'W : ∀ i, r' i ∈ W₁ := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hr'k : ∀ i, r' i k = 0 := fun i => by
    have := (hr'W i).2
    rwa [SetLike.mem_coe, LinearMap.mem_ker, hπ] at this
  refine ⟨d + 1, Fin.cons b r', ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hbW
      · simpa using (hr'W i).1
    · intro y hy
      have hy1 : y - (y k) • b ∈ W₁ := ⟨W.sub_mem hy (W.smul_mem _ hbW), by
        rw [SetLike.mem_coe, LinearMap.mem_ker, hπ]; simp [hbk]⟩
      rw [← hsp] at hy1
      have e : y = (y k) • b + (y - (y k) • b) := by abel
      rw [e]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)) ?_
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩) hy1
  · rw [linearIndependent_fin_cons]
    refine ⟨hli, ?_⟩
    intro hmem
    rw [hsp] at hmem
    have h2 := hmem.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, hπ, hbk] at h2
    exact one_ne_zero h2
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hbw j
    · simpa using hw i j
  · have he : (fun i j => ResidueExtendedByZero s ((Fin.cons b r' : Fin (d + 1) → κ → Ω) i j)) =
        (Fin.cons (fun j => ResidueExtendedByZero s (b j)) (fun i j => ResidueExtendedByZero s (r' i j)) :
          Fin (d + 1) → κ → Ω) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [he, linearIndependent_fin_cons]
    refine ⟨hlr, ?_⟩
    intro hmem
    have hsub : Submodule.span Ω (Set.range fun i j => ResidueExtendedByZero s (r' i j)) ≤
        LinearMap.ker π := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hπ]
      show ResidueExtendedByZero s (r' i k) = 0
      rw [hr'k, residueExtendedByZero_zero]
    have h2 := hsub hmem
    rw [LinearMap.mem_ker, hπ] at h2
    change ResidueExtendedByZero s (b k) = 0 at h2
    rw [hbk, residueExtendedByZero_one] at h2
    exact one_ne_zero h2

end PadicSections.G.ThetaVarieties

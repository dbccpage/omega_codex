import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable (p : ℕ) [Fact p.Prime]

open Classical in
def vectorSupportFinset {J : Type} [Fintype J] (c : J → ℂ_[p]) : Finset J :=
  Finset.univ.filter fun j => c j ≠ 0

open Classical in
theorem mem_vectorSupportFinset {J : Type} [Fintype J] (c : J → ℂ_[p]) (j : J) :
    j ∈ vectorSupportFinset p c ↔ c j ≠ 0 := by
  simp [vectorSupportFinset]

theorem vectorSupportFinset_empty {J : Type} [Fintype J] (c : J → ℂ_[p])
    (h : (vectorSupportFinset p c).card = 0) : c = 0 := by
  funext j
  by_contra hj
  have : j ∈ vectorSupportFinset p c := (mem_vectorSupportFinset p c j).2 hj
  rw [Finset.card_eq_zero] at h
  simp [h] at this

theorem padicInertiaSubgroup_smul_zero₃ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 := by
  exact smul_zero σ

theorem padicInertiaSubgroup_smul_one₂ (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 := by
  exact smul_one σ

theorem mem_span_fixed_of_card_support_le (J : Type) [Fintype J] [DecidableEq J] (G : Subgroup (padicInertiaSubgroup p))
    (S : Submodule ℂ_[p] (J → ℂ_[p]))
    (hS : ∀ σ ∈ G, ∀ c ∈ S, (fun j => σ • c j) ∈ S) :
    ∀ n : ℕ, ∀ c ∈ S, (vectorSupportFinset p c).card ≤ n →
      c ∈ Submodule.span ℂ_[p] {y | y ∈ S ∧ ∀ σ ∈ G, ∀ j, σ • y j = y j} := by
  intro n
  induction n with
  | zero =>
    intro c _ hc
    rw [vectorSupportFinset_empty p c (Nat.le_zero.1 hc)]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro c hcS hc
    by_cases hc0 : c = 0
    · rw [hc0]; exact Submodule.zero_mem _
    classical
    have hex : ∃ k, ∃ d, d ∈ S ∧ d ≠ 0 ∧ vectorSupportFinset p d ⊆ vectorSupportFinset p c ∧
        (vectorSupportFinset p d).card = k := ⟨_, c, hcS, hc0, subset_rfl, rfl⟩
    obtain ⟨d, hdS, hd0, hdc, hdk⟩ := Nat.find_spec hex
    have hmin : ∀ d', d' ∈ S → d' ≠ 0 → vectorSupportFinset p d' ⊆ vectorSupportFinset p c →
        Nat.find hex ≤ (vectorSupportFinset p d').card :=
      fun d' h1 h2 h3 => Nat.find_min' hex ⟨d', h1, h2, h3, rfl⟩
    obtain ⟨j0, hj0⟩ : ∃ j0, d j0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (funext h)
    set e : J → ℂ_[p] := (d j0)⁻¹ • d with he
    have heS : e ∈ S := S.smul_mem _ hdS
    have hej : ∀ j, e j = (d j0)⁻¹ * d j := fun j => rfl
    have he1 : e j0 = 1 := by rw [hej]; exact inv_mul_cancel₀ hj0
    have hesupp : ∀ j, e j ≠ 0 ↔ d j ≠ 0 := by
      intro j
      rw [hej]
      exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (inv_ne_zero hj0) h⟩
    have hfix : ∀ σ ∈ G, ∀ j, σ • e j = e j := by
      intro σ hσ
      set f : J → ℂ_[p] := (fun j => σ • e j) - e with hf
      have hfS : f ∈ S := S.sub_mem (hS σ hσ e heS) heS
      have hfsub : vectorSupportFinset p f ⊆ (vectorSupportFinset p d).erase j0 := by
        intro j hj
        rw [mem_vectorSupportFinset] at hj
        rw [Finset.mem_erase, mem_vectorSupportFinset]
        refine ⟨?_, ?_⟩
        · rintro rfl
          apply hj
          simp only [hf, Pi.sub_apply, he1, padicInertiaSubgroup_smul_one₂, sub_self]
        · intro hdj
          apply hj
          have : e j = 0 := by
            by_contra h'
            exact ((hesupp j).1 h') hdj
          simp only [hf, Pi.sub_apply, this, padicInertiaSubgroup_smul_zero₃, sub_self]
      by_contra hne
      push Not at hne
      obtain ⟨j, hj⟩ := hne
      have hf0 : f ≠ 0 := by
        intro h0
        apply hj
        have := congrFun h0 j
        simp only [hf, Pi.sub_apply, Pi.zero_apply] at this
        exact sub_eq_zero.1 this
      have h1 := hmin f hfS hf0 (hfsub.trans ((Finset.erase_subset _ _).trans hdc))
      have h2 := Finset.card_le_card hfsub
      have hj0m : j0 ∈ vectorSupportFinset p d := (mem_vectorSupportFinset p d j0).2 hj0
      rw [Finset.card_erase_of_mem hj0m, hdk] at h2
      have hpos : 0 < Nat.find hex := by
        rw [← hdk]; exact Finset.card_pos.2 ⟨j0, hj0m⟩
      omega
    have heW : e ∈ Submodule.span ℂ_[p] {y | y ∈ S ∧ ∀ σ ∈ G, ∀ j, σ • y j = y j} :=
      Submodule.subset_span ⟨heS, hfix⟩
    set r : J → ℂ_[p] := c - c j0 • e with hr
    have hrS : r ∈ S := S.sub_mem hcS (S.smul_mem _ heS)
    have hj0c : j0 ∈ vectorSupportFinset p c := hdc ((mem_vectorSupportFinset p d j0).2 hj0)
    have hrsub : vectorSupportFinset p r ⊆ (vectorSupportFinset p c).erase j0 := by
      intro j hj
      rw [mem_vectorSupportFinset] at hj
      rw [Finset.mem_erase, mem_vectorSupportFinset]
      refine ⟨?_, ?_⟩
      · rintro rfl
        apply hj
        simp only [hr, Pi.sub_apply, Pi.smul_apply, he1, smul_eq_mul, mul_one, sub_self]
      · intro hcj
        apply hj
        have hdj : d j = 0 := by
          by_contra h'
          exact ((mem_vectorSupportFinset p c j).1 (hdc ((mem_vectorSupportFinset p d j).2 h'))) hcj
        have : e j = 0 := by rw [hej, hdj, mul_zero]
        simp only [hr, Pi.sub_apply, Pi.smul_apply, this, hcj, smul_eq_mul, mul_zero, sub_self]
    have hrc : (vectorSupportFinset p r).card ≤ n := by
      have := Finset.card_le_card hrsub
      rw [Finset.card_erase_of_mem hj0c] at this
      omega
    have hrW := ih r hrS hrc
    have : c = r + c j0 • e := by rw [hr]; abel
    rw [this]
    exact Submodule.add_mem _ hrW (Submodule.smul_mem _ _ heW)

theorem stableSubspaceSpannedByFixed_holds : stableSubspaceSpannedByFixed p := by
  intro J _ _ G S hS c hc
  have hW := mem_span_fixed_of_card_support_le p J G S hS _ c hc le_rfl
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hW
  exact ⟨n, fun l => (g l : J → ℂ_[p]), f, fun l => (g l).2, hfg.symm⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.Mx
open ArtinSoluble.C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K 𝕂 κ : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [NormedField 𝕂] [Field κ] [Fintype κ] [CharP κ p]

theorem digits {A : Type} {S : Subring 𝕂} (hS : IsClosed (S : Set 𝕂)) {π : 𝕂} (hπ : π ∈ S) (lt : ‖π‖ < 1) (g : A → 𝕂) (le : ∀ a, ‖g a‖ ≤ 1)
    (h : ∀ a, ∃ t ∈ S, ∃ b, g a - t = π * g b) (a) : g a ∈ S := by
  have (n : ℕ) : ∃ t ∈ S, ‖g a - t‖ ≤ ‖π‖ ^ n := by
    induction n generalizing a with
    | zero => exact ⟨0, S.zero_mem, by simpa using le a⟩
    | succ n ih =>
      obtain ⟨t, ht, b, e⟩ := h a
      obtain ⟨s, hs, k⟩ := ih b
      exact ⟨t + π * s, add_mem ht (mul_mem hπ hs), by rw [← sub_sub, e, ← mul_sub, norm_mul, pow_succ']; gcongr⟩
  refine hS.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε lt
  exact (this n).imp fun t h => ⟨h.1, by rw [dist_eq_norm]; exact h.2.trans_lt hn⟩

open Polynomial in
theorem all_roots {A : Type} {q : ℕ} (hq : 1 < q) (c : Nat.card A = q) {g : A → 𝕂} (inj : Injective g) (h : ∀ a, g a ^ q = g a) {t : 𝕂}
    (ht : t ^ q = t) : t ∈ Set.range g := by
  have m {t : 𝕂} (ht : t ^ q = t) : t ∈ (X ^ q - X : 𝕂[X]).rootSet 𝕂 := mem_rootSet.2 ⟨FiniteField.X_pow_card_sub_X_ne_zero 𝕂 hq, by simp [ht]⟩
  refine (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 fun a => m (h a)) ?_).ge (m ht)
  rw [Set.ncard_range_of_injective inj, c]
  exact (ncard_rootSet_le _ _).trans (FiniteField.X_pow_card_sub_X_natDegree_eq 𝕂 hq).le

theorem unif_f {U : Unif p K} (hU : U.π = p) : U.f = Module.finrank ℚ_[p] K := by
  have := U.norm_pow
  rw [hU, LF.norm_p, inv_pow, inv_mul_eq_one₀ (by simp [hp.out.ne_zero])] at this
  exact Nat.pow_right_injective hp.out.two_le (by exact_mod_cast this.symm)

open WittVector in
theorem exists_witt {U : Unif p K} (hU : U.π = p) (c : Fintype.card κ = p ^ U.f) (φ : K →+* 𝕂) (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (ψ : WittVector p κ →+* 𝕂) (hψ : ∀ a, ‖ψ a‖ ≤ 1) : ∃ j : WittVector p κ →+* K, Set.range j = {a | ‖a‖ ≤ 1} ∧ ∀ a, φ (j a) = ψ a := by
  have lt : ‖(p : 𝕂)‖ < 1 := by rw [← map_natCast φ, hφ]; exact LF.norm_p_lt p K
  have hq := Nat.one_lt_pow (LF.f_pos U).ne' hp.out.one_lt
  have te (a : κ) : ψ (teichmuller p a) ^ p ^ U.f = ψ (teichmuller p a) := by rw [← map_pow, ← map_pow, ← c, FiniteField.pow_card]
  have co (a b : WittVector p κ) : (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := map_sub constantCoeff a b
  have h1 := digits (S := φ.range) (by
    have := FiniteDimensional.complete ℚ_[p] K
    exact (AddMonoidHomClass.isometry_of_norm φ hφ).isClosedEmbedding.isClosed_range) (natCast_mem _ p) lt ψ hψ fun a => by
      obtain ⟨t, ht⟩ := all_roots hq (LF.card_digits U) (φ.injective.comp Subtype.val_injective) (fun t => by simp [← map_pow, t.2]) (te (a.coeff 0))
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero (a - teichmuller p (a.coeff 0))).2 (by simp [co]))
      exact ⟨_, ⟨t, ht⟩, b, by simpa using congrArg ψ hb⟩
  have cl : IsClosed (Set.range ψ) := by
    let _ : TopologicalSpace κ := ⊥
    have : DiscreteTopology κ := ⟨rfl⟩
    rw [← Surjective.range_comp (f := mk p) fun a => ⟨a.coeff, rfl⟩]
    refine (isCompact_range (Metric.continuous_iff'.2 fun x ε hε => ?_)).isClosed
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε lt
    filter_upwards [set_pi_mem_nhds (s := fun i => {x i}) (x := x) (Set.finite_Iio n) (by simp)] with y hy
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1
      ((mem_span_p_pow_iff_le_coeff_eq_zero (mk p y - mk p x) n).2 (le_coeff_eq_iff_le_sub_coeff_eq_zero.1 hy))
    rw [dist_eq_norm, comp_apply, comp_apply, ← map_sub, hb, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hψ b)).trans_lt hn
  have h2 := digits (S := ψ.range) cl (natCast_mem _ p) lt (fun a : {a : K // ‖a‖ ≤ 1} => φ a) (fun a => (hφ a).trans_le a.2) fun a => by
    obtain ⟨t, ⟨ht, k⟩, -⟩ := LF.existsUnique_digit U a.2
    obtain ⟨s, hs⟩ := all_roots (t := φ t) hq (Nat.card_eq_fintype_card.trans c) (g := fun a => ψ (teichmuller p a)) (fun a b e => by_contra fun ne =>
      ((isUnit_of_coeff_zero_ne_zero (teichmuller p a - teichmuller p b) (by simpa [co, sub_eq_zero])).map ψ).ne_zero
        (by rw [map_sub]; exact sub_eq_zero.2 e)) te (by rw [← map_pow, ht])
    refine ⟨_, ⟨_, hs⟩, ⟨(a - t) / U.π, ?_⟩, ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ (U.max _ k) (norm_nonneg _)
    · rw [← map_natCast φ, ← map_mul, ← hU, mul_div_cancel₀ _ U.ne, map_sub]
  choose j hj using h1
  refine ⟨⟨⟨⟨j, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, (Set.range_subset_iff.2 fun a => ?_).antisymm
    fun a ha => (h2 ⟨a, ha⟩).imp fun b e => φ.injective ((hj b).trans e), hj⟩
  iterate 4 exact φ.injective (by simp [hj])
  exact (hφ (j a)).ge.trans (hj a ▸ hψ a)

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.Mx

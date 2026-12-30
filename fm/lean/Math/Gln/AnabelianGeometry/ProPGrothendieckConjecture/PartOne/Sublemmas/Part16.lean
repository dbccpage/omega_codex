import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open Polynomial IntermediateField Module
section
variable {κ E : Type} [Field κ] [Field E] [Algebra κ E]
theorem isTranscendenceBasis_unit_of_isAlgebraic {x : E} (tx : Transcendental κ x) (ax : Algebra.IsAlgebraic κ⟮x⟯ E) : IsTranscendenceBasis κ (fun _ : Unit => x) :=
  (algebraicIndependent_unique_type_iff.2 tx).isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Set.range_const]
    exact isAlgebraic_adjoin_iff_top.1 ax)
theorem d3_fd (fg : (⊤ : IntermediateField κ E).FG) {x : E} (tx : Transcendental κ x) (ax : Algebra.IsAlgebraic κ⟮x⟯ E) {s : E} (ts : Transcendental κ s) : Module.Finite κ⟮s⟯ E := by
  have : Algebra.EssFiniteType κ E := fg_top_iff.1 fg
  have : Algebra.EssFiniteType κ⟮s⟯ E := Algebra.EssFiniteType.of_comp κ κ⟮s⟯ E
  have hs : IsTranscendenceBasis κ (fun _ : Unit => s) :=
    (algebraicIndependent_unique_type_iff.2 ts).isTranscendenceBasis_of_trdeg_le_of_finite ((isTranscendenceBasis_unit_of_isAlgebraic tx ax).cardinalMk_eq_trdeg ▸ le_rfl)
  have : Algebra.IsAlgebraic κ⟮s⟯ E := by
    have := hs.isAlgebraic_field
    rwa [Set.range_const] at this
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem d3_rel {y z : E} (h : IsAlgebraic κ⟮y⟯ z) : ∃ p : κ[X][X], p ≠ 0 ∧ eval₂ (aeval y : κ[X] →ₐ[κ] E).toRingHom z p = 0 := by
  obtain ⟨P, P0, hP⟩ := isAlgebraic_adjoin_iff.1 h
  have sj : ∀ a : Algebra.adjoin κ {y}, ∃ f : κ[X], aeval y f = a.1 := fun a => by
    obtain ⟨w, hw⟩ := a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    exact hw
  choose σ hσ using sj
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (σ (P.coeff i)) * X ^ i, fun o => ?_, ?_⟩
  · have c : (∑ i ∈ Finset.range (P.natDegree + 1), C (σ (P.coeff i)) * X ^ i).coeff P.natDegree = σ P.leadingCoeff := by
      rw [finsetSum_coeff, Finset.sum_eq_single P.natDegree]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
        rfl
      · intro j _ ne
        rw [coeff_C_mul, coeff_X_pow, if_neg ne.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h
    rw [o, coeff_zero] at c
    have := hσ P.leadingCoeff
    rw [← c, map_zero] at this
    exact P0 (leadingCoeff_eq_zero.1 (Subtype.ext this.symm))
  · rw [eval₂_finsetSum]
    rw [aeval_eq_sum_range] at hP
    rw [← hP]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Algebra.smul_def]
    exact congrArg (· * _) (hσ _)
theorem exists_separating_element₂ [PerfectField κ] (fg : (⊤ : IntermediateField κ E).FG) {x : E} (tx : Transcendental κ x) (ax : Algebra.IsAlgebraic κ⟮x⟯ E) : ∃ u : E, Algebra.IsSeparable κ⟮u⟯ E := by
  have : Algebra.EssFiniteType κ E := fg_top_iff.1 fg
  obtain ⟨B, hB, sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField κ E
  have c := hB.cardinalMk_eq (isTranscendenceBasis_unit_of_isAlgebraic tx ax)
  rw [Cardinal.mk_coe_finset, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_inj] at c
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 c
  exact ⟨u, Finset.coe_singleton u ▸ sep⟩
variable (p : ℕ) [hp : Fact p.Prime] [CharP E p]
theorem d3_in (w : E) : w ^ p ∈ (frobenius E p).fieldRange := ⟨w, rfl⟩
theorem isIntegral_frobenius_fieldRange (w : E) : IsIntegral (frobenius E p).fieldRange w :=
  ⟨X ^ p - C ⟨w ^ p, d3_in p w⟩, monic_X_pow_sub_C _ hp.out.ne_zero, by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_self _⟩
theorem d3_top [IsAlgClosed κ] {u : E} [Algebra.IsSeparable κ⟮u⟯ E] : (frobenius E p).fieldRange⟮u⟯ = ⊤ := by
  have : CharP κ⟮u⟯ p := (RingHom.charP_iff (algebraMap κ⟮u⟯ E) (algebraMap κ⟮u⟯ E).injective p).2 inferInstance
  have : ExpChar κ⟮u⟯ p := .prime hp.out
  have h := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := κ⟮u⟯) (E := E) p 1 (v := id) (by simp)
  have pl : ∀ f : κ[X], aeval u f ∈ (frobenius E p).fieldRange⟮u⟯ := fun f => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff i) hp.out.pos
    rw [Algebra.smul_def, ← hc, map_pow]
    exact mul_mem (IntermediateField.algebraMap_mem _ (⟨_, d3_in p _⟩ : (frobenius E p).fieldRange)) (pow_mem (mem_adjoin_simple_self _ u) i)
  refine eq_top_iff.2 fun a _ => ?_
  have ha : a ∈ Submodule.span κ⟮u⟯ (Set.range fun v : E => id v ^ p ^ 1) := h ▸ Submodule.mem_top
  clear h
  rename_i x
  clear x
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, rfl⟩ := h
    rw [pow_one]
    exact IntermediateField.algebraMap_mem _ (⟨_, d3_in p w⟩ : (frobenius E p).fieldRange)
  | zero => exact zero_mem _
  | add a c _ _ h h' => exact add_mem h h'
  | smul r a _ h =>
    obtain ⟨f, g, e⟩ := (mem_adjoin_simple_iff κ r.1).1 r.2
    rw [Algebra.smul_def, show algebraMap κ⟮u⟯ E r = r.1 from rfl, e]
    exact mul_mem (div_mem (pl f) (pl g)) h
theorem adjoin_frobenius_eq_top_of_not_pow {u s : E} (hu : (frobenius E p).fieldRange⟮u⟯ = ⊤) (hs : ∀ h, h ^ p ≠ s) : (frobenius E p).fieldRange⟮s⟯ = ⊤ := by
  have rt : ∀ w : E, aeval w (X ^ p - C (⟨w ^ p, d3_in p w⟩ : (frobenius E p).fieldRange)) = 0 := fun w => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have du : finrank (frobenius E p).fieldRange E ≤ p := by
    rw [← finrank_top', ← hu, adjoin.finrank (isIntegral_frobenius_fieldRange p u)]
    exact (natDegree_le_of_dvd (minpoly.dvd _ u (rt u)) (X_pow_sub_C_ne_zero hp.out.pos _)).trans (natDegree_X_pow_sub_C).le
  have ds : finrank (frobenius E p).fieldRange (frobenius E p).fieldRange⟮s⟯ = p := by
    rw [adjoin.finrank (isIntegral_frobenius_fieldRange p s), ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out fun b o => ?_) (rt s) (monic_X_pow_sub_C _ hp.out.ne_zero), natDegree_X_pow_sub_C]
    obtain ⟨c, hc⟩ := b.2
    have := frobenius_inj E p (show frobenius E p b.1 = frobenius E p s from congrArg Subtype.val o)
    exact hs c (hc.trans this)
  have : FiniteDimensional (frobenius E p).fieldRange (⊤ : IntermediateField (frobenius E p).fieldRange E) := hu ▸ adjoin.finiteDimensional (isIntegral_frobenius_fieldRange p u)
  exact eq_of_le_of_finrank_le le_top (by rw [finrank_top', ds]; exact du)
theorem linearIndependent_basis_pow_char {s : E} (ht : (frobenius E p).fieldRange⟮s⟯ = ⊤) {ι : Type} [Fintype ι] (z : Basis ι κ⟮s⟯ E) : LinearIndependent κ⟮s⟯ fun i => z i ^ p := by
  have : Module.Finite κ⟮s⟯ E := .of_basis z
  set S := Submodule.span κ⟮s⟯ (Set.range fun i => z i ^ p) with hS
  have pw : ∀ a : E, a ^ p ∈ S := fun a => by
    rw [← z.sum_repr a, sum_pow_char]
    refine sum_mem fun i _ => ?_
    rw [_root_.smul_pow]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have one : (1 : E) ∈ S := by simpa using pw 1
  have ml : ∀ a c, a ∈ S → c ∈ S → a * c ∈ S := fun a c ha hc => by
    have : S * S ≤ S := by
      rw [hS, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      show z i ^ p * z j ^ p ∈ S
      rw [← mul_pow]
      exact pw _
    exact this (Submodule.mul_mem_mul ha hc)
  have iv : ∀ a, a ∈ S → a⁻¹ ∈ S := fun a ha => (S.toSubalgebra one ml).inv_mem_of_algebraic (x := ⟨a, ha⟩) (Algebra.IsAlgebraic.isAlgebraic a)
  have tp : ∀ a : E, a ∈ S := fun a => by
    have ha : a ∈ (frobenius E p).fieldRange⟮s⟯ := ht ▸ mem_top
    induction ha using adjoin_induction with
    | mem a h =>
      obtain rfl : a = s := h
      have := S.smul_mem (⟨a, mem_adjoin_simple_self κ a⟩ : κ⟮a⟯) one
      rwa [Algebra.smul_def, mul_one] at this
    | algebraMap a =>
      obtain ⟨_, c, rfl⟩ := a
      exact pw c
    | add a c _ _ h h' => exact add_mem h h'
    | inv a _ h => exact iv a h
    | mul a c _ _ h h' => exact ml a c h h'
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (fun a _ => tp a) (finrank_eq_card_basis z).symm
end
end ProPGrothendieck.PlaceModelReduction.L.K

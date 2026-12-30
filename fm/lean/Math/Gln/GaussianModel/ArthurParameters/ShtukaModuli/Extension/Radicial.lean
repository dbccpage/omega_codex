import Mathlib

namespace ArthurParameters.Carrier.Extend
open IsLocalRing
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {I : Ideal A} {x h : K} {S : Set K}

structure Above (I : Ideal A) (V : ValuationSubring K) : Prop where
  le (a) : V.valuation (algebraMap A K a) ≤ 1
  lt {a} : a ∈ I → V.valuation (algebraMap A K a) < 1

def Vanishes (I : Ideal A) (x : K) : Prop := ∀ V : ValuationSubring K, Above I V → V.valuation x < 1

theorem exists_above (ne : I ≠ ⊤) (le : RingHom.ker (algebraMap A K) ≤ I) : ∃ V : ValuationSubring K, Above I V := by
  obtain ⟨V, p, q⟩ := Ideal.image_subset_nonunits_valuationSubring (I.map (algebraMap A K).rangeRestrict) fun e => ne <| by
    have := Ideal.comap_map_of_surjective' (algebraMap A K).rangeRestrict (algebraMap A K).rangeRestrict_surjective I
    rw [RingHom.ker_rangeRestrict, sup_eq_left.2 le, e] at this
    exact this.symm
  exact ⟨V, fun a => (V.valuation_le_one_iff _).2 (p ⟨a, rfl⟩), fun m => q ⟨_, Ideal.mem_map_of_mem _ m, rfl⟩⟩

theorem Above.comap {B : Type} [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K] {J : Ideal B} {V : ValuationSubring K} (h : Above J V)
    (le : I ≤ J.comap (algebraMap A B)) : Above I V :=
  ⟨fun a => IsScalarTower.algebraMap_apply A B K a ▸ h.le _, fun {a} m => IsScalarTower.algebraMap_apply A B K a ▸ h.lt (le m)⟩

theorem Above.eq_one {V : ValuationSubring K} (h : Above I V) (max : I.IsMaximal) {a} (ne : a ∉ I) : V.valuation (algebraMap A K a) = 1 := by
  obtain ⟨b, i, m, e⟩ := max.exists_inv ne
  refine (h.le a).eq_of_not_lt fun l => ?_
  have := V.valuation.map_add_lt ((map_mul ..).trans_lt (Right.mul_lt_one_of_le_of_lt (h.le b) l)) (h.lt m)
  rw [← map_mul, ← map_add, e] at this
  simp at this

theorem Vanishes.isIntegral [IsLocalRing A] (v : Vanishes (maximalIdeal A) x) : IsIntegral A x := by
  obtain rfl | ne := eq_or_ne x 0
  · exact isIntegral_zero
  have this (B : Subalgebra A K) (y : B) (e : y.1 = x⁻¹) (J : Ideal B) (le : (maximalIdeal A).map (algebraMap A B) ≤ J) (m : y ∈ J) : J = ⊤ := by
    by_contra n
    obtain ⟨V, h⟩ := exists_above (K := K) n (((RingHom.injective_iff_ker_eq_bot (algebraMap B K)).1 Subtype.val_injective).trans_le bot_le)
    have := Right.mul_lt_one_of_le_of_lt (v V (h.comap (Ideal.map_le_iff_le_comap.1 le))).le (h.lt m)
    simp [e, ne] at this
  let _ := invertibleOfNonzero ne
  obtain ⟨p, hp, z⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x⁻¹ _ (maximalIdeal.isMaximal A).ne_top
    (this _ ⟨_, Algebra.self_mem_adjoin_singleton A x⁻¹⟩ rfl _ le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have u : IsUnit p.leadingCoeff := notMem_maximalIdeal.1 fun h => Ideal.one_notMem _ ((Submodule.sub_mem_iff_right _ h).1 hp)
  rw [invOf_eq_inv, inv_inv] at z
  obtain ⟨c, e⟩ := u.exists_left_inv
  exact ⟨Polynomial.C c * p, Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one e, by rw [← Polynomial.aeval_def, map_mul, z, mul_zero]⟩

theorem exists_dominating {B : Subring K} (P : Ideal B) (_ : P.IsPrime) :
    ∃ V : ValuationSubring K, ∀ b : B, V.valuation b ≤ 1 ∧ (V.valuation b < 1 ↔ b ∈ P) := by
  obtain ⟨V, sub, loc⟩ := (LocalSubring.ofPrime B P).exists_le_valuationSubring
  let f (b : B) : V := Subring.inclusion sub (algebraMap _ _ b)
  exact ⟨V, fun b => ⟨V.valuation_le_one (f b), (V.valuation_lt_one_iff (f b)).symm.trans <|
    ((isUnit_map_iff (Subring.inclusion sub) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P b)).not_left⟩⟩

theorem Vanishes.mem_radical {B : Subalgebra A K} {x : B} (v : Vanishes I x.1) : x ∈ (I.map (algebraMap A B)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, prime⟩
  obtain ⟨V, h⟩ := exists_dominating (B := B.toSubring) P prime
  exact (h x).2.1 (v V ⟨fun a => (h (algebraMap A B a)).1, fun m => (h _).2.2 (le (Ideal.mem_map_of_mem _ m))⟩)

variable [IsNoetherianRing A] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem regular_local [IsLocalRing A] (fg : (Submodule.span A S).FG) (val : ∀ x ∈ S, ∃ c, Vanishes (maximalIdeal A) (x - algebraMap A K c))
    (pow : ∀ n, h ∈ Submodule.span A ((· ^ p ^ n) '' S)) : ∃ m, algebraMap A K m = h := by
  obtain ⟨t, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 fg
  obtain ⟨B, _, le⟩ : ∃ B : Subalgebra A K, Module.Finite A B ∧ S ⊆ B :=
    ⟨_, Algebra.finite_adjoin_of_finite_of_isIntegral t.finite_toSet fun x m => (val x (sub m)).elim fun c v => by
      simpa using v.isIntegral.add (isIntegral_algebraMap (x := c)), fun _ m => Algebra.span_le_adjoin A _ (e.le (Submodule.subset_span m))⟩
  obtain ⟨c, rad⟩ := ((maximalIdeal A).map (algebraMap A B)).exists_radical_pow_le_of_fg (have := IsNoetherianRing.of_finite A B; Ideal.fg_of_isNoetherianRing _)
  let N := (Algebra.linearMap A B).range
  have key (n : ℕ) : h ∈ (N ⊔ maximalIdeal A ^ n • ⊤).map B.val.toLinearMap := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    obtain ⟨a, v⟩ := val x m
    have := Ideal.pow_mem_pow (rad (Ideal.pow_mem_pow (Vanishes.mem_radical (x := ⟨x, le m⟩ - algebraMap A B a) v) c)) n
    rw [← pow_mul, ← Ideal.map_pow] at this
    refine ⟨_, Submodule.add_mem_sup ⟨a ^ p ^ (c * n), rfl⟩ ((Ideal.smul_top_eq_map _).ge (Ideal.pow_mem_of_pow_mem _ this (Nat.lt_pow_self hp.out.one_lt).le)), ?_⟩
    simp [sub_pow_char_pow]) (pow (c * n))
  obtain ⟨b, -, rfl⟩ := key 0
  obtain ⟨m, rfl⟩ := (Submodule.Quotient.mk_eq_zero N (x := b)).1 <|
    ((maximalIdeal A).iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ N) (maximalIdeal.isMaximal A).ne_top).le <| (Submodule.mem_iInf _).2 fun n => by
    obtain ⟨b', m, e⟩ := key n
    obtain rfl : b' = b := Subtype.ext e
    exact sup_le (N.le_comap_mkQ _) (Submodule.smul_top_le_comap_smul_top (maximalIdeal A ^ n) N.mkQ) m
  exact ⟨m, rfl⟩

theorem regular_of_powers [I.IsPrime] (ker : RingHom.ker (algebraMap A K) ≤ I) (fg : (Submodule.span A S).FG)
    (val : ∀ x ∈ S, ∃ c, Vanishes I (x - algebraMap A K c)) (pow : ∀ n, ∃ s ∉ I, s • h ∈ Submodule.span A ((· ^ p ^ n) '' S)) :
    ∃ s ∉ I, ∃ m, s • h = algebraMap A K m := by
  let O := Localization.AtPrime I
  let := (IsLocalization.lift (M := I.primeCompl) (S := O) (g := algebraMap A K) fun s => .mk0 _ fun z => s.2 (ker z)).toAlgebra
  have : IsScalarTower A O K := .of_algebraMap_eq fun _ => (IsLocalization.lift_eq ..).symm
  obtain ⟨m, rfl⟩ := regular_local (A := O) (h := h) (S := S) p (by simpa using fg.span (A := O))
    (fun x m => (val x m).elim fun c v => ⟨algebraMap A O c, fun V a => by
      rw [← IsScalarTower.algebraMap_apply]; exact v V (a.comap fun _ => (IsLocalization.AtPrime.to_map_mem_maximal_iff O I _).2)⟩)
    fun n => (pow n).elim fun s m => (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units (M := I.primeCompl) O ⟨s, m.1⟩)).1 (by
      rw [algebraMap_smul]; exact Submodule.span_subset_span A O _ m.2)
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj I.primeCompl m
  exact ⟨s, s.2, a, by simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm] using congr(algebraMap O K $e)⟩

end ArthurParameters.Carrier.Extend

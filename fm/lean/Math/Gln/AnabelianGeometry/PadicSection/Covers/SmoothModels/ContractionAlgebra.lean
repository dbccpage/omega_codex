import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Contraction
open Polynomial IsLocalRing

variable {R F : Type} [CommRing R] [Field F] [Algebra R F] {W w : ValuationSubring F} {P : R[X]}
  {a : F}

variable (R) in
def Contains (W : ValuationSubring F) : Prop := ∀ c : R, algebraMap R F c ∈ W

theorem contains_int (W : ValuationSubring F) : Contains ℤ W := fun c => by simp

theorem Contains.le_one (h : Contains R W) (c : R) : W.valuation (algebraMap R F c) ≤ 1 :=
  (W.valuation_le_one_iff _).2 (h c)

theorem valuation_mul_lt_one {b : F} (ha : W.valuation a < 1) (hb : b ∈ W) :
    W.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hb)).trans_lt ha

theorem valuation_lt_one_congr {b : F} (h : W.valuation (a - b) < 1) :
    W.valuation a < 1 ↔ W.valuation b < 1 :=
  ⟨fun ha => by simpa using W.valuation.map_sub_lt ha h,
    fun hb => by simpa using W.valuation.map_add_lt h hb⟩

theorem valuation_lt_one_of_le (h : W ≤ w) (ha : w.valuation a < 1) : W.valuation a < 1 :=
  ValuationSubring.nonunits_le_nonunits.2 h ha

theorem valuation_aeval (hP : P.Monic) (ha : 1 < W.valuation a)
    (h : ∀ i < P.natDegree, W.valuation (algebraMap R F (P.coeff i)) < W.valuation a) :
    W.valuation (aeval a P) = W.valuation a ^ P.natDegree := by
  have h0 := zero_lt_one.trans ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_smul, ← map_pow]
  refine W.valuation.map_add_eq_of_lt_right ?_
  rw [map_pow]
  refine W.valuation.map_sum_lt (pow_pos h0 _).ne' fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right (h i hi) (pow_pos h0 _)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ ha.le hi

theorem valuation_root_le (hP : P.Monic) (ha : aeval a P = 0) {γ : W.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i < P.natDegree, W.valuation (algebraMap R F (P.coeff i)) ≤ γ) : W.valuation a ≤ γ := by
  by_contra! hlt
  have := valuation_aeval hP (hγ.trans_lt hlt) fun i hi => (h i hi).trans_lt hlt
  rw [ha, map_zero] at this
  exact (pow_pos (zero_lt_one.trans (hγ.trans_lt hlt)) _).ne this

theorem Contains.le_valuation_aeval (h : Contains R W) (hP : P.Monic) (h0 : P.natDegree ≠ 0)
    (ha : 1 ≤ W.valuation (aeval a P)) : W.valuation a ≤ W.valuation (aeval a P) := by
  rcases le_or_gt (W.valuation a) 1 with h1 | h1
  · exact h1.trans ha
  · rw [valuation_aeval hP h1 fun i _ => (h.le_one _).trans_lt h1]
    exact le_self_pow₀ h1.le h0

theorem Contains.valuation_aeval_le (h : Contains R W) {γ : W.ValueGroup} (hγ : 1 ≤ γ)
    (ha : W.valuation a ≤ γ) {n : ℕ} (hn : P.natDegree ≤ n) : W.valuation (aeval a P) ≤ γ ^ n := by
  rw [aeval_eq_sum_range]
  refine W.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (h.le_one _)).trans ((pow_le_pow_left' ha i).trans
    (pow_le_pow_right₀ hγ ((Finset.mem_range_succ_iff.1 hi).trans hn)))

theorem Contains.aeval_mem (h : Contains R W) (ha : a ∈ W) (P : R[X]) : aeval a P ∈ W := by
  rw [← W.valuation_le_one_iff] at ha ⊢
  simpa using h.valuation_aeval_le (P := P) le_rfl ha le_rfl

theorem Contains.aeval_mem_iff (h : Contains R W) (hP : P.Monic) (h0 : P.natDegree ≠ 0) :
    aeval a P ∈ W ↔ a ∈ W := by
  refine ⟨fun ha => ?_, fun ha => h.aeval_mem ha P⟩
  rw [← W.valuation_le_one_iff] at ha ⊢
  by_contra! h1
  rw [valuation_aeval hP h1 fun i _ => (h.le_one _).trans_lt h1] at ha
  exact (one_lt_pow₀ h1 h0).not_ge ha

theorem isIntegral_iff_forall_mem :
    IsIntegral R a ↔ ∀ W : ValuationSubring F, Contains R W → a ∈ W := by
  refine ⟨fun ⟨P, hP, ha⟩ W h => (W.valuation_le_one_iff _).1
    (valuation_root_le hP ha le_rfl fun i _ => h.le_one _), fun h => by_contra fun ha => ?_⟩
  have : IsIntegrallyClosedIn (integralClosure R F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R F) F)
  obtain ⟨W, hW, haW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure R F).toSubring) ha
  exact haW (h W fun c => hW ((integralClosure R F).algebraMap_mem c))

theorem Contains.integralClosure (h : Contains R W) : Contains (integralClosure R F) W :=
  fun a => isIntegral_iff_forall_mem.1 a.2 W h

theorem Contains.exists_centre (h : Contains R W) :
    ∃ Q : Ideal R, Q.IsPrime ∧ ∀ c, c ∈ Q ↔ W.valuation (algebraMap R F c) < 1 :=
  ⟨(maximalIdeal W).comap ((algebraMap R F).codRestrict W h), inferInstance,
    fun _ => W.valuation_lt_one_iff _⟩

theorem exists_denominator (ha : a ∈ W) (hP : aeval a P = 0) {i : ℕ}
    (hi : ¬ W.valuation (algebraMap R F (P.coeff i)) < 1) :
    ∃ s, IsIntegral R s ∧ IsIntegral R (s * a) ∧ 1 ≤ W.valuation s := by
  by_contra! h
  have horner (P : R[X]) : aeval a P.divX * a = aeval a P - algebraMap R F (P.coeff 0) := by
    simpa [eq_sub_iff_add_eq] using congrArg (aeval a) (divX_mul_X_add P)
  have step {P : R[X]} (hP : IsIntegral R (aeval a P)) :
      IsIntegral R (aeval a P.divX) ∧ IsIntegral R (aeval a P.divX * a) := by
    have h1 : IsIntegral R (aeval a P.divX * a) := horner P ▸ hP.sub isIntegral_algebraMap
    refine ⟨isIntegral_iff_forall_mem.2 fun V hV => ?_, h1⟩
    by_cases haV : a ∈ V
    · exact hV.aeval_mem haV _
    · rw [← mul_inv_cancel_right₀ (ne_of_mem_of_not_mem V.zero_mem haV).symm (aeval a P.divX)]
      exact mul_mem (isIntegral_iff_forall_mem.1 h1 V hV) ((V.mem_or_inv_mem a).resolve_left haV)
  replace hP : IsIntegral R (aeval a P) ∧ IsIntegral R (aeval a P * a) := by
    simp [hP, isIntegral_zero]
  induction i generalizing P with
  | zero =>
    exact hi ((valuation_lt_one_congr (horner P ▸
      valuation_mul_lt_one (h _ (step hP.1).1 (step hP.1).2) ha)).1 (h _ hP.1 hP.2))
  | succ i ih => exact ih (P := P.divX) (by rwa [coeff_divX]) (step hP.1)

theorem forall_monic_iff : (∀ P : ℤ[X], P.Monic → w.valuation (aeval a P) = 1) ↔
    a ∈ w ∧ ∃ W ≤ w, a ∉ W := by
  refine ⟨fun h => ?_, fun ⟨ha, W, hW, haW⟩ P hP => ?_⟩
  · lift a to w using (w.valuation_le_one_iff _).1 (by simpa using (h X monic_X).le)
    obtain ⟨κ, _, r, _⟩ : ∃ (κ : Type) (_ : Field κ) (r : w →+* κ), IsLocalHom r :=
      ⟨_, _, residue w, inferInstance⟩
    have hr (b : w) : w.valuation b = 1 ↔ r b ≠ 0 := by
      rw [← w.valuation_eq_one_iff, ← isUnit_map_iff r, isUnit_iff_ne_zero]
    have : ¬ IsIntegral ℤ (r a) := fun ⟨P, hP, e⟩ => (hr (aeval a P)).1
      ((congrArg _ (aeval_algHom_apply w.subtype.toIntAlgHom a P)).symm.trans (h P hP))
      ((aeval_algHom_apply r.toIntAlgHom a P).symm.trans e)
    obtain ⟨V, -, hV⟩ := not_forall₂.1 (mt isIntegral_iff_forall_mem.2 this)
    let S := (V.toSubring.comap r).map w.subtype
    have key (b : w) : b.1 ∈ S ∨ b.1⁻¹ ∈ S := by
      refine or_iff_not_imp_left.2 fun hb => ?_
      have hbV : r b ∉ V := fun h => hb ⟨b, h, rfl⟩
      obtain ⟨u, rfl⟩ := (isUnit_map_iff r b).1 (ne_of_mem_of_not_mem V.zero_mem hbV).symm.isUnit
      refine ⟨u⁻¹.1, ?_, map_units_inv w.subtype u⟩
      show r u⁻¹.1 ∈ V
      rw [map_units_inv]
      exact (V.mem_or_inv_mem _).resolve_left hbV
    refine ⟨a.2, .ofSubring S fun b => (w.mem_or_inv_mem b).elim (fun hb => key ⟨b, hb⟩)
      fun hb => by simpa using (key ⟨_, hb⟩).symm, ?_, ?_⟩
    · rintro _ ⟨b, -, rfl⟩
      exact b.2
    · rintro ⟨b, hb, e⟩
      exact hV (Subtype.ext e ▸ hb)
  · by_cases h0 : P.natDegree = 0
    · simp [hP.natDegree_eq_zero.1 h0]
    refine ((w.valuation_le_one_iff _).2 ((contains_int w).aeval_mem ha P)).eq_of_not_lt fun h => ?_
    exact haW (((contains_int W).aeval_mem_iff hP h0).1
      ((W.valuation_le_one_iff _).1 (valuation_lt_one_of_le hW h).le))

theorem exists_monic_aeval_mem [IsNoetherianRing R] [Nontrivial R] {N M : Submodule R F} (hM : M.FG)
    (h : ∀ n, a ^ n ∈ N ⊔ M) : ∃ P : R[X], P.Monic ∧ P.natDegree ≠ 0 ∧ aeval a P ∈ N := by
  let f (d : ℕ) := (N ⊔ (degreeLT R d).map (aeval a).toLinearMap).comap M.subtype
  obtain ⟨d, hd⟩ := monotone_stabilizes_iff_noetherian.2 (isNoetherian_of_fg_of_noetherian M hM)
    ⟨f, fun _ _ h => Submodule.comap_mono (sup_le_sup_left (Submodule.map_mono (degreeLT_mono h)) _)⟩
  obtain ⟨n, hn, m, hm, e⟩ := Submodule.mem_sup.1 (h (d + 1))
  have : ⟨m, hm⟩ ∈ f (d + 2) := Submodule.mem_sup.2 ⟨-n, neg_mem hn, _,
    ⟨X ^ (d + 1), by rw [SetLike.mem_coe, mem_degreeLT, degree_X_pow]; exact Nat.cast_lt.2 (by omega), rfl⟩,
    by simp [← e]⟩
  rw [show f (d + 2) = f (d + 1) from (hd _ (by omega)).symm.trans (hd _ (by omega))] at this
  obtain ⟨n', hn', _, ⟨Q, hQ, rfl⟩, e' : n' + aeval a Q = m⟩ := Submodule.mem_sup.1 this
  replace hQ := mem_degreeLT.1 hQ
  refine ⟨X ^ (d + 1) - Q, monic_X_pow_sub hQ, ?_, ?_⟩
  · rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]))]
    simp
  · simpa [← e, ← e', ← add_assoc] using add_mem hn hn'

theorem finite_quotient {A : Type} [CommRing A] [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A]
    [Module.Finite R[X] A] (hP : P.Monic) : Module.Finite R (A ⧸ Ideal.span {algebraMap R[X] A P}) := by
  let f := Ideal.quotientMapₐ (I := Ideal.span {P}) (Ideal.span {algebraMap R[X] A P})
    (IsScalarTower.toAlgHom R R[X] A) (by simp)
  have hf : f.toRingHom.Finite := .of_comp_finite (f := Ideal.Quotient.mk _)
    (RingHom.finite_algebraMap (A := R[X]) (B := A ⧸ Ideal.span {algebraMap R[X] A P}) |>.2 inferInstance)
  rw [← RingHom.finite_algebraMap, ← f.comp_algebraMap]
  exact hf.comp (RingHom.finite_algebraMap.2 hP.finite_quotient)

theorem exists_idempotent (p : ℕ) [Fact p.Prime] {B : Type} [CommRing B] [Algebra ℤ_[p] B]
    [Module.Finite ℤ_[p] B] (a : B) :
    ∃ (e : B) (m : ℕ), m ≠ 0 ∧ e * (1 - e) = 0 ∧ (p : B) ∣ e - a ^ m := by
  let I := (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] B)
  have : IsPrecomplete (maximalIdeal ℤ_[p]) B := AdicCompletion.of_surjective_iff.1 fun z => by
    obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite _ _ z
    show _ ∈ LinearMap.range (AdicCompletion.of _ B)
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
    rw [map_sum]
    refine sum_mem fun ⟨c, b⟩ _ => ?_
    obtain ⟨c, rfl⟩ := AdicCompletion.of_surjective _ _ c
    refine ⟨c • b, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion (maximalIdeal ℤ_[p]) ℤ_[p]) c _).symm
  have : IsAdicComplete I B := (IsAdicComplete.map_algebraMap_iff _ _).2 {}
  have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := .of_equiv _ PadicInt.residueField.symm.toEquiv
  have : Module.Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) (B ⧸ I) := .of_restrictScalars_finite ℤ_[p] _ _
  have : Finite (B ⧸ I) := Module.finite_of_finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p])
  obtain ⟨m, hm, he⟩ : ∃ m ≠ 0, IsIdempotentElem (Ideal.Quotient.mk I a ^ m) := by
    let _ : TopologicalSpace (B ⧸ I) := ⊥
    have : DiscreteTopology (B ⧸ I) := ⟨rfl⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := exists_idempotent_in_compact_subsemigroup
      (fun _ => continuous_of_discreteTopology) {b | ∃ m ≠ 0, Ideal.Quotient.mk I a ^ m = b}
      ⟨_, 1, one_ne_zero, rfl⟩ (Set.toFinite _).isCompact
      (by rintro _ ⟨m, hm, rfl⟩ _ ⟨n, -, rfl⟩; exact ⟨m + n, by omega, pow_add _ _ _⟩)
    exact ⟨m, hm, h⟩
  obtain ⟨e, h1, h2⟩ := HenselianRing.is_henselian (I := I) (X * (X - C 1))
    (monic_X.mul (monic_X_sub_C 1)) (a ^ m)
    (Ideal.Quotient.eq_zero_iff_mem.1 (by simp [mul_sub, he.eq]))
    (.of_mul_eq_one (2 * Ideal.Quotient.mk I a ^ m - 1) (by simp; linear_combination 4 * he.eq))
  refine ⟨e, m, hm, ?_, ?_⟩
  · linear_combination -(by simpa using h1 : e * (e - 1) = 0)
  · simpa [I, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Ideal.mem_span_singleton] using h2

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Contraction

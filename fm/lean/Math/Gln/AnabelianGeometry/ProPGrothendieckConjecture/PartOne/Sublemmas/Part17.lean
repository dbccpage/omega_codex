import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open Polynomial IntermediateField Module
section
variable {Ω κ L k : Type} [Field Ω] [Field κ] [Field L] [Field k] [Algebra Ω L] [Algebra κ k] {O : ValuationSubring Ω} {r : O →+* κ} {U : ValuationSubring L} {R : U →+* k}
  (h1 : ∀ c, algebraMap Ω L c ∈ U ↔ c ∈ O) (h2 : ∀ (c : O) h, R ⟨algebraMap Ω L c, h⟩ = algebraMap κ k (r c)) (loc : IsLocalHom R) {t : L} (tU : t ∈ U) (tr : Transcendental κ (R ⟨t, tU⟩))
include h1 h2 tr in
theorem exists_scaled_aeval_residue_mem_adjoin {f : Polynomial Ω} (f0 : f ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ∃ w : U, (w : L) = algebraMap Ω L c * aeval t f ∧ R w ≠ 0 ∧ R w ∈ κ⟮R ⟨t, tU⟩⟯ := by
  obtain ⟨i0, hi0, mx⟩ := Finset.exists_max_image f.support (fun i => O.valuation (f.coeff i)) (nonempty_support_iff.2 f0)
  have c0 : f.coeff i0 ≠ 0 := mem_support_iff.1 hi0
  have hγ : ∀ i, (f.coeff i0)⁻¹ * f.coeff i ∈ O := fun i => by
    by_cases hi : i ∈ f.support
    · rw [← O.valuation_le_one_iff, inv_mul_eq_div, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 c0))]
      exact mx i hi
    · rw [notMem_support_iff.1 hi, mul_zero]
      exact O.zero_mem
  let γ : ℕ → O := fun i => ⟨(f.coeff i0)⁻¹ * f.coeff i, hγ i⟩
  let ι : O →+* U := ((algebraMap Ω L).comp O.subtype).codRestrict U fun c => (h1 _).2 c.2
  let G : κ[X] := ∑ i ∈ Finset.range (f.natDegree + 1), C (r (γ i)) * X ^ i
  have G0 : G ≠ 0 := fun o => by
    have : G.coeff i0 = 1 := by
      rw [finsetSum_coeff, Finset.sum_eq_single i0]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, show γ i0 = 1 from Subtype.ext (inv_mul_cancel₀ c0), map_one]
      · intro j _ ne
        rw [coeff_C_mul, coeff_X_pow, if_neg ne.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hi0))) h
    rw [o, coeff_zero] at this
    exact zero_ne_one this
  have e : R (∑ i ∈ Finset.range (f.natDegree + 1), ι (γ i) * (⟨t, tU⟩ : U) ^ i) = aeval (R ⟨t, tU⟩) G := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow, aeval_C, aeval_X]
    exact congrArg (· * _) (h2 (γ i) _)
  refine ⟨(f.coeff i0)⁻¹, inv_ne_zero c0, ∑ i ∈ Finset.range (f.natDegree + 1), ι (γ i) * (⟨t, tU⟩ : U) ^ i, ?_, ?_, ?_⟩
  · rw [aeval_eq_sum_range, Finset.mul_sum]
    refine (map_sum U.subtype _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    rfl
  · rw [e]
    exact fun o => G0 (transcendental_iff.1 tr G o)
  · rw [e]
    exact (mem_adjoin_simple_iff κ _).2 ⟨G, 1, by simp⟩
include h1 h2 loc tr in
theorem d3_gr {ρ : L} (hρ : ρ ∈ Ω⟮t⟯) (hU : ρ ∈ U) : R ⟨ρ, hU⟩ ∈ κ⟮R ⟨t, tU⟩⟯ := by
  obtain ⟨f, g, e⟩ := (mem_adjoin_simple_iff Ω ρ).1 hρ
  have z : ρ = 0 → R ⟨ρ, hU⟩ ∈ κ⟮R ⟨t, tU⟩⟯ := fun o => by
    rw [show (⟨ρ, hU⟩ : U) = 0 from Subtype.ext o, map_zero]
    exact zero_mem _
  by_cases f0 : f = 0
  · exact z (by rw [e, f0, map_zero, zero_div])
  by_cases g0 : aeval t g = 0
  · exact z (by rw [e, g0, div_zero])
  obtain ⟨c, c0, w, hw, wn, wm⟩ := exists_scaled_aeval_residue_mem_adjoin h1 h2 tU tr f0
  obtain ⟨d, d0, w', hw', wn', wm'⟩ := exists_scaled_aeval_residue_mem_adjoin h1 h2 tU tr (f := g) fun o => g0 (by rw [o, map_zero])
  obtain ⟨w2, hw2⟩ := (loc.map_nonunit w (isUnit_iff_ne_zero.2 wn)).exists_right_inv
  have q : ρ * (w' : L) = algebraMap Ω L (d / c) * w := by
    rw [hw, hw', e, map_div₀]
    have := (_root_.map_ne_zero (algebraMap Ω L)).2 c0
    field_simp
  have m : d / c ∈ O := (h1 _).1 (by
    have : algebraMap Ω L (d / c) = ((⟨ρ, hU⟩ * w' * w2 : U) : L) := by
      show _ = ρ * (w' : L) * (w2 : L)
      rw [q, mul_assoc, show (w : L) * w2 = 1 from congrArg Subtype.val hw2, mul_one]
    rw [this]
    exact Subtype.mem _)
  have q' : R ⟨ρ, hU⟩ * R w' = algebraMap κ k (r ⟨d / c, m⟩) * R w := by
    rw [← h2 ⟨d / c, m⟩ ((h1 _).2 m), ← map_mul, ← map_mul]
    exact congrArg R (Subtype.ext q)
  rw [eq_div_of_mul_eq wn' q']
  exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ _) wm) wm'
include h1 h2 loc tr in
theorem d3_on {ι : Type} [Fintype ι] (e : ι → U) (li : LinearIndependent κ⟮R ⟨t, tU⟩⟯ fun i => R (e i)) (ρ : ι → Ω⟮t⟯) (i : ι) : U.valuation (ρ i : L) ≤ U.valuation (∑ j, (ρ j : L) * e j) := by
  by_cases hi : ρ i = 0
  · rw [hi, ZeroMemClass.coe_zero, map_zero]
    exact zero_le
  obtain ⟨i0, -, mx⟩ := Finset.exists_max_image Finset.univ (fun j => U.valuation (ρ j : L)) ⟨i, Finset.mem_univ i⟩
  have n0 : (ρ i0 : L) ≠ 0 := fun o => by
    have := mx i (Finset.mem_univ i)
    simp only [o, map_zero, le_zero_iff, map_eq_zero] at this
    exact hi (Subtype.ext this)
  have sU : ∀ j, ((ρ j / ρ i0 : Ω⟮t⟯) : L) ∈ U := fun j => by
    rw [← U.valuation_le_one_iff]
    show U.valuation ((ρ j : L) / ρ i0) ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 n0))]
    exact mx j (Finset.mem_univ j)
  have ne : R (∑ j, ⟨_, sU j⟩ * e j) ≠ 0 := fun o => by
    rw [map_sum] at o
    have := Fintype.linearIndependent_iff.1 li (fun j => ⟨R ⟨_, sU j⟩, d3_gr h1 h2 loc tU tr (ρ j / ρ i0).2 (sU j)⟩) (by
      rw [← o]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl) i0
    have h : R ⟨_, sU i0⟩ = 0 := congrArg Subtype.val this
    rw [show (⟨_, sU i0⟩ : U) = 1 from Subtype.ext (by
      show (ρ i0 : L) / ρ i0 = 1
      exact div_self n0), map_one] at h
    exact one_ne_zero h
  have u := (U.valuation_eq_one_iff _).1 (loc.map_nonunit _ (isUnit_iff_ne_zero.2 ne))
  have c : ((∑ j, ⟨_, sU j⟩ * e j : U) : L) = (∑ j, (ρ j : L) * e j) / ρ i0 := by
    rw [Finset.sum_div]
    refine (map_sum U.subtype _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    show (ρ j : L) / ρ i0 * e j = _
    ring
  rw [c, map_div₀, div_eq_one_iff_eq ((_root_.map_ne_zero _).2 n0)] at u
  rw [u]
  exact mx i (Finset.mem_univ i)
end
section
variable {L F : Type} [Field L] [Field F]
theorem isIntegral_map_subring_iff (f : L →+* F) (A : Subring L) (a : L) : IsIntegral (A.map f) (f a) ↔ IsIntegral A a := by
  have e : ∀ y : A, ((A.equivMapOfInjective f f.injective y : A.map f) : F) = f y := fun y => rfl
  constructor
  · rintro ⟨Q, mQ, hQ⟩
    refine ⟨Q.map (A.equivMapOfInjective f f.injective).symm.toRingHom, mQ.map _, f.injective ?_⟩
    rw [map_zero, ← hQ, hom_eval₂, eval₂_map]
    congr 1
    ext y
    obtain ⟨y, rfl⟩ := (A.equivMapOfInjective f f.injective).surjective y
    show f ((A.equivMapOfInjective f f.injective).symm (A.equivMapOfInjective f f.injective y) : A) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  · rintro ⟨Q, mQ, hQ⟩
    refine ⟨Q.map (A.equivMapOfInjective f f.injective).toRingHom, mQ.map _, ?_⟩
    rw [eval₂_map, ← map_zero f, ← hQ, hom_eval₂]
    rfl
theorem d3_le {U : ValuationSubring L} {f : L →+* F} {v : AbsoluteValue F ℝ} (hm : ∀ a, a ∈ U ↔ v (f a) ≤ 1) {a c : L} (h : U.valuation a ≤ U.valuation c) : v (f a) ≤ v (f c) := by
  by_cases c0 : c = 0
  · rw [c0, map_zero, le_zero_iff, map_eq_zero] at h
    rw [h, c0]
  · have : a / c ∈ U := by
      rw [← U.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ h zero_le
    rw [hm, map_div₀, map_div₀] at this
    exact (div_le_one (v.pos ((_root_.map_ne_zero f).2 c0))).1 this
end
theorem d3_cg {Ω L F : Type} [Field Ω] [Field L] [Field F] [Algebra Ω L] [Algebra Ω F] [Algebra L F] [IsScalarTower Ω L F] (S : Set Ω) (u a : L) :
    IsIntegral (Subring.closure (insert (algebraMap L F u) (algebraMap Ω F '' S))) (algebraMap L F a) ↔ IsIntegral (Subring.closure (insert u (algebraMap Ω L '' S))) a := by
  have e : Subring.closure (insert (algebraMap L F u) (algebraMap Ω F '' S)) = (Subring.closure (insert u (algebraMap Ω L '' S))).map (algebraMap L F) := by
    rw [RingHom.map_closure, Set.image_insert_eq, Set.image_image]
    simp only [← IsScalarTower.algebraMap_apply]
  rw [e]
  exact isIntegral_map_subring_iff _ _ a
end ProPGrothendieck.PlaceModelReduction.L.K

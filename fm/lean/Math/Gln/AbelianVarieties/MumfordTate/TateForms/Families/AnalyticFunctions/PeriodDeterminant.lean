import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.CoordinateIndependence
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem mem_localizedIntegers_one_iff {x : ℂ} : x ∈ IntegersAwayFrom₂ K 1 ↔ x ∈ K ∧ IsIntegral ℤ x := by
  let S : Subring ℂ := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have hS : IntegersAwayFrom₂ K 1 = S := by
    apply le_antisymm
    · rw [IntegersAwayFrom₂, Subring.closure_le]
      rintro z (rfl | ⟨h1, h2⟩)
      · rw [Nat.cast_one, inv_one]; exact S.one_mem
      · exact ⟨h2, h1⟩
    · intro z hz
      exact Subring.subset_closure (Or.inr ⟨hz.2, hz.1⟩)
  rw [hS]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem exists_pow_mul_mem_integers₄ {b : ℕ} (hb : b ≠ 0) (hK : K₀ ≤ K) {x : ℂ} (hx : x ∈ IntegersAwayFrom₂ K₀ b) : ∃ k, ∀ k' ≥ k, (b : ℂ) ^ k' * x ∈ IntegersAwayFrom₂ K 1 := by
  have hbint : ∀ k : ℕ, (b : ℂ) ^ k ∈ IntegersAwayFrom₂ K 1 := fun k => pow_mem (natCast_mem _ b) k
  have hx' : x ∈ Subring.closure (insert (b : ℂ)⁻¹ {x | x ∈ K₀ ∧ IsIntegral ℤ x}) := hx
  clear hx
  have key : ∃ k, (b : ℂ) ^ k * x ∈ IntegersAwayFrom₂ K 1 := by
    induction hx' using Subring.closure_induction with
    | mem z hz =>
      rcases hz with rfl | ⟨h1, h2⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ (by exact_mod_cast hb)]; exact one_mem _⟩
      · exact ⟨0, by rw [pow_zero, one_mul, mem_localizedIntegers_one_iff]; exact ⟨hK h1, h2⟩⟩
    | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
    | one => exact ⟨0, by rw [mul_one]; exact hbint 0⟩
    | add z w _ _ hz hw =>
      obtain ⟨k, hk⟩ := hz
      obtain ⟨k', hk'⟩ := hw
      refine ⟨k + k', ?_⟩
      have e : (b : ℂ) ^ (k + k') * (z + w) = (b : ℂ) ^ k' * ((b : ℂ) ^ k * z) + (b : ℂ) ^ k * ((b : ℂ) ^ k' * w) := by ring
      rw [e]; exact add_mem (mul_mem (hbint _) hk) (mul_mem (hbint _) hk')
    | neg z _ hz =>
      obtain ⟨k, hk⟩ := hz
      exact ⟨k, by rw [mul_neg]; exact neg_mem hk⟩
    | mul z w _ _ hz hw =>
      obtain ⟨k, hk⟩ := hz
      obtain ⟨k', hk'⟩ := hw
      refine ⟨k + k', ?_⟩
      have e : (b : ℂ) ^ (k + k') * (z * w) = ((b : ℂ) ^ k * z) * ((b : ℂ) ^ k' * w) := by ring
      rw [e]; exact mul_mem hk hk'
  obtain ⟨k, hk⟩ := key
  refine ⟨k, fun k' hk' => ?_⟩
  rw [← Nat.sub_add_cancel hk', pow_add, mul_assoc]
  exact mul_mem (hbint _) hk

theorem isIntegrallyClosed_integersAwayFrom_one [FiniteDimensional ℚ K] : IsIntegrallyClosed (IntegersAwayFrom₂ K 1) := by
  haveI : NumberField K := ⟨⟩
  let S : Subring K := (integralClosure ℤ K).toSubring
  haveI : IsIntegrallyClosed S := inferInstanceAs (IsIntegrallyClosed (NumberField.RingOfIntegers K))
  have hmap : S.map (K.val : K →+* ℂ) = IntegersAwayFrom₂ K 1 := by
    ext x
    rw [Subring.mem_map, mem_localizedIntegers_one_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy.map (K.val : K →+* ℂ).toIntAlgHom⟩
    · rintro ⟨hx, hi⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      exact (isIntegral_algHom_iff (K.val : K →+* ℂ).toIntAlgHom Subtype.val_injective).1 hi
  exact IsIntegrallyClosed.of_equiv
    ((Subring.equivMapOfInjective S _ Subtype.val_injective).trans (RingEquiv.subringCongr hmap))

theorem exists_ringEquiv_extends_integers_hom [FiniteDimensional ℚ K] (j : IntegersAwayFrom₂ K 1 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ x, j x = σ x := by
  haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  haveI : Countable (IntegersAwayFrom₂ K 1) := by
    refine Function.Injective.countable (f := fun x : IntegersAwayFrom₂ K 1 => (⟨x.1, (mem_localizedIntegers_one_iff.1 x.2).1⟩ : K)) ?_
    intro x y hxy
    have e := congrArg (fun z : K => (z : ℂ)) hxy
    exact Subtype.ext e
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hi : IsIntegral ℤ (x : ℂ) := (mem_localizedIntegers_one_iff.1 x.2).2
    have hne' : (x : ℂ) ≠ 0 := fun h => hne (Subtype.ext h)
    have hcoeff : (minpoly ℤ (x : ℂ)).coeff 0 ≠ 0 := by
      intro h0
      have h3 := minpoly.coeff_zero_ne_zero (A := ℚ) hi.tower_top hne'
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.coeff_map, h0, map_zero] at h3
      exact h3 rfl
    have hp0 : Polynomial.aeval x (minpoly ℤ (x : ℂ)) = 0 := by
      apply Subtype.ext
      have h1 : ((Polynomial.aeval x (minpoly ℤ (x : ℂ)) : IntegersAwayFrom₂ K 1) : ℂ) = Polynomial.aeval (x : ℂ) (minpoly ℤ (x : ℂ)) :=
        (Polynomial.aeval_algHom_apply (IntegersAwayFrom₂ K 1).subtype.toIntAlgHom x _).symm
      rw [h1, minpoly.aeval]
      rfl
    have h2 : j (Polynomial.aeval x (minpoly ℤ (x : ℂ))) = Polynomial.aeval (j x) (minpoly ℤ (x : ℂ)) :=
      (Polynomial.aeval_algHom_apply j.toIntAlgHom x _).symm
    rw [hp0, map_zero, hx, ← Polynomial.coeff_zero_eq_aeval_zero', algebraMap_int_eq, eq_intCast] at h2
    exact hcoeff (by exact_mod_cast h2.symm)
  obtain ⟨σ, hσ⟩ := MumfordTateTateForms.aut_dom (IntegersAwayFrom₂ K 1).subtype j Subtype.val_injective hj
  exact ⟨σ, fun x => (hσ x).symm⟩

theorem evalHom_coordinate_apply_eq_aeval {R : Subring ℂ} (P : MvPolynomial (Fin n) R) (τ : Φ.T) :
    MvPolynomial.eval₂Hom ((cst Φ).comp R.subtype) (yy Φ) P τ = MvPolynomial.aeval (Φ.y τ) P := by
  have e : (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (MvPolynomial.eval₂Hom ((cst Φ).comp R.subtype) (yy Φ)) =
      (MvPolynomial.aeval (Φ.y τ) : MvPolynomial (Fin n) R →ₐ[R] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [cst]; rfl
    · intro i; simp [yy]
  exact RingHom.congr_fun e P

theorem polynomialFunction_apply (P : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) (τ : Φ.T) :
    pol Φ K P τ = MvPolynomial.aeval (Φ.y τ) P := evalHom_coordinate_apply_eq_aeval P τ

theorem pol_range : (pol Φ K).range = Pol Φ K := by
  apply le_antisymm
  · intro f hf
    obtain ⟨P, rfl⟩ := RingHom.mem_range.1 hf
    apply MvPolynomial.eval₂_mem
    · intro μ _
      exact Subring.subset_closure (Or.inl ⟨_, (P.coeff μ).2, rfl⟩)
    · intro i
      exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  · rw [Pol, Subring.closure_le]
    rintro f (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact RingHom.mem_range.2 ⟨MvPolynomial.C ⟨c, hc⟩, by rw [pol, MvPolynomial.eval₂Hom_C]; rfl⟩
    · exact RingHom.mem_range.2 ⟨MvPolynomial.X i, by rw [pol, MvPolynomial.eval₂Hom_X']⟩

theorem pol_inj (h : Φ.Fam l) : Function.Injective (pol Φ K) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : P.map (algebraMap (IntegersAwayFrom₂ K 1) ℂ) = 0 := by
    apply eq_zero_of_eval_coordinates_eq_zero h
    intro τ hτ
    have := congrFun hP ⟨τ, hτ⟩
    rw [polynomialFunction_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] at this
    exact this
  exact MvPolynomial.map_injective (f := algebraMap (IntegersAwayFrom₂ K 1) ℂ) Subtype.val_injective (h1.trans (map_zero _).symm)

theorem pol_le : Pol Φ K ≤ RegK Φ K := fun _ hf => Subring.subset_closure (Or.inl hf)

theorem pow_mul_le_two_pow_sq_sub (b A : ℝ) (hb : 0 ≤ b) (c : ℕ) (h1 : 2 * b + 1 ≤ c) (h2 : A ≤ c) :
    b ^ c * A ≤ 2 ^ (c ^ 2 - c) := by
  have hc1 : 1 ≤ c := by exact_mod_cast (show (1 : ℝ) ≤ c by linarith)
  rw [sq, ← Nat.sub_one_mul, pow_mul]
  have k1 : 2 * b ≤ (2 : ℝ) ^ (c - 1) := by
    have a1 : (((c - 1 : ℕ)) : ℝ) < 2 ^ (c - 1) := by exact_mod_cast (c - 1).lt_two_pow_self
    have a2 : (((c - 1 : ℕ)) : ℝ) = c - 1 := by rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have k2 : A ≤ (2 : ℝ) ^ c := by
    have : (c : ℝ) < 2 ^ c := by exact_mod_cast c.lt_two_pow_self
    linarith
  calc b ^ c * A ≤ b ^ c * 2 ^ c := mul_le_mul_of_nonneg_left k2 (pow_nonneg hb c)
    _ = (2 * b) ^ c := by rw [mul_pow, mul_comm]
    _ ≤ (2 ^ (c - 1)) ^ c := pow_le_pow_left₀ (by positivity) k1 c

theorem isIntegral_int_natCast_complex (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  have := MumfordTateTateForms.aut_int m
  rwa [Int.cast_natCast] at this

theorem cc_spec (h : Std Φ K l) : Φ.d.totalDegree < cc Φ ∧ ∀ μ, IsIntegral ℤ (Φ.b ^ (cc Φ - 1) * (Φ.d.coeff μ : ℂ)) ∧
    IsSmallAlgebraicInteger (2 ^ (cc Φ ^ 2 - cc Φ) / (Φ.d.support.card + 1)) (Φ.b ^ cc Φ * (Φ.d.coeff μ : ℂ)) := by
  have hb0 : Φ.b ≠ 0 := h.fam.toBase.b_dvd.2.1
  have hk : ∀ μ, ∃ k, IsIntegral ℤ ((Φ.b : ℂ) ^ k * (Φ.d.coeff μ : ℂ)) := by
    intro μ
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_integers₄ (K := K₀) hb0 le_rfl (Φ.d.coeff μ).2
    exact ⟨k, (mem_localizedIntegers_one_iff.1 (hk k le_rfl)).2⟩
  choose k hk using hk
  set k0 := Φ.d.support.sup k with hk0
  have hint : ∀ μ ∈ Φ.d.support, IsIntegral ℤ ((Φ.b : ℂ) ^ k0 * (Φ.d.coeff μ : ℂ)) := by
    intro μ hμ
    have e : (Φ.b : ℂ) ^ k0 * (Φ.d.coeff μ : ℂ) = (Φ.b : ℂ) ^ (k0 - k μ) * ((Φ.b : ℂ) ^ k μ * (Φ.d.coeff μ : ℂ)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hμ)]
    rw [e]
    exact ((isIntegral_int_natCast_complex _).pow _).mul (hk μ)
  choose H hH using fun μ : Φ.d.support => MumfordTateTateForms.aut_bound (hint μ.1 μ.2)
  set S : ℝ := ∑ ν, |H ν| with hS
  set A : ℝ := S * (Φ.d.support.card + 1) with hA
  set c := 2 * Φ.b + 1 + k0 + Φ.d.totalDegree + ⌈A⌉₊ with hc
  have hbR : (1 : ℝ) ≤ Φ.b := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb0
  have hN : (0 : ℝ) < Φ.d.support.card + 1 := by positivity
  have key : Φ.d.totalDegree < c ∧ ∀ μ, IsIntegral ℤ (Φ.b ^ (c - 1) * (Φ.d.coeff μ : ℂ)) ∧
      IsSmallAlgebraicInteger (2 ^ (c ^ 2 - c) / (Φ.d.support.card + 1)) (Φ.b ^ c * (Φ.d.coeff μ : ℂ)) := by
    refine ⟨by omega, fun μ => ?_⟩
    by_cases hμ : μ ∈ Φ.d.support
    · have ec1 : (Φ.b : ℂ) ^ (c - 1) * (Φ.d.coeff μ : ℂ) = (Φ.b : ℂ) ^ (c - 1 - k0) * ((Φ.b : ℂ) ^ k0 * (Φ.d.coeff μ : ℂ)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have ec : (Φ.b : ℂ) ^ c * (Φ.d.coeff μ : ℂ) = ((Φ.b ^ (c - k0) : ℕ) : ℂ) * ((Φ.b : ℂ) ^ k0 * (Φ.d.coeff μ : ℂ)) := by
        rw [Nat.cast_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      refine ⟨?_, ?_⟩
      · rw [ec1]; exact ((isIntegral_int_natCast_complex _).pow _).mul (hint μ hμ)
      · rw [ec]
        refine (IsSmallAlgebraicInteger.mul (isSmallAlgebraicInteger_natCast _) (hH ⟨μ, hμ⟩)).mono ?_
        have hH1 : H ⟨μ, hμ⟩ ≤ S := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun ν => |H ν|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hpow : ((Φ.b ^ (c - k0) : ℕ) : ℝ) ≤ (Φ.b : ℝ) ^ c := by
          rw [Nat.cast_pow]; exact pow_le_pow_right₀ hbR (Nat.sub_le _ _)
        have hc1 : 2 * Φ.b + 1 ≤ c := by omega
        have hc2 : ⌈A⌉₊ ≤ c := by omega
        have hg := pow_mul_le_two_pow_sq_sub (Φ.b : ℝ) A (by positivity) c (by exact_mod_cast hc1)
          ((Nat.le_ceil A).trans (by exact_mod_cast hc2))
        rw [le_div_iff₀ hN]
        calc ((Φ.b ^ (c - k0) : ℕ) : ℝ) * H ⟨μ, hμ⟩ * (Φ.d.support.card + 1)
            ≤ (Φ.b : ℝ) ^ c * S * (Φ.d.support.card + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ hN.le
              calc ((Φ.b ^ (c - k0) : ℕ) : ℝ) * H ⟨μ, hμ⟩ ≤ ((Φ.b ^ (c - k0) : ℕ) : ℝ) * S :=
                    mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
                _ ≤ (Φ.b : ℝ) ^ c * S := mul_le_mul_of_nonneg_right hpow hS0
          _ = (Φ.b : ℝ) ^ c * A := by rw [hA, mul_assoc]
          _ ≤ 2 ^ (c ^ 2 - c) := hg
    · have h0 : Φ.d.coeff μ = 0 := MvPolynomial.notMem_support_iff.1 hμ
      simp only [h0, ZeroMemClass.coe_zero, mul_zero]
      refine ⟨isIntegral_zero, ⟨isIntegral_zero, fun σ => ?_⟩⟩
      rw [map_zero, norm_zero]
      positivity
  exact Nat.sInf_mem (s := {c | Φ.d.totalDegree < c ∧ ∀ μ, IsIntegral ℤ (Φ.b ^ (c - 1) * (Φ.d.coeff μ : ℂ)) ∧
    IsSmallAlgebraicInteger (2 ^ (c ^ 2 - c) / (Φ.d.support.card + 1)) (Φ.b ^ c * (Φ.d.coeff μ : ℂ))}) ⟨c, key⟩

theorem bd_ne (h : Φ.Fam l) (τ) : bd Φ τ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.toBase.b_dvd.2.1)) (h.dom.2.2 τ τ.2)

theorem mem_field_of_mem_localizedIntegers₂ {b : ℕ} {x : ℂ} (hx : x ∈ IntegersAwayFrom₂ K₀ b) : x ∈ K₀ := by
  have hle : IntegersAwayFrom₂ K₀ b ≤ K₀.toSubalgebra.toSubring := by
    rw [IntegersAwayFrom₂, Subring.closure_le]
    rintro z (rfl | ⟨hz, -⟩)
    · show (b : ℂ)⁻¹ ∈ K₀
      exact inv_mem (natCast_mem K₀ b)
    · exact hz
  exact hle hx

theorem bd_pol (h : Std Φ K l) : ∃ D', pol Φ K (Φ.b * D') = bd Φ ∧ ∀ (j : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* ℂ),
    ‖j (Φ.b * D')‖ ≤ (2 + ‖fun i => j (MvPolynomial.X i)‖) ^ (cc Φ ^ 2 - 1) := by
  haveI := h.fin
  obtain ⟨hdeg, hcoef⟩ := cc_spec h
  have hc1 : 1 ≤ cc Φ := by omega
  have hmem : ∀ μ, (Φ.b : ℂ) ^ (cc Φ - 1) * (Φ.d.coeff μ : ℂ) ∈ IntegersAwayFrom₂ K 1 := fun μ =>
    mem_localizedIntegers_one_iff.2 ⟨mul_mem (pow_mem (natCast_mem K _) _) (h.le (mem_field_of_mem_localizedIntegers₂ (Φ.d.coeff μ).2)), (hcoef μ).1⟩
  let e : (Fin n →₀ ℕ) → IntegersAwayFrom₂ K 1 := fun μ => ⟨_, hmem μ⟩
  let D' : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) := ∑ μ ∈ Φ.d.support, MvPolynomial.monomial μ (e μ)
  have hj : ∀ j : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* ℂ, j (Φ.b * D') =
      ∑ μ ∈ Φ.d.support, (Φ.b : ℂ) * j (MvPolynomial.C (e μ)) * ∏ i, j (MvPolynomial.X i) ^ μ i := by
    intro j
    rw [map_mul, map_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_pow, map_prod, mul_assoc]
    simp only [map_pow]
  refine ⟨D', ?_, fun j => ?_⟩
  · funext τ
    have h1 := hj ((Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (pol Φ K))
    simp only [RingHom.comp_apply, Pi.evalRingHom_apply] at h1
    rw [h1]
    simp only [polynomialFunction_apply, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    show _ = (Φ.b : ℂ) ^ cc Φ * MvPolynomial.aeval (Φ.y τ) Φ.d
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    show (Φ.b : ℂ) * ((Φ.b : ℂ) ^ (cc Φ - 1) * (Φ.d.coeff μ : ℂ)) * _ = (Φ.b : ℂ) ^ cc Φ * ((Φ.d.coeff μ : ℂ) * _)
    rw [show (Φ.b : ℂ) ^ cc Φ = Φ.b * Φ.b ^ (cc Φ - 1) by rw [← pow_succ', Nat.sub_add_cancel hc1]]
    ring
  · obtain ⟨σ, hσ⟩ := exists_ringEquiv_extends_integers_hom (j.comp MvPolynomial.C)
    obtain ⟨r, hr⟩ : ∃ r, r = ‖(fun i => j (MvPolynomial.X i) : Fin n → ℂ)‖ := ⟨_, rfl⟩
    rw [← hr]
    have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
    have hxi : ∀ i, ‖j (MvPolynomial.X i)‖ ≤ r := fun i => hr ▸ norm_le_pi_norm (fun i => j (MvPolynomial.X i)) i
    have hx1 : (1 : ℝ) ≤ 2 + r := by linarith
    rw [hj]
    have hterm : ∀ μ ∈ Φ.d.support, ‖(Φ.b : ℂ) * j (MvPolynomial.C (e μ)) * ∏ i, j (MvPolynomial.X i) ^ μ i‖ ≤
        2 ^ (cc Φ ^ 2 - cc Φ) / (Φ.d.support.card + 1) * (2 + r) ^ (cc Φ - 1) := by
      intro μ hμ
      have h1 : (Φ.b : ℂ) * j (MvPolynomial.C (e μ)) = σ ((Φ.b : ℂ) ^ cc Φ * (Φ.d.coeff μ : ℂ)) := by
        have h2 := hσ (e μ)
        rw [RingHom.comp_apply] at h2
        rw [h2]
        show (Φ.b : ℂ) * σ ((Φ.b : ℂ) ^ (cc Φ - 1) * (Φ.d.coeff μ : ℂ)) = _
        rw [map_mul, map_mul, map_pow, map_pow, map_natCast, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hc1]
      rw [norm_mul, h1, norm_prod]
      refine mul_le_mul ((hcoef μ).2.2 σ) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖j (MvPolynomial.X i) ^ μ i‖ ≤ ∏ i, (2 + r) ^ μ i := by
            gcongr with i
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hxi i).trans (by linarith)) _
        _ = (2 + r) ^ (∑ i, μ i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 + r) ^ (cc Φ - 1) := by
            refine pow_le_pow_right₀ hx1 ?_
            have h3 := MvPolynomial.le_totalDegree hμ
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h3
            omega
    have hN : (Φ.d.support.card : ℝ) / (Φ.d.support.card + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hexp : cc Φ ^ 2 - cc Φ + (cc Φ - 1) = cc Φ ^ 2 - 1 := by
      have hcc : cc Φ ≤ cc Φ ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      generalize cc Φ ^ 2 = m at hcc ⊢
      omega
    calc ‖∑ μ ∈ Φ.d.support, (Φ.b : ℂ) * j (MvPolynomial.C (e μ)) * ∏ i, j (MvPolynomial.X i) ^ μ i‖
        ≤ ∑ μ ∈ Φ.d.support, ‖(Φ.b : ℂ) * j (MvPolynomial.C (e μ)) * ∏ i, j (MvPolynomial.X i) ^ μ i‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ Φ.d.support, 2 ^ (cc Φ ^ 2 - cc Φ) / (Φ.d.support.card + 1) * (2 + r) ^ (cc Φ - 1) := Finset.sum_le_sum hterm
      _ = (2 ^ (cc Φ ^ 2 - cc Φ) * ((Φ.d.support.card : ℝ) / (Φ.d.support.card + 1))) * (2 + r) ^ (cc Φ - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 ^ (cc Φ ^ 2 - cc Φ) * (2 + r) ^ (cc Φ - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ (cc Φ ^ 2 - cc Φ) * ((Φ.d.support.card : ℝ) / (Φ.d.support.card + 1))
              ≤ 2 ^ (cc Φ ^ 2 - cc Φ) * 1 := mul_le_mul_of_nonneg_left hN (by positivity)
            _ = 2 ^ (cc Φ ^ 2 - cc Φ) := mul_one _
      _ ≤ (2 + r) ^ (cc Φ ^ 2 - cc Φ) * (2 + r) ^ (cc Φ - 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)
      _ = (2 + r) ^ (cc Φ ^ 2 - 1) := by rw [← pow_add, hexp]

theorem reg_mem (h : Std Φ K l) (c : Φ.Reg) : (fun τ : Φ.T => c.1 τ) ∈ RegK Φ K := by
  have hb0 : Φ.b ≠ 0 := h.fam.toBase.b_dvd.2.1
  have hbC : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast hb0
  have hbinv : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ∈ RegK Φ K := Subring.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
  have hbdi : (bd Φ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have hconst : ∀ z ∈ IntegersAwayFrom₂ K 1, (fun _ : Φ.T => z) ∈ RegK Φ K := fun z hz =>
    pol_le (Subring.subset_closure (Or.inl ⟨z, hz, rfl⟩))
  rcases c with ⟨f, hf⟩
  show (fun τ : Φ.T => f τ) ∈ RegK Φ K
  change f ∈ Algebra.adjoin (IntegersAwayFrom₂ K₀ Φ.b) _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Subring.subset_closure (Or.inr (Or.inl rfl))
    · have hm := mul_mem (hconst _ (pow_mem (natCast_mem (IntegersAwayFrom₂ K 1) Φ.b) (cc Φ))) hbdi
      convert hm using 1
      funext τ
      simp only [Pi.mul_apply, Pi.inv_apply, bd, mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hbC), one_mul]
    · exact pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  | algebraMap r =>
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_integers₄ hb0 h.le r.2
    have hm := mul_mem (hconst _ (hk k le_rfl)) (pow_mem hbinv k)
    convert hm using 1
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    have e : (Φ.b : ℂ) ^ k * (r : ℂ) * (Φ.b : ℂ)⁻¹ ^ k = r := by
      rw [mul_comm ((Φ.b : ℂ) ^ k), mul_assoc, ← mul_pow, mul_inv_cancel₀ hbC, one_pow, mul_one]
    rw [e]
    rfl
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem denominator_eq_const_mul_eval : bd Φ = cst Φ ((Φ.b : ℂ) ^ cc Φ) *
    MvPolynomial.eval₂Hom ((cst Φ).comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) (yy Φ) Φ.d := by
  funext τ
  rw [Pi.mul_apply, evalHom_coordinate_apply_eq_aeval]
  rfl

theorem regularSubring_le_analyticSubring (h : Φ.Fam l) : RegK Φ K ≤ AnalyticFunctionRing h := by
  have polarization_condition : Pol Φ K ≤ AnalyticFunctionRing h := by
    rw [Pol, Subring.closure_le]
    rintro f (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
    · exact const_mem_analyticSubring h c
    · exact coordinate_mem_analyticFunctionRing h i
  have hbd : bd Φ ∈ AnalyticFunctionRing h := by
    rw [denominator_eq_const_mul_eval]
    exact mul_mem (const_mem_analyticSubring h _) (MvPolynomial.eval₂_mem (f := (cst Φ).comp (IntegersAwayFrom₂ K₀ Φ.b).subtype) (p := Φ.d)
      (fun μ _ => const_mem_analyticSubring h (Φ.d.coeff μ : ℂ)) (fun i => coordinate_mem_analyticFunctionRing h i))
  rw [RegK, Subring.closure_le]
  rintro f (hf | rfl | rfl | rfl)
  · exact polarization_condition hf
  · exact isAnalytic_restrict h h.an.1
  · exact inv_mem_analyticFunctionRing h hbd (bd_ne h)
  · exact const_mem_analyticSubring h ((Φ.b : ℂ)⁻¹)

theorem per_det (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) : (Φ.per τ).det ≠ 0 := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ hτ
  intro hdet
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hrow : ∀ a, ∑ b, (Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) (Φ.P τ) (Φ.η τ) a) b * v b = 0 := by
    intro a
    have e := congrFun hv0 a
    rw [Raw.per, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    have e2 := (mul_eq_zero.1 e).resolve_left (inv_ne_zero h2)
    simpa [Matrix.mulVec, dotProduct] using e2
  have hPv : Φ.P τ *ᵥ v = 0 := by
    funext i
    have := hrow (Fin.castAdd g i)
    have e : Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) (Φ.P τ) (Φ.η τ) (Fin.castAdd g i) = Φ.P τ i :=
      Fin.addCases_left i
    rw [e] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hηv : Φ.η τ *ᵥ v = 0 := by
    funext i
    have := hrow (Fin.natAdd g i)
    have e : Fin.addCases (motive := fun _ => Fin (g + g) → ℂ) (Φ.P τ) (Φ.η τ) (Fin.natAdd g i) = Φ.η τ i :=
      Fin.addCases_right i
    rw [e] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hEf : ∀ y, IntMatrixBilinearForm Θ.E v y = 0 := by
    intro y
    have := Θ.leg v y
    rw [hP, hη, hPv, hηv] at this
    simp only [dotProduct_zero, zero_dotProduct, sub_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h2
  have hvE : v ᵥ* (Φ.E.map (Int.cast : ℤ → ℂ)) = 0 := by
    funext j
    have := hEf (Pi.single j 1)
    rw [hE] at this
    simpa [IntMatrixBilinearForm, Matrix.vecMul, dotProduct, Pi.single_apply] using this
  have hu : IsUnit (Φ.E.map (Int.cast : ℤ → ℂ)) := by
    rw [← hE]
    exact Θ.unit.map (Int.castRingHom ℂ).mapMatrix
  have hd : (Φ.E.map (Int.cast : ℤ → ℂ)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  exact hd (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, hvE⟩)

end MumfordTateTateForms.LG

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
open Polynomial

theorem valuation_eq_one_iff_mem_and_inv_mem₉ {F : Type} [Field F] (R : ValuationSubring F) (a : F) :
    R.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ R ∧ a⁻¹ ∈ R := by
  rw [← R.valuation_le_one_iff, ← R.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h
    refine ⟨fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h, h.le, by rw [h, inv_one]⟩
  · rintro ⟨h0, h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).2 h0)).1 h2)

theorem valuation_map_eq_one_iff₃ {K F : Type} [Field K] [Field F] {O : ValuationSubring K} {R : ValuationSubring F} (κ : K →+* F)
    (h : ∀ a, κ a ∈ R ↔ a ∈ O) (a : K) : R.valuation (κ a) = 1 ↔ O.valuation a = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₉, valuation_eq_one_iff_mem_and_inv_mem₉, ← map_inv₀, h, h, _root_.map_ne_zero]

theorem valuation_aeval_eq_one_of_primitive {K k F : Type} [Field K] [Field k] [IsAlgClosed k] [Field F] [Algebra K F] {O : ValuationSubring K} {π : K → k}
    (hπ : IsResidueMap₂ O π) {R : ValuationSubring F} (h : ∀ a, algebraMap K F a ∈ R ↔ a ∈ O) {t : F}
    (ht : ∀ a ∈ O, R.valuation (t - algebraMap K F a) = 1) (A : O[X]) (hA : A.map hπ.hom ≠ 0) :
    R.valuation (aeval t (A.map (algebraMap O K))) = 1 := by
  have t1 : R.valuation t = 1 := by simpa using ht 0 O.zero_mem
  have h1 : ∀ B : O[X], B.map hπ.hom = 0 → R.valuation (aeval t (B.map (algebraMap O K))) < 1 := by
    intro B hB
    rw [aeval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, t1, one_pow, mul_one, coeff_map]
    refine lt_of_le_of_ne ((R.valuation_le_one_iff _).2 ((h _).2 (B.coeff i).2)) fun e => ?_
    have h2 : hπ.hom (B.coeff i) = 0 := by rw [← coeff_map, hB, coeff_zero]
    exact (hπ.ne_zero_iff (B.coeff i).2).2 ((valuation_map_eq_one_iff₃ _ h _).1 e) h2
  have h2 : ∀ s : Multiset k, ∃ B : O[X], B.map hπ.hom = (s.map fun a => X - C a).prod ∧
      R.valuation (aeval t (B.map (algebraMap O K))) = 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, by simp, by rw [Polynomial.map_one, map_one, map_one]⟩
    | cons a s ih =>
      obtain ⟨B, hB, hB'⟩ := ih
      obtain ⟨b, rfl⟩ := hπ.hom_surjective a
      refine ⟨(X - C b) * B, by simp [hB], ?_⟩
      rw [Polynomial.map_mul, map_mul, map_mul, hB', mul_one, Polynomial.map_sub, map_X, map_C, map_sub, aeval_X, aeval_C]
      exact ht b b.2
  obtain ⟨B, hB, hB'⟩ := h2 (A.map hπ.hom).roots
  obtain ⟨b, hb⟩ := hπ.hom_surjective (A.map hπ.hom).leadingCoeff
  have h3 : R.valuation (aeval t ((C b * B).map (algebraMap O K))) = 1 := by
    rw [Polynomial.map_mul, map_mul, map_mul, hB', mul_one, map_C, aeval_C]
    exact (valuation_map_eq_one_iff₃ _ h _).2 ((hπ.ne_zero_iff b.2).1 fun e => leadingCoeff_ne_zero.2 hA (hb.symm.trans e))
  have h4 := h1 (A - C b * B) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, hb, hB, sub_eq_zero]
    exact (IsAlgClosed.splits _).eq_prod_roots)
  rw [show A = C b * B + (A - C b * B) by ring, Polynomial.map_add, map_add, Valuation.map_add_eq_of_lt_left _ (h3.symm ▸ h4), h3]

theorem exists_valuation_mul_pow_eq_one {L F : Type} [Field L] [Field F] [Algebra L F] [FiniteDimensional L F] (R : ValuationSubring F) {f : F} (hf : f ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u : L, u ≠ 0 ∧ R.valuation (algebraMap L F u * f ^ n) = 1 := by
  obtain ⟨p, hp, e⟩ := IsAlgebraic.of_finite L f
  have key : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j → R.valuation (algebraMap L F (p.coeff i) * f ^ i) = R.valuation (algebraMap L F (p.coeff j) * f ^ j) →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ u : L, u ≠ 0 ∧ R.valuation (algebraMap L F u * f ^ n) = 1 := by
    intro i hi j hj hij hv
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hi' : algebraMap L F (p.coeff i) ≠ 0 := (_root_.map_ne_zero _).2 (mem_support_iff.1 hi)
    refine ⟨n + 1, n.succ_ne_zero, p.coeff (i + n + 1) / p.coeff i, div_ne_zero (mem_support_iff.1 hj) (mem_support_iff.1 hi), ?_⟩
    rw [show algebraMap L F (p.coeff (i + n + 1) / p.coeff i) * f ^ (n + 1) =
      (algebraMap L F (p.coeff (i + n + 1)) * f ^ (i + n + 1)) / (algebraMap L F (p.coeff i) * f ^ i) by
        rw [map_div₀]; field_simp; ring, map_div₀, ← hv]
    exact div_self ((Valuation.ne_zero_iff _).2 (mul_ne_zero hi' (pow_ne_zero _ hf)))
  obtain ⟨i, hi, hm⟩ := p.support.exists_max_image (fun i => R.valuation (algebraMap L F (p.coeff i) * f ^ i)) (support_nonempty.2 hp)
  by_contra hc
  have h0 : R.valuation (algebraMap L F (p.coeff i) * f ^ i) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 hi)) (pow_ne_zero _ hf))
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hi] at e
  refine h0 ?_
  rw [← Valuation.map_add_eq_of_lt_left _ (Valuation.map_sum_lt _ h0 (s := p.support.erase i)
    (f := fun j => algebraMap L F (p.coeff j) * f ^ j) fun j hj => ?_), e, map_zero]
  have hj' := Finset.mem_of_mem_erase hj
  refine lt_of_le_of_ne (hm j hj') fun hv => hc ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · exact key j hj' i hi h hv
  · exact key i hi j hj' h hv.symm

theorem gb1_holds : GaussValueGroup := by
  intro K _ _ _ k _ _ _ O π hπ M c ρ R hG
  refine ⟨fun A hA ⟨i, hi⟩ => ?_, fun f hf => ?_⟩
  · obtain ⟨A, rfl⟩ := IsResidueMap₂.lift_poly A hA
    refine valuation_aeval_eq_one_of_primitive hπ hG.1 hG.2 A fun e => ?_
    rw [coeff_map] at hi
    have h2 : hπ.hom (A.coeff i) = 0 := by rw [← coeff_map, e, coeff_zero]
    exact (hπ.ne_zero_iff (A.coeff i).2).2 hi h2
  have hρ : ρ ≠ 0 := by
    rintro rfl
    simpa using hG.2 0 O.zero_mem
  have hC : ∀ a, algebraMap (RatFunc K) M.F (RatFunc.C a) = M.κ a := fun a =>
    (IsScalarTower.algebraMap_apply K (RatFunc K) M.F a).symm
  have h1 : ∀ A : K[X], A ≠ 0 → ∃ a, R.valuation (M.κ a * algebraMap (RatFunc K) M.F (algebraMap _ _ A)) = 1 := by
    intro A hA
    obtain ⟨B, hB⟩ := IsResidueMap₂.aeval_t_surj c hρ A
    obtain ⟨a, -, A₀, h0, e⟩ := hπ.scale_poly B fun e => RatFunc.algebraMap_ne_zero hA (by rw [← hB, e, map_zero])
    have := valuation_aeval_eq_one_of_primitive hπ hG.1 hG.2 A₀ h0
    rw [e, map_mul, aeval_C] at this
    refine ⟨a, ?_⟩
    rw [← hB, ← aeval_algebraMap_apply, map_div₀, map_sub, hC, hC]
    exact this
  obtain ⟨n, hn, u, hu, e⟩ := exists_valuation_mul_pow_eq_one (L := RatFunc K) R hf
  obtain ⟨a, ha⟩ := h1 _ (RatFunc.num_ne_zero hu)
  obtain ⟨b, hb⟩ := h1 _ u.denom_ne_zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (Nat.pos_of_ne_zero hn)
  refine ⟨d, (pow_eq_one_iff_of_nonneg zero_le hn).1 ?_⟩
  have a0 := ((valuation_eq_one_iff_mem_and_inv_mem₉ _ _).1 ha).1
  have b0 := ((valuation_eq_one_iff_mem_and_inv_mem₉ _ _).1 hb).1
  have a1 := left_ne_zero_of_mul a0
  have a2 := right_ne_zero_of_mul a0
  have b2 := right_ne_zero_of_mul b0
  rw [← u.num_div_denom, map_div₀] at e
  generalize algebraMap (RatFunc K) M.F (algebraMap _ _ u.num) = p at *
  generalize algebraMap (RatFunc K) M.F (algebraMap _ _ u.denom) = q at *
  rw [← map_pow, mul_pow, ← map_pow, hd, map_div₀,
    show M.κ b / M.κ a * f ^ n = (p / q * f ^ n) * (M.κ b * q) / (M.κ a * p) by field_simp,
    map_div₀, map_mul, e, ha, hb, one_mul, div_one]
end ProPGrothendieck.NodalCurveReduction

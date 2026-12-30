import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.PrimitivePolynomials

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open IntermediateField Polynomial IsLocalRing
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L} {O : ValuationSubring K} {R : ValuationSubring L}
theorem exists_gaussPoint (t : Transcendental K x) (O : ValuationSubring K) : ∃ R, LiesOverGaussPoint O x R := by
  let P := RingHom.ker (mapRingHom (residue O))
  have : P.IsPrime := RingHom.ker_isPrime _
  let g : O[X] →+* L := (aeval x : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom O.subtype)
  have u : ∀ y : P.primeCompl, IsUnit (g y) := fun y => Ne.isUnit fun e => y.2 (by
    rw [(Polynomial.map_eq_zero_iff Subtype.val_injective).1 (transcendental_iff.1 t _ e)]
    exact P.zero_mem)
  obtain ⟨R, m, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  have k : ∀ A, R.valuation (g A) = 1 ↔ A ∉ P := fun A => by
    rw [← IsLocalization.lift_eq (S := Localization.AtPrime P) u]
    exact (R.valuation_eq_one_iff ⟨_, m _⟩).symm.trans ((isUnit_map_iff (RingHom.codRestrict _ R.toSubring m) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P A))
  have c : ∀ a ∈ O, algebraMap K L a ∈ R := fun a h => by
    have := m (algebraMap _ _ (C (⟨a, h⟩ : O)))
    rw [IsLocalization.lift_eq] at this
    simpa [g] using this
  refine ⟨R, fun a => ⟨fun h => by_contra fun n => ?_, c a⟩, fun a h => ?_⟩
  · have i := (O.mem_or_inv_mem a).resolve_left n
    have := (k (C ⟨_, i⟩)).1 (by
      rw [show g _ = algebraMap K L a⁻¹ by simp [g], NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉]
      exact ⟨by simpa using fun e : a = 0 => n (e ▸ O.zero_mem), c _ i, by simpa using h⟩)
    refine this (show Polynomial.map _ _ = 0 from ?_)
    rw [map_C, C_eq_zero, residue_eq_zero_iff, O.valuation_lt_one_iff, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or]
    exact .inr (by simpa using n)
  · have := (k (X - C ⟨a, h⟩)).2 ((monic_X_sub_C _).map _).ne_zero
    simpa [g] using this
theorem gaussPoint_valuation_algebraMap_lt_one_iff (G : LiesOverGaussPoint O x R) (a : K) : R.valuation (algebraMap K L a) < 1 ↔ O.valuation a < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, R.valuation_le_one_iff, O.valuation_le_one_iff, G.1, Ne, NodalCurveReduction.valuation_map_eq_one_iff₃ _ G.1]
variable [IsAlgClosed K]
theorem gaussPoint_exists_eq_C_mul_primitive (G : LiesOverGaussPoint O x R) (f : K[X]) : ∃ (b : K) (A : O[X]), f = C b * A.map O.subtype ∧ A.map (residue O) ≠ 0 ∧ R.valuation (aeval x (A.map O.subtype)) = 1 := by
  refine Submonoid.closure_induction ?_ ⟨1, 1, by simp⟩ ?_ (IsAlgClosed.splits f)
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨a, 1, by simp⟩
    by_cases n : a ∈ O
    · exact ⟨1, X + C ⟨a, n⟩, by simp, ((monic_X_add_C _).map _).ne_zero, by simpa using G.2 _ (neg_mem n)⟩
    have i := (O.mem_or_inv_mem a).resolve_left n
    have z : a ≠ 0 := fun e => n (e ▸ O.zero_mem)
    refine ⟨a, 1 + C ⟨_, i⟩ * X, by simp [mul_add, ← mul_assoc, ← C_mul, z, add_comm], fun e => by simpa using congrArg (coeff · 0) e, ?_⟩
    have : R.valuation (algebraMap K L a⁻¹ * x) < 1 := by
      rw [map_mul, show R.valuation x = 1 by simpa using G.2 0 O.zero_mem, mul_one, gaussPoint_valuation_algebraMap_lt_one_iff G, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or]
      exact .inr (by simpa using n)
    simpa using Valuation.map_one_add_of_lt _ this
  · rintro _ _ - - ⟨a, A, rfl, h, v⟩ ⟨b, B, rfl, k, w⟩
    refine ⟨a * b, A * B, by simp only [Polynomial.map_mul, C_mul]; ring, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, v, w]
    exact ⟨mul_ne_zero h k, mul_one _⟩
theorem gaussPoint_exists_eq_div_valuation_eq_one (G : LiesOverGaussPoint O x R) {u : L} (m : u ∈ K⟮x⟯) : ∃ (b : K) (f h : K[X]), R.valuation (aeval x f) = 1 ∧ R.valuation (aeval x h) = 1 ∧ u = aeval x (C b * f) / aeval x h := by
  obtain ⟨f, h, rfl⟩ := (mem_adjoin_simple_iff K u).1 m
  obtain ⟨a, A, rfl, -, v⟩ := gaussPoint_exists_eq_C_mul_primitive G f
  obtain ⟨b, B, rfl, -, w⟩ := gaussPoint_exists_eq_C_mul_primitive G h
  exact ⟨a / b, _, _, v, w, by simp only [map_mul, aeval_C, map_div₀]; ring⟩
theorem gaussPoints_holds : GaussPoints₂ := fun K L _ _ _ _ x t O => ⟨exists_gaussPoint t O, fun R G => ⟨fun f => by
  obtain ⟨b, A, rfl, h, v⟩ := gaussPoint_exists_eq_C_mul_primitive G f
  have h := leadingCoeff_ne_zero.2 h
  rw [leadingCoeff, coeff_map, Ne, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, O.valuation_eq_one_iff] at h
  have l : ∀ i, O.valuation b * O.valuation (A.coeff i) ≤ O.valuation b := fun i => mul_le_of_le_one_right' (O.valuation_le_one _)
  rw [← R.valuation_le_one_iff, map_mul, map_mul, v, mul_one, aeval_C, R.valuation_le_one_iff, G.1, gaussPoint_valuation_algebraMap_lt_one_iff G]
  simp only [← O.valuation_le_one_iff, coeff_C_mul, coeff_map, map_mul]
  exact ⟨⟨fun o i => (l i).trans o, fun o => by simpa [h] using o (A.map (residue O)).natDegree⟩, fun o i => (l i).trans_lt o, fun o => by simpa [h] using o (A.map (residue O)).natDegree⟩,
  fun u m r => by
    obtain ⟨b, f, h, -, w, rfl⟩ := gaussPoint_exists_eq_div_valuation_eq_one G m
    refine ⟨_, h, ?_, w, rfl⟩
    rwa [← R.valuation_le_one_iff, map_div₀, w, div_one, R.valuation_le_one_iff] at r, fun z i o => by
    have := adjoin.finiteDimensional i.isIntegral
    obtain ⟨n, n0, u, -, e⟩ := NodalCurveReduction.exists_valuation_mul_pow_eq_one (L := K⟮x⟯) (R.comap (algebraMap K⟮x⟯⟮z⟯ L)) (f := AdjoinSimple.gen _ z) fun e => o (congrArg Subtype.val e)
    have e : R.valuation (u.1 * z ^ n) = 1 := (NodalCurveReduction.valuation_map_eq_one_iff₃ (algebraMap K⟮x⟯⟮z⟯ L) (fun _ => Iff.rfl) _).2 e
    obtain ⟨b, f, h, v, w, s⟩ := gaussPoint_exists_eq_div_valuation_eq_one G u.2
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero n0)
    refine ⟨a, (pow_eq_one_iff_of_nonneg zero_le n0).1 ?_⟩
    rw [s] at e
    simpa [v, w, mul_pow] using e⟩⟩
end ProPGrothendieck.MarkedExtensions₂.M

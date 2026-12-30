import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem exists_valuationSubring_prolongation {F Ω : Type} [Field F] [Field Ω] (e : F →+* Ω) (O : ValuationSubring F) :
    ∃ V : ValuationSubring Ω, ∀ z, e z ∈ V ↔ z ∈ O := by
  obtain ⟨V, hV⟩ := (O.toLocalSubring.map e).exists_le_valuationSubring
  obtain ⟨h1, h2⟩ := LocalSubring.le_def.1 hV
  have h3 : ∀ z ∈ O, e z ∈ V := fun z hz => h1 ⟨z, hz, rfl⟩
  refine ⟨V, fun z => ⟨fun hz => ?_, h3 z⟩⟩
  by_contra hn
  have z0 : z ≠ 0 := fun h => hn (h ▸ O.zero_mem)
  have hi := (O.mem_or_inv_mem z).resolve_left hn
  obtain ⟨⟨_, w, hw, rfl⟩, hw'⟩ := (h2.map_nonunit ⟨e z⁻¹, z⁻¹, hi, rfl⟩ (IsUnit.of_mul_eq_one ⟨e z, hz⟩ (Subtype.ext (by
    change e z⁻¹ * e z = 1
    rw [← map_mul, inv_mul_cancel₀ z0, map_one])))).exists_right_inv
  have h4 : e z⁻¹ * e w = 1 := congrArg Subtype.val hw'
  rw [← map_mul, ← map_one e, e.injective.eq_iff, inv_mul_eq_one₀ z0] at h4
  exact hn (h4 ▸ hw)

theorem valuation_map_lt_one_iff_of_prolongation {F Ω : Type} [Field F] [Field Ω] (e : F →+* Ω) {O : ValuationSubring F} {W : ValuationSubring Ω}
    (h : ∀ z, e z ∈ W ↔ z ∈ O) (z : F) : W.valuation (e z) < 1 ↔ O.valuation z < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem exists_div_mem_of_finite {E : Type} [Field E] (O : ValuationSubring E) {s : Set E} (hs : s.Finite) {x : E} (hx : x ∈ s) (x0 : x ≠ 0) :
    ∃ a ∈ s, a ≠ 0 ∧ ∀ y ∈ s, y / a ∈ O := by
  obtain ⟨a, ha, h⟩ := Set.exists_max_image s O.valuation hs ⟨x, hx⟩
  have a0 : a ≠ 0 := fun e => x0 (by simpa [e] using h x hx)
  refine ⟨a, ha, a0, fun y hy => (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (h y hy) zero_le

theorem trace_ne_zero_of_valuation_sub_natCast_lt_one {E L F : Type} [Field E] [CharZero E] [Field L] [Algebra E L] [FiniteDimensional E L] [Field F] [CharZero F]
    {R : ValuationSubring L} {r : L → F} (hr : IsResidueMap₂ R r) {z : L} (h1 : R.valuation (z - 1) < 1)
    (h : ∀ S : ValuationSubring L, (∀ u, algebraMap E L u ∈ S ↔ algebraMap E L u ∈ R) → ∃ n : ℕ, S.valuation (z - n) < 1) :
    Algebra.trace E L z ≠ 0 := fun h0 => by
  let Ω := AlgebraicClosure L
  let s : L →ₐ[E] Ω := IsScalarTower.toAlgHom E L Ω
  obtain ⟨W, hW⟩ := exists_valuationSubring_prolongation s.toRingHom R
  have key : ∀ σ : L →ₐ[E] Ω, ∃ n : ℕ, W.valuation (σ z - n) < 1 ∧ (σ = s → n = 1) := fun σ => by
    by_cases e : σ = s
    · refine ⟨1, ?_, fun _ => rfl⟩
      have := (valuation_map_lt_one_iff_of_prolongation _ hW _).2 h1
      rw [map_sub, map_one] at this
      rw [e, Nat.cast_one]
      exact this
    · obtain ⟨n, hn⟩ := h (W.comap σ.toRingHom) fun u => by
        rw [← hW]
        change σ _ ∈ W ↔ s _ ∈ W
        rw [σ.commutes, s.commutes]
      have := (valuation_map_lt_one_iff_of_prolongation σ.toRingHom (fun _ => Iff.rfl) _).2 hn
      rw [map_sub, map_natCast] at this
      exact ⟨n, this, fun e' => (e e').elim⟩
  choose n hn hs using key
  have h2 := W.valuation.map_sum_lt one_ne_zero fun σ (_ : σ ∈ Finset.univ) => hn σ
  rw [Finset.sum_sub_distrib, ← trace_eq_sum_embeddings, h0, map_zero, zero_sub, Valuation.map_neg, ← Nat.cast_sum,
    ← map_natCast s.toRingHom, valuation_map_lt_one_iff_of_prolongation _ hW, ← hr.ker _ (natCast_mem _ _), hr.nat, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at h2
  exact one_ne_zero ((hs s rfl).symm.trans (h2 s (Finset.mem_univ _)))

theorem exists_basis_integral_iff_coords_reduce {E L E' V : Type} [Field E] [CharZero E] [Field L] [Algebra E L] [FiniteDimensional E L] [Field E'] [CharZero E'] [Fintype V]
    {F : V → Type} [∀ v, Field (F v)] [∀ v, Algebra E' (F v)] [∀ v, FiniteDimensional E' (F v)] (v1 : V) (R : V → ValuationSubring L)
    (r : ∀ v, L → F v) (hr : ∀ v, IsResidueMap₂ (R v) (r v)) (G : E → E' → Prop)
    (g1 : ∀ v u u', G u u' ↔ algebraMap E L u ∈ R v ∧ r v (algebraMap E L u) = algebraMap E' _ u')
    (g2 : ∀ v u, algebraMap E L u ∈ R v → ∃ u', G u u') (g3 : ∀ u', ∃ u, G u u')
    (h3 : ∀ v f, f ≠ 0 → ∃ a, (R v).valuation (algebraMap E L a * f) = 1) (h4 : ∀ g : ∀ v, F v, ∃ f, ∀ v, f ∈ R v ∧ r v f = g v)
    (h5 : ∀ v S, (∀ u, algebraMap E L u ∈ S ↔ algebraMap E L u ∈ R v) → ∃ w, R w = S) :
    ∃ b : Module.Basis (Fin (Module.finrank E' (∀ v, F v))) E L, ∀ f, ((∀ v, f ∈ R v) ↔ ∀ l, ∃ u', G (b.repr f l) u') ∧
      ((∀ v, (R v).valuation f < 1) ↔ ∀ l, G (b.repr f l) 0) := by
  let β := Module.finBasis E' (∀ v, F v)
  choose b hb using fun l => h4 (β l)
  have hS : ∀ (u : _ → E) (u' : _ → E'), (∀ l, G (u l) (u' l)) → ∀ w, ∑ l, u l • b l ∈ R w ∧ r w (∑ l, u l • b l) = (∑ l, u' l • β l) w := fun u u' h w => by
    have hm : ∀ l ∈ Finset.univ, u l • b l ∈ R w := fun l _ => by
      rw [Algebra.smul_def]; exact mul_mem ((g1 w _ _).1 (h l)).1 (hb l w).1
    refine ⟨sum_mem hm, ?_⟩
    rw [(hr w).sum _ _ hm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, (hr w).mul _ ((g1 w _ _).1 (h l)).1 _ (hb l w).1, ((g1 w _ _).1 (h l)).2, (hb l w).2, Pi.smul_apply, Algebra.smul_def]
  have hA : ∀ u : _ → E, ∃ w, ∀ l, (R w).valuation (algebraMap E L (u l)) ≤ (R w).valuation (∑ l, u l • b l) := fun u => by
    by_cases u0 : ∀ l, u l = 0
    · exact ⟨v1, fun l => by simp [u0]⟩
    obtain ⟨l1, h1⟩ := not_forall.1 u0
    obtain ⟨_, ⟨m, rfl⟩, m0, hm⟩ := exists_div_mem_of_finite ((R v1).comap (algebraMap E L)) (Set.finite_range u) ⟨l1, rfl⟩ h1
    choose u' hu using fun l => g2 v1 _ (hm _ ⟨l, rfl⟩)
    have h2 : ∑ l, u' l • β l ≠ 0 := fun e => by
      have := ((g1 v1 _ _).1 (hu m)).2
      rw [div_self m0, map_one, (hr v1).one, Fintype.linearIndependent_iff.1 β.linearIndependent u' e m, map_zero] at this
      exact one_ne_zero this
    obtain ⟨w, hw⟩ := Function.ne_iff.1 h2
    obtain ⟨k1, k2⟩ := hS _ _ hu w
    have k3 := ((hr w).ne_zero_iff k1).1 (k2 ▸ hw)
    have k4 : ∑ l, u l • b l = algebraMap E L (u m) * ∑ l, (u l / u m) • b l := by
      rw [← Algebra.smul_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_div_cancel₀ _ m0]
    refine ⟨w, fun l => ?_⟩
    rw [k4, map_mul, k3, ← mul_div_cancel₀ (u l) m0, map_mul, map_mul]
    exact mul_le_mul_right (((R w).valuation_le_one_iff _).2 ((g1 w _ _).1 (hu l)).1) _
  have hI : LinearIndependent E b := Fintype.linearIndependent_iff.2 fun u h l => by
    obtain ⟨w, hw⟩ := hA u
    simpa [h] using hw l
  have hT : ⊤ ≤ Submodule.span E (Set.range b) := by
    by_contra H
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => H e.ge)
    obtain ⟨x, rfl⟩ := ((Algebra.traceForm E L).toDual (traceForm_nondegenerate E L)).surjective φ
    have x0 : x ≠ 0 := fun e => φ0 (by rw [e, map_zero])
    choose a ha using fun v => h3 v x x0
    have a0 : ∀ v, a v ≠ 0 := fun v e => by simpa [e] using ha v
    obtain ⟨_, ⟨v, rfl⟩, -, hm⟩ := exists_div_mem_of_finite ((R v1).comap (algebraMap E L)) (Set.finite_range fun v => (a v)⁻¹) ⟨v1, rfl⟩ (inv_ne_zero (a0 v1))
    have hx : ∀ w, algebraMap E L (a v) * x ∈ R w := fun w => by
      obtain ⟨u', hu⟩ := g2 v1 _ (hm _ ⟨w, rfl⟩)
      have := mul_mem ((g1 w _ _).1 hu).1 (((R w).valuation_le_one_iff _).1 (ha w).le)
      rwa [← mul_assoc, ← map_mul, show (a w)⁻¹ / (a v)⁻¹ * a w = a v by field_simp [a0 w, a0 v]] at this
    choose u hu using fun l => g3 (β.repr (Pi.single v (r v (algebraMap E L (a v) * x))⁻¹) l)
    have k := hS _ _ hu
    rw [β.sum_repr] at k
    have : CharZero (F v) := charZero_of_injective_algebraMap (algebraMap E' _).injective
    have k1 : (R v).valuation (algebraMap E L (a v) * x * ∑ l, u l • b l - 1) < 1 := by
      rw [← (hr v).eq_iff (mul_mem (hx v) (k v).1) (one_mem _), (hr v).mul _ (hx v) _ (k v).1, (k v).2, Pi.single_eq_same, (hr v).one,
        mul_inv_cancel₀ (((hr v).ne_zero_iff (hx v)).2 (ha v))]
    refine trace_ne_zero_of_valuation_sub_natCast_lt_one (E := E) (hr v) k1 (fun S hS' => ?_) ?_
    · obtain ⟨w, rfl⟩ := h5 v S hS'
      by_cases e : w = v
      · exact ⟨1, by rw [e, Nat.cast_one]; exact k1⟩
      · refine ⟨0, ?_⟩
        rw [Nat.cast_zero, sub_zero, ← (hr w).ker _ (mul_mem (hx w) (k w).1), (hr w).mul _ (hx w) _ (k w).1, (k w).2,
          Pi.single_eq_of_ne e, mul_zero]
    · have k2 : Algebra.trace E L (x * ∑ l, u l • b l) = 0 :=
        hφ (sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
      rw [mul_assoc, ← Algebra.smul_def, map_smul, k2, smul_zero]
  refine ⟨Module.Basis.mk hI hT, fun f => ?_⟩
  have e : ∑ l, (Module.Basis.mk hI hT).repr f l • b l = f := by
    simpa only [Module.Basis.mk_apply] using (Module.Basis.mk hI hT).sum_repr f
  obtain ⟨w, hw⟩ := hA ((Module.Basis.mk hI hT).repr f)
  rw [e] at hw
  refine ⟨⟨fun h l => g2 w _ (((R w).valuation_le_one_iff _).1 ((hw l).trans (((R w).valuation_le_one_iff _).2 (h w)))), fun h v => ?_⟩,
    fun h l => ?_, fun h v => ?_⟩
  · choose u' hu using h
    exact e ▸ (hS _ _ hu v).1
  · have k1 := (hw l).trans_lt (h w)
    have k2 := ((R w).valuation_le_one_iff _).1 k1.le
    exact (g1 w _ _).2 ⟨k2, by rw [map_zero, (hr w).ker _ k2]; exact k1⟩
  · have k := hS _ (fun _ => 0) h v
    rw [e] at k
    exact ((hr v).ker _ k.1).1 (by simpa using k.2)

theorem exists_polynomial_coeff_eq_map {K k : Type} [Field K] [Field k] (f : K → k) (h : f 0 = 0) (A : Polynomial K) : ∃ A' : Polynomial k, ∀ i, A'.coeff i = f (A.coeff i) :=
  ⟨∑ i ∈ A.support, Polynomial.monomial i (f (A.coeff i)), fun i => by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with e
    · rfl
    · rw [not_not.1 e, h]⟩
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (c : K) {ρ : K} (hρ : ρ ≠ 0)
include hρ
theorem aeval_scaledCoord_linear_eq_X : Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) (Polynomial.C ρ * Polynomial.X + Polynomial.C c) = RatFunc.X := by
  have : (RatFunc.C ρ : RatFunc K) ≠ 0 := by simpa using hρ
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring
theorem aeval_scaledCoord_ne_zero {B : Polynomial K} (hB : B ≠ 0) : Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) B ≠ 0 := fun e =>
  RatFunc.transcendental_X (K := K) (by
    have k := aeval_scaledCoord_linear_eq_X c hρ
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at k
    exact k ▸ ((isIntegral_algebraMap.mul (IsAlgebraic.isIntegral ⟨B, hB, e⟩)).add isIntegral_algebraMap).isAlgebraic)
include h
theorem exists_G0_lift (u' : RatFunc k) : ∃ u, G0 O π c ρ u u' := by
  have : ∀ y, ∃ a ∈ O, π a = y ∧ (y = 0 → a = 0) := fun y => by
    by_cases e : y = 0
    · exact ⟨0, zero_mem _, h.zero.trans e.symm, fun _ => rfl⟩
    · obtain ⟨a, h1, h2⟩ := h.sur y
      exact ⟨a, h1, h2, fun e' => (e e').elim⟩
  choose s s1 s2 s3 using this
  obtain ⟨A, hA⟩ := exists_polynomial_coeff_eq_map s (s3 0 rfl) u'.num
  obtain ⟨B, hB⟩ := exists_polynomial_coeff_eq_map s (s3 0 rfl) u'.denom
  have B0 : B ≠ 0 := fun e => u'.denom_ne_zero (Polynomial.ext fun i => by rw [← s2 (u'.denom.coeff i), ← hB, e]; simpa using h.zero)
  refine ⟨_, A, B, u'.num, u'.denom, fun i => by simp only [hA, hB, s1, s2, and_self], u'.denom_ne_zero, div_mul_cancel₀ _ (aeval_scaledCoord_ne_zero c hρ B0), ?_⟩
  exact ((div_eq_iff (RatFunc.algebraMap_ne_zero u'.denom_ne_zero)).1 u'.num_div_denom).symm
theorem gaussReduction_or_ne_zero_and_inv_reduces_zero (u : RatFunc K) : (∃ u', G0 O π c ρ u u') ∨ (u ≠ 0 ∧ G0 O π c ρ u⁻¹ 0) := by
  obtain ⟨A, B, B0, e⟩ : ∃ A B : Polynomial K, B ≠ 0 ∧ u * Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) B =
      Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K) A := by
    have k : ∀ P : Polynomial K, Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ : RatFunc K)
        (P.comp (Polynomial.C ρ * Polynomial.X + Polynomial.C c)) = algebraMap _ _ P := fun P => by
      rw [Polynomial.aeval_comp, aeval_scaledCoord_linear_eq_X c hρ, RatFunc.aeval_X_left_eq_algebraMap]
    have d0 := RatFunc.algebraMap_ne_zero u.denom_ne_zero
    refine ⟨u.num.comp (Polynomial.C ρ * Polynomial.X + Polynomial.C c), u.denom.comp _, fun e => d0 (by rw [← k, e, map_zero]), ?_⟩
    rw [k, k]
    exact ((div_eq_iff d0).1 u.num_div_denom).symm
  obtain ⟨a, ha, a0, hm⟩ := exists_div_mem_of_finite O (A.finite_range_coeff.union B.finite_range_coeff) (Or.inr ⟨_, rfl⟩) (Polynomial.leadingCoeff_ne_zero.2 B0)
  obtain ⟨A', hA⟩ := exists_polynomial_coeff_eq_map π h.zero (A * Polynomial.C a⁻¹)
  obtain ⟨B', hB⟩ := exists_polynomial_coeff_eq_map π h.zero (B * Polynomial.C a⁻¹)
  have mA : ∀ i, (A * Polynomial.C a⁻¹).coeff i ∈ O := fun i => by
    rw [Polynomial.coeff_mul_C, ← div_eq_mul_inv]; exact hm _ (Or.inl ⟨i, rfl⟩)
  have mB : ∀ i, (B * Polynomial.C a⁻¹).coeff i ∈ O := fun i => by
    rw [Polynomial.coeff_mul_C, ← div_eq_mul_inv]; exact hm _ (Or.inr ⟨i, rfl⟩)
  by_cases b0 : B' = 0
  · obtain ⟨i, hi⟩ : a ∈ Set.range A.coeff := ha.resolve_right fun ⟨i, hi⟩ => by
      have := hB i
      rw [b0, Polynomial.coeff_mul_C, hi, mul_inv_cancel₀ a0, h.one] at this
      simp at this
    have u0 : u ≠ 0 := fun e' => aeval_scaledCoord_ne_zero c hρ (B := A) (fun e2 => a0 (by simp [← hi, e2])) (by rw [← e, e', zero_mul])
    refine Or.inr ⟨u0, _, _, B', A', fun i => ⟨mB i, mA i, hB i, hA i⟩, fun e' => ?_, ?_, by simp [b0]⟩
    · have := hA i
      rw [e', Polynomial.coeff_mul_C, hi, mul_inv_cancel₀ a0, h.one] at this
      simp at this
    · rw [map_mul, map_mul, ← e, ← mul_assoc, inv_mul_cancel_left₀ u0]
  · exact Or.inl ⟨_, _, _, A', B', fun i => ⟨mA i, mB i, hA i, hB i⟩, b0, by rw [map_mul, map_mul, ← e, mul_assoc],
      div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero b0)⟩
end

theorem gaussExtension_of_comap_eq {K : Type} [Field K] {O : ValuationSubring K} {M : CoordinatisedFunctionField K} {c ρ : K} {R S : ValuationSubring M.F} (h : IsGaussValuation₂ O M c ρ R)
    (hS : ∀ u, algebraMap (RatFunc K) M.F u ∈ S ↔ algebraMap (RatFunc K) M.F u ∈ R) : IsGaussValuation₂ O M c ρ S := by
  have hκ : ∀ a, M.κ a = algebraMap (RatFunc K) M.F (algebraMap K _ a) := fun a => IsScalarTower.algebraMap_apply K _ _ a
  refine ⟨fun a => by rw [← h.1, hκ, hS], fun a ha => ?_⟩
  have k := h.2 a ha
  rw [hκ, hκ, hκ, CoordinatisedFunctionField.x, ← map_sub, ← map_div₀, ← map_sub] at k ⊢
  refine le_antisymm ((S.valuation_le_one_iff _).2 ((hS _).2 ((R.valuation_le_one_iff _).1 k.le))) (not_lt.1 fun H => k.not_lt ?_)
  exact (valuation_map_lt_one_iff_of_prolongation _ (O := R.comap (algebraMap (RatFunc K) M.F)) (fun _ => Iff.rfl) _).2 ((valuation_map_lt_one_iff_of_prolongation _ hS _).1 H)

theorem gb3_of_ga1 : GaussValueGroupApproximation → DegreesAndIntegralBasis := by
  intro H K _ _ _ k _ _ _ O π h M I c ρ Φ hρ j
  obtain ⟨a1, a2, a3, a4⟩ := H K k O π h M I c ρ Φ hρ
  have g2 : ∀ u v, Φ.i v = j → algebraMap (RatFunc K) M.F u ∈ Φ.R v → ∃ u', G0 O π (c j) (ρ j) u u' := by
    rintro u v rfl hu
    refine (gaussReduction_or_ne_zero_and_inv_reduces_zero h _ (hρ _) u).resolve_right fun ⟨u0, k⟩ => ?_
    obtain ⟨k1, k2⟩ := (a4 v _ _).1 k
    have := (Φ.rs v).mul _ hu _ k1
    rw [k2, map_zero, mul_zero, ← map_mul, mul_inv_cancel₀ u0, map_one, (Φ.rs v).one] at this
    exact one_ne_zero this
  obtain ⟨v1, h1⟩ := a1 j
  obtain ⟨b, hb⟩ := exists_basis_integral_iff_coords_reduce (E := RatFunc K) (E' := RatFunc k) (V := {v // Φ.i v = j}) (F := fun v => (Φ.F v.1).F) ⟨v1, h1⟩
    (fun v => Φ.R v.1) (fun v => Φ.r v.1) (fun v => Φ.rs v.1) (G0 O π (c j) (ρ j)) (fun ⟨v, hv⟩ => by subst hv; exact a4 v)
    (fun v u => g2 u v.1 v.2) (exists_G0_lift h _ (hρ j))
    (fun v f f0 => by
      obtain ⟨a, ha⟩ := a2 v.1 f f0
      exact ⟨algebraMap K _ a, by rw [← IsScalarTower.algebraMap_apply]; exact ha⟩)
    (fun g => by
      obtain ⟨f, hf⟩ := a3 j fun v => if e : Φ.i v = j then g ⟨v, e⟩ else 0
      exact ⟨f, fun v => ⟨(hf v.1 v.2).1, (hf v.1 v.2).2.trans (dif_pos v.2)⟩⟩)
    (fun v S hS => by
      obtain ⟨w, ⟨w1, w2⟩, -⟩ := Φ.all _ S (gaussExtension_of_comap_eq (Φ.ga v.1) hS)
      exact ⟨⟨w, w1.trans v.2⟩, w2⟩)
  have e := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  refine ⟨?_, g2, b.reindex (finCongr e.symm), fun f => ?_⟩
  · rw [Module.finrank_pi_fintype] at e
    rw [Finset.sum_subtype (p := fun v => Φ.i v = j) _ (by simp)]
    exact e.symm
  · simp only [Module.Basis.repr_reindex_apply]
    exact ⟨(Subtype.forall'.trans (hb f).1).trans (finCongr e.symm).symm.surjective.forall,
      (Subtype.forall'.trans (hb f).2).trans (finCongr e.symm).symm.surjective.forall⟩
end ProPGrothendieck.NodalCurveReduction

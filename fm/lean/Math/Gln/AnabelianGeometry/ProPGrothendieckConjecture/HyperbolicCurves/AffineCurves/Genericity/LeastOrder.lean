import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DerivationCoordinates.IteratedDerivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.TangentBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
abbrev intDerivation (R : Type) [CommRing R] : Type := Derivation ℤ R R
def derivationValuesFree {k : Type} [Field k] (C : Set k) {n : ℕ} (a : Fin n → k) : Prop := ∀ b : Fin n → k, ∃ δ : intDerivation k, (∀ c ∈ C, δ c = 0) ∧ ∀ i, δ (a i) = b i
theorem exists_derivationValuesFree {F k : Type} [Field F] [Uncountable F] [Field k] [CharZero k] (j : F →+* k) (n : ℕ) : ∀ C : Set k, C.Finite → ∃ v : Fin n → F, derivationValuesFree C (j ∘ v) := by
  induction n with
  | zero => exact fun C _ => ⟨0, fun b => ⟨0, by simp, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro C f
    obtain ⟨v, hv⟩ := ih C f
    let K := IntermediateField.adjoin ℚ (C ∪ Set.range (j ∘ v))
    have : Countable K := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.le_aleph0_iff_set_countable.2 (f.union (Set.finite_range _)).countable)) le_rfl))
    obtain ⟨x, hx⟩ : ∃ x, Transcendental K (j x) := not_forall.1 fun h =>
      Set.not_countable_univ (((Algebraic.countable K k).preimage j.injective).mono fun x _ => h x)
    obtain ⟨ε, hε⟩ := exists_derivation_of_algebraicIndependent (x := fun _ : Unit => j x) (algebraicIndependent_unique_type_iff.2 hx) 1
    have z : ∀ c ∈ C ∪ Set.range (j ∘ v), ε c = 0 := fun c m => ε.map_algebraMap ⟨c, IntermediateField.subset_adjoin _ _ m⟩
    refine ⟨Fin.cons x v, fun b => ?_⟩
    obtain ⟨δ, d1, d2⟩ := hv (Fin.tail b)
    refine ⟨δ + (b 0 - δ (j x)) • ε.restrictScalars ℤ, fun c m => by simp [d1 c m, z c (.inl m)], fun i => ?_⟩
    refine Fin.cases (by simp [hε ()]) (fun i => ?_) i
    simpa [z (j (v i)) (.inr ⟨i, rfl⟩), Fin.tail] using d2 i
theorem derivation_aevalAeval_chain_rule {k : Type} [Field k] (Ψ : k[X][X]) : ∃ (Θ : k[X][X]) (S : Set k), S.Finite ∧ ∀ (R : Type) [CommRing R] [Algebra k R] (δ : intDerivation R) (x y : R),
    (∀ c ∈ S, δ (algebraMap k R c) = 0) → δ (aevalAeval x y Ψ) = aevalAeval x y Θ * δ x + aevalAeval x y (derivative Ψ) * δ y := by
  have ad : ∀ {P : k[X][X] → Prop}, (∀ p q, P p → P q → P (p + q)) → (∀ n m c, P (monomial n (monomial m c))) → ∀ Ψ, P Ψ := fun a m Ψ =>
    Ψ.induction_on' a fun n q => q.induction_on' (fun r s hr hs => (map_add (monomial n) r s).symm ▸ a _ _ hr hs) (m n)
  revert Ψ
  refine ad (fun p q ⟨a, S, f, ha⟩ ⟨b, T, g, hb⟩ => ⟨a + b, S ∪ T, f.union g, fun R _ _ δ x y h => ?_⟩)
    fun n m c => ⟨monomial n (derivative (monomial m c)), {c}, Set.finite_singleton c, fun R _ _ δ x y h => ?_⟩
  · simp only [map_add, ha R δ x y fun c m => h c (.inl m), hb R δ x y fun c m => h c (.inr m)]
    ring
  · rw [derivative_monomial, derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, map_natCast, aeval_C, aeval_X, h c rfl]
    ring
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {V : X.ValuationRings}
theorem eval_aevalAeval (v : IsPlaceTrivialOnConstants ℚ_[p] V) {x y : X.Ω} (a : x ∈ V) (b : y ∈ V) (Ψ : (Qb p)[X][X]) :
    aevalAeval x y Ψ ∈ V ∧ X.ev V (aevalAeval x y Ψ) = aevalAeval (X.ev V x) (X.ev V y) Ψ := by
  induction Ψ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, place_ev_add v hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | monomial n q =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rw [place_ev_mul v (aeval_mem_and_ev_aeval v a q).1 (pow_mem b n), (aeval_mem_and_ev_aeval v a q).2, place_ev_pow v b]
    exact ⟨mul_mem (aeval_mem_and_ev_aeval v a q).1 (pow_mem b n), by simp⟩
theorem derivation_eval_cofinite (hp : p ≠ 2) {D : Derivation (Qb p) X.Ω X.Ω} (d : D t = 1) (f : X.Ω) : ∃ S : Set (Qb p), S.Finite ∧ ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z},
    D f ∈ V ∧ (f ∈ V → ∀ δ : intDerivation (Qb p), (∀ c ∈ S, δ c = 0) → δ (X.ev V f) = X.ev V (D f) * δ (X.ev V t)) := by
  obtain ⟨Ψ, z, n⟩ := exists_aevalAeval_eq_zero_derivative_ne_zero X.dim (transcendental_of_derivation_eq_one₂ d) f
  obtain ⟨Θ, S, fS, e⟩ := derivation_aevalAeval_chain_rule Ψ
  have E := ((ev_holds₂ p X hp).2 t (transcendental_of_derivation_eq_one₂ d)).2.2
  have m : ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, D f ∈ V := by
    by_cases o : D f = 0
    · simp [o]
    · exact (E _ o).mono fun z h V v => ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h V v)).1
  refine ⟨S, fS, ((E _ n).and m).mono fun _ h V v => ⟨h.2 V v, fun o δ k => ?_⟩⟩
  have A := eval_aevalAeval v.1 v.2.1 o
  have e1 := e _ δ (X.ev V t) (X.ev V f) k
  have e2 := congrArg (X.ev V) (e _ (D.restrictScalars ℤ) t f fun c _ => D.map_algebraMap c)
  rw [← (A _).2, ← (A _).2, ← (A _).2, z, place_ev_zero v.1, map_zero] at e1
  simp only [z, map_zero, Derivation.restrictScalars_apply, d, mul_one] at e2
  rw [place_ev_zero v.1, place_ev_add v.1 (A _).1 (mul_mem (A _).1 (h.2 V v)), place_ev_mul v.1 (A _).1 (h.2 V v)] at e2
  exact mul_left_cancel₀ ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h.1 V v)).2 (by linear_combination δ (X.ev V t) * e2 - e1)
theorem exists_finite_place_representatives (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) {Z : Set (Qb p)} (f : Z.Finite) :
    ∃ R ⊆ X.PP t Z, R.Finite ∧ ∀ V ∈ X.PP t Z, ∃ W ∈ R, ∃ s ∈ J, s • W = V := by
  have : (J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ hp ht le g).1⟩
  have E := ((ev_holds₂ p X hp).2 t ht).2.1
  choose U hU using fun z => (E z).1
  refine ⟨Set.image2 (fun z (q : _ ⧸ J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))) => q.out.1⁻¹ • U z) Z .univ, ?_, f.image2 _ Set.finite_univ, fun V v => ?_⟩
  · rintro _ ⟨z, m, q, -, rfl⟩
    exact smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem q.out.2) (PP_mono (by simpa) (hU z))
  · obtain ⟨s, m, e⟩ := (E _).2 V ⟨v.1, v.2.1, rfl⟩ _ (hU _)
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf _) ⟨s, m⟩
    refine ⟨_, ⟨_, v.2.2, (⟨s, m⟩ : X.PointwiseFixingSubgroup _), trivial, rfl⟩, j.1.1, j.2, ?_⟩
    simp [hj, ← e, smul_smul]
theorem sum_smul_mem_and_eval_sum (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} (a : Fin n → Qb p) {G : Fin n → X.Ω} (h : ∀ i, G i ∈ V) : ∑ i, a i • G i ∈ V ∧ X.ev V (∑ i, a i • G i) = ∑ i, a i * X.ev V (G i) := by
  simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
  have := fun i (_ : i ∈ Finset.univ) => mul_mem (c_mem_valuationSubring v (a i)) (h i)
  exact ⟨sum_mem this, (place_ev_sum v _ _ this).trans (Finset.sum_congr rfl fun i _ => place_ev_c_mul v _ (h i))⟩
theorem valuation_le_free_combination (v : IsPlaceTrivialOnConstants ℚ_[p] V) {n : ℕ} {a : Fin n → Qb p} {G : Fin n → X.Ω} {C : Set (Qb p)} (fr : derivationValuesFree C a) (h : ∀ i j, G i / G j ∈ V → X.ev V (G i / G j) ∈ C) :
    ∀ H ∈ Submodule.span (Qb p) (Set.range G), V.valuation H ≤ V.valuation (∑ i, a i • G i) := by
  classical
  intro H m
  induction m using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => exact V.valuation.map_add_le hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring v c))).trans hx
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => V.valuation (G i)
    refine (hj i).trans ?_
    by_cases o : G j = 0
    · simp [o]
    have m : ∀ i, G i / G j ∈ V := fun i => (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hj i) zero_le)
    have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(sum_smul_mem_and_eval_sum v a m).1, fun z => by
      obtain ⟨δ, d1, d2⟩ := fr (Pi.single j 1)
      have := congrArg δ ((sum_smul_mem_and_eval_sum v a m).2.symm.trans z)
      simp [d2, fun i => d1 _ (h i j (m i)), Pi.single_apply, o, placeValue_one v] at this⟩
    have e : ∑ i, a i • G i = G j * ∑ i, a i • (G i / G j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, mul_div_cancel₀ _ o]
    rw [e, map_mul, u, mul_one]
end ProPGrothendieck.HyperbolicCurves

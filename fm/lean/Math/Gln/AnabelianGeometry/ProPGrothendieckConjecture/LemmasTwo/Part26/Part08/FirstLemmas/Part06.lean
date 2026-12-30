import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
theorem normalizedValueCondition_of_eqOn (K : IntermediateField (Qb p) F) {w w' : AbsoluteValue F ℝ} (hw : NormalizedValueCondition p w) (h1 : IsNonarchimedean w')
    (h2 : ∀ a ∈ K, w' a = w a) : NormalizedValueCondition p w' :=
  ⟨h1, fun c => (h2 _ (K.algebraMap_mem c)).trans (hw.2 c)⟩
theorem exists_abs_ne_one_of_normalizedValueCondition (K : IntermediateField (Qb p) F) {w : AbsoluteValue F ℝ} (hw : NormalizedValueCondition p w) : ∃ a ∈ K, a ≠ 0 ∧ w a ≠ 1 := by
  have hp : ‖((p : ℕ) : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hp3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  refine ⟨algebraMap _ F ((p : ℕ) : Qb p), K.algebraMap_mem _, ?_, ?_⟩
  · intro h0
    have h1 := hw.2 ((p : ℕ) : Qb p)
    rw [h0, map_zero, hp] at h1
    linarith
  · rw [hw.2, hp]
    exact hp3.ne
theorem exists_values_of_conjugates_minpoly_coeff_le (K : IntermediateField (Qb p) F) [Algebra.IsAlgebraic K F] {w : AbsoluteValue F ℝ} (hw : NormalizedValueCondition p w) (x : F) :
    ∃ W : Multiset (AbsoluteValue F ℝ), W.card = (minpoly K x).natDegree ∧ (∀ w' ∈ W, NormalizedValueCondition p w' ∧ ∀ a ∈ K, w' a = w a) ∧
      w ((minpoly K x).coeff 0) = (W.map fun w' => w' x).prod ∧
      ∀ ρ : ℝ, (∀ w' ∈ W, w' x ≤ ρ) → ∀ i, w ((minpoly K x).coeff i) ≤ ρ ^ ((minpoly K x).natDegree - i) := by
  obtain ⟨W, h1, h2, h3, h4⟩ := abs_minpoly_coeff_le_of_conjugate_values K w hw.1 (exists_abs_ne_one_of_normalizedValueCondition K hw) x
  exact ⟨W, h1, fun w' hw' => ⟨normalizedValueCondition_of_eqOn K hw (h2 w' hw').1 (h2 w' hw').2, (h2 w' hw').2⟩, h3, h4⟩
theorem abs_minpoly_coeff_le_pow_of_forall_values_le (K : IntermediateField (Qb p) F) [Algebra.IsAlgebraic K F] {w : AbsoluteValue F ℝ} (hw : NormalizedValueCondition p w) (x : F)
    (ρ : ℝ) (h : ∀ w', NormalizedValueCondition p w' → (∀ a ∈ K, w' a = w a) → w' x ≤ ρ) (i : ℕ) :
    w ((minpoly K x).coeff i) ≤ ρ ^ ((minpoly K x).natDegree - i) := by
  obtain ⟨W, -, h2, -, h4⟩ := exists_values_of_conjugates_minpoly_coeff_le K hw x
  exact h4 ρ (fun w' hw' => h w' (h2 w' hw').1 (h2 w' hw').2) i
theorem pow_card_le_multiset_prod₃ (ρ : ℝ) (hρ : 0 ≤ ρ) (M : Multiset ℝ) (h : ∀ m ∈ M, ρ ≤ m) : ρ ^ M.card ≤ M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons m M ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (h m (Multiset.mem_cons_self m M)) (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (pow_nonneg hρ _)
      (hρ.trans (h m (Multiset.mem_cons_self m M)))
theorem pow_natDegree_le_abs_minpoly_coeff_zero (K : IntermediateField (Qb p) F) [Algebra.IsAlgebraic K F] {w : AbsoluteValue F ℝ} (hw : NormalizedValueCondition p w) (x : F)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ∀ w', NormalizedValueCondition p w' → (∀ a ∈ K, w' a = w a) → ρ ≤ w' x) :
    ρ ^ (minpoly K x).natDegree ≤ w ((minpoly K x).coeff 0) := by
  obtain ⟨W, h1, h2, h3, -⟩ := exists_values_of_conjugates_minpoly_coeff_le K hw x
  rw [h3, ← h1, ← Multiset.card_map (fun w' : AbsoluteValue F ℝ => w' x) W]
  refine pow_card_le_multiset_prod₃ ρ hρ _ fun m hm => ?_
  obtain ⟨w', hw', rfl⟩ := Multiset.mem_map.1 hm
  exact h w' (h2 w' hw').1 (h2 w' hw').2
theorem valuation_lt_one_iff_inv_not_mem₄ (A : ValuationSubring F) {y : F} (hy : y ≠ 0) : A.valuation y < 1 ↔ y⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hy))]
theorem hasNoPoleOverDisc_minpoly_coeff (K : IntermediateField (Qb p) F) {u : F} (hu : Transcendental (Qb p) u) (huK : u ∈ K) {x : F}
    (hx : HasNoPoleOverDisc p u x) (i : ℕ) : HasNoPoleOverDisc p u ((minpoly K x).coeff i : F) := by
  intro V c hV hc hlt
  have hne : u - algebraMap _ F c ≠ 0 := fun h0 => hu (by
    rw [sub_eq_zero.1 h0]
    exact isAlgebraic_algebraMap c)
  have hmem : u - algebraMap _ F c ∈ K := K.sub_mem huK (K.algebraMap_mem c)
  refine minpoly_coeff_mem_valuationSubring₂ K V x (fun V' hV' => hx V' c ⟨?_, ?_⟩ hc ?_) i
  · intro h0
    have h1 : (u - algebraMap _ F c)⁻¹ ∈ V' := h0 ▸ ValuationSubring.mem_top _
    exact (valuation_lt_one_iff_inv_not_mem₄ V hne).1 hlt ((hV' _ (K.inv_mem hmem)).1 h1)
  · intro y hy
    obtain ⟨c', rfl⟩ : y ∈ (algebraMap (Qb p) F).range := minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy.isIntegral))
    exact (hV' _ (K.algebraMap_mem c')).2 (hV.2 _ (isAlgebraic_algebraMap c'))
  · exact (valuation_lt_one_iff_inv_not_mem₄ V' hne).2 fun h1 => (valuation_lt_one_iff_inv_not_mem₄ V hne).1 hlt ((hV' _ (K.inv_mem hmem)).1 h1)
theorem minpoly_coeff_mem_boundedOverDisc (K L : IntermediateField (Qb p) F) [Algebra.IsAlgebraic K F] {u : F} (hu : Transcendental (Qb p) u)
    (huK : u ∈ K) {x : F} (hx : x ∈ Bd u L) (i : ℕ) : ((minpoly K x).coeff i : F) ∈ Bd u K :=
  ⟨((minpoly K x).coeff i).2, hasNoPoleOverDisc_minpoly_coeff K hu huK hx.2.1 i, fun w hw => by
    have h1 := abs_minpoly_coeff_le_pow_of_forall_values_le K hw.1 x 1 (fun w' h1 h2 => hx.2.2 w' ⟨h1, fun c => by
      rw [h2 _ (K.sub_mem huK (K.algebraMap_mem c))]
      exact hw.2 c⟩) i
    simpa using h1⟩
theorem isAlgebraic_of_intermediateField_le {A K : IntermediateField (Qb p) F} (h : A ≤ K) [Algebra.IsAlgebraic A F] : Algebra.IsAlgebraic K F :=
  ⟨fun x => by
    obtain ⟨q, hq, hq0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) x
    refine ⟨q.map (IntermediateField.inclusion h).toRingHom, (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hq, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hq0⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H

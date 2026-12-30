import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem mem_valuationSubring_of_isAlgebraic_int {Ω : Type} [Field Ω] [CharZero Ω] (W : ValuationSubring Ω) (h : ∀ q : ℕ, q.Prime → (q : Ω)⁻¹ ∈ W) {c : Ω} (a : IsAlgebraic ℤ c) : c ∈ W := by
  have k : ∀ n : ℕ, (n : Ω)⁻¹ ∈ W := fun n => by
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p n i j => rw [Nat.cast_mul, mul_inv]; exact mul_mem (h p i) j
  obtain ⟨n, n0, i⟩ := a.exists_integral_multiple
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul n).tower_top (A := W))
  have : ((n.natAbs * n.natAbs : ℕ) : Ω) * c = y := by rw [← Int.cast_natCast, Int.natAbs_mul_self, ← zsmul_eq_mul, mul_smul]; exact e.symm
  rw [← inv_mul_cancel_left₀ (a := ((n.natAbs * n.natAbs : ℕ) : Ω)) (by simpa using n0) c, this]
  exact mul_mem (k _) y.2
theorem senTheoryCharts_of_placeModelReduction (_ : RootFixingSubgroupProperties) (va : FrameValuationStatement) (t1 : T1) : ValuationTrivialOnAlgebraicNumbers := by
  intro _ _ F Ω _ _ _ _ _ j D S y h
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have iv : ∀ (W : ValuationSubring Ω) {a : Ω}, W.valuation a = 1 → a⁻¹ ∈ W := fun W a e => (W.valuation_le_one_iff _).1 (by simp [e])
  obtain ⟨-, -, -, V, g, k, -⟩ := va 2 F Ω j D _ _ (h 2 Nat.prime_two)
  by_cases o : ∀ q : ℕ, q.Prime → V.valuation q = 1
  · exact ⟨2, Nat.prime_two, fun W w c => w.unique g ▸ mem_valuationSubring_of_isAlgebraic_int V fun q i => iv V (o q i)⟩
  push Not at o
  obtain ⟨q, i, o⟩ := o
  replace o := ((V.valuation_le_one_iff _).2 (natCast_mem V q)).lt_of_ne o
  have := Fact.mk i
  obtain ⟨cy, -, -, W, w, -, u, -⟩ := va q F Ω j D _ _ (h q i)
  have sq : ∀ i a, IterateFixesPowerRoots q ⇑(y q i ^ 2) a ↔ IterateFixesPowerRoots q (y q i) a := fun i a => ⟨fun ⟨m, b, e⟩ => ⟨2 * m, by omega, fun n z f => by rw [Function.iterate_mul]; exact e n z f⟩,
    fun ⟨m, b, e⟩ => ⟨m, b, fun n z f => (Function.iterate_mul _ 2 m ▸ mul_comm m 2 ▸ Function.iterate_mul _ m 2 ▸ Function.iterate_fixed (e n z f) 2 :)⟩⟩
  let U := V.ofLE ⟨⟨⟨⟨{a | ∃ N : ℕ, (q : Ω) ^ N * a ∈ V}, fun ⟨N, a⟩ ⟨M, b⟩ => ⟨N + M, by convert mul_mem a b using 1; ring⟩⟩, 0, by simp⟩,
    fun ⟨N, a⟩ ⟨M, b⟩ => ⟨N + M, by convert add_mem (mul_mem (pow_mem (natCast_mem V q) M) a) (mul_mem (pow_mem (natCast_mem V q) N) b) using 1; ring⟩, 0, by simp⟩, fun ⟨N, a⟩ => ⟨N, by simpa using a⟩⟩ fun a b => ⟨0, by simpa using b⟩
  have le : U ≤ W := w.2 fun a e t => (sq t a).1 (t1 q Ω (y q t ^ 2).toRingEquiv V (fun b => by
    obtain ⟨m, x, -, z⟩ := (MulAction.stabilizer (Ω ≃ₐ[F] Ω) b).exists_pow_mem_of_index_ne_zero (have := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := F) b); Subgroup.index_ne_zero_of_finite) (y q t ^ 2)
    exact ⟨m, x, (congrFun (AlgEquiv.coe_pow _ m) b).symm.trans z⟩) (cy t) (k _ (pow_mem ((h q i).mem t).1 2)) o W (fun b f => (sq t b).2 (w.1 b f t)) u a (by
    obtain ⟨N, x⟩ := (U.valuation_le_one_iff a).1 e.le
    obtain ⟨M, z⟩ := iv U e
    exact ⟨N + M, by convert mul_mem (pow_mem (natCast_mem V q) M) x using 1; ring, by convert mul_mem (pow_mem (natCast_mem V q) N) z using 1; ring, by rintro rfl; simp at e⟩))
  refine ⟨q, i, fun W' w' c => w'.unique w ▸ mem_valuationSubring_of_isAlgebraic_int W fun r b => ?_⟩
  by_cases e : r = q
  · exact e ▸ iv W u
  refine le (⟨0, mul_mem (pow_mem (natCast_mem V q) 0) (iv V (by_contra fun n => ?_))⟩)
  obtain ⟨s, t, x⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes b i).2 e)
  have m : ∀ (s : ℤ) (a : Ω), V.valuation a < 1 → V.valuation (s * a) < 1 := fun s a l => map_mul V.valuation _ _ ▸ mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V s)) zero_le l
  exact (V.valuation.map_add_lt (m s r (((V.valuation_le_one_iff _).2 (natCast_mem V r)).lt_of_ne n)) (m t q o)).ne (by rw [← V.valuation.map_one]; congr 1; exact_mod_cast x)
end ProPGrothendieck.Birational₂

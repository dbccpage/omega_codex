import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Genericity.GenericDifferences

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Filter Matrix Topology
section
variable {K n : Type} [NontriviallyNormedField K] [Fintype n] [DecidableEq n]
def cyclicTripleSumMap (o : n) (a : n → K) (V : Matrix n n K) : (n × n → K) →ₗ[K] (n × n → K) where
  toFun t x := if x.1 = o ∨ x.2 = o ∨ x.1 = x.2 then t x else ∑ k, (t (x.1, x.2) + t (x.2, k) + t (k, x.1)) *
    (V x.1 x.2 * V x.2 k * V k x.1 - V x.2 x.1 * V x.1 k * V k x.2) * ((a x.1 - a k)⁻¹ + (a x.2 - a k)⁻¹)
  map_add' t u := by
    ext x
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  map_smul' c t := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
theorem generic_imp_exists_eq_sub_potential [CharZero K] [Nonempty n] (a : n → K) (h1 : ∀ i j, i ≠ j → a i ≠ a j) (h2 : ∀ i j k, i ≠ j → i ≠ k → a i - a k ≠ -(a j - a k)) :
    ∀ᶠ V in residual (Matrix n n K), (∀ i j, V i j ≠ 0) ∧ ∀ t : n → n → K, (∀ i j, t i j = -t j i) →
    (∀ i j, i ≠ j → ∑ k, (t i j + t j k + t k i) * (V i j * V j k * V k i - V j i * V i k * V k j) * ((a i - a k)⁻¹ + (a j - a k)⁻¹) = 0) →
    ∃ τ : n → K, ∀ i j, t i j = τ i - τ j := by
  obtain ⟨o⟩ := ‹Nonempty n›
  refine .and (by simpa only [eventually_all] using fun i j => (continuousPolynomialOnLines.en (K := K) i j).res (of fun _ _ => 1) (by simp)) ?_
  refine (c1_inj (K := K) (cyclicTripleSumMap o a) (fun t x => ?_) (of fun i j => if i = o then a j else 1) ?_).mono fun V hV t t1 t2 => ⟨fun i => t i o, fun i j => ?_⟩
  · simp only [cyclicTripleSumMap, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact .const _
    · exact .sum fun k => ((continuousPolynomialOnLines.const _).mul ((((continuousPolynomialOnLines.en _ _).mul (.en _ _)).mul (.en _ _)).sub (((continuousPolynomialOnLines.en _ _).mul (.en _ _)).mul (.en _ _)))).mul (.const _)
  · rw [injective_iff_map_eq_zero]
    intro t ht
    have e := congrFun ht
    simp only [cyclicTripleSumMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at e
    ext ⟨i, j⟩
    have := e (i, j)
    split_ifs at this with h
    · exact this
    simp only [not_or] at h
    obtain ⟨x, y, z⟩ := h
    have e1 : t (j, o) = 0 := by simpa using e (j, o)
    have e2 : t (o, i) = 0 := by simpa using e (o, i)
    rw [Finset.sum_eq_single o (fun k _ k1 => by simp [x, y, k1]) (by simp)] at this
    simp only [e1, e2, of_apply, x, y, if_true, if_false, add_zero, one_mul, mul_eq_zero, sub_eq_zero] at this
    rcases this with (h | h) | h
    · exact h
    · exact (h1 _ _ z h).elim
    · rw [add_eq_zero_iff_eq_neg, ← inv_neg, _root_.inv_inj] at h
      exact (h2 _ _ _ z x h).elim
  · have d i : t i i = 0 := self_eq_neg.1 (t1 i i)
    have := (injective_iff_map_eq_zero _).1 hV (fun x => t x.1 x.2 - (t x.1 o - t x.2 o)) (by
      ext ⟨i, j⟩
      simp only [cyclicTripleSumMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · rcases h with rfl | rfl | rfl
        · rw [d, t1 i j]; ring
        · rw [d]; ring
        · rw [d]; ring
      · rw [← t2 i j fun e => h (.inr (.inr e))]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    exact sub_eq_zero.1 (congrFun this (i, j))
omit [DecidableEq n] in
theorem c1_baire [CompleteSpace K] : BaireSpace (Matrix n n K) := inferInstanceAs (BaireSpace (n → n → K))
theorem exists_antisymm_row_sum_zero_offDiag_ne_zero [CharZero K] [CompleteSpace K] (h : 3 ≤ Fintype.card n) : ∃ s : n → n → K, (∀ i j, s i j = -s j i) ∧ (∀ i, ∑ j, s i j = 0) ∧ ∀ i j, i ≠ j → s i j ≠ 0 := by
  have := c1_baire (K := K) (n := n)
  have : ∀ᶠ t in residual (Matrix n n K), ∀ i j, i ≠ j → (Fintype.card n : K) * (t i j - t j i) + ∑ k, (t j k - t k j) - ∑ k, (t i k - t k i) ≠ 0 := by
    simp only [eventually_all]
    intro i j ij
    refine ((((continuousPolynomialOnLines.const _).mul ((continuousPolynomialOnLines.en _ _).sub (.en _ _))).add (.sum fun k => (continuousPolynomialOnLines.en _ _).sub (.en _ _))).sub (.sum fun k => (continuousPolynomialOnLines.en _ _).sub (.en _ _))).res (single i j 1) ?_
    simp [single_apply, ij, ij.symm]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
    rw [hc]
    push_cast
    intro e
    exact Nat.cast_add_one_ne_zero (R := K) c (by linear_combination e)
  obtain ⟨t, ht⟩ := (dense_of_mem_residual this).nonempty
  refine ⟨_, fun i j => by ring, fun i => ?_, ht⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [Finset.sum_comm (f := fun x y => t y x)]
  ring
theorem c1_ker [CharZero K] [CompleteSpace K] (h : 3 ≤ Fintype.card n) (a : n → K) (V : Matrix n n K) (h1 : ∀ i j, i ≠ j → a i ≠ a j) (h2 : ∀ i j, V i j ≠ 0) :
    ∃ β γ : Matrix n n K, diagonal a * γ - γ * diagonal a + (V * β - β * V) = 0 ∧ ∀ i j, i ≠ j → V i j * β j i - V j i * β i j ≠ 0 := by
  obtain ⟨s, s1, s2, s3⟩ := exists_antisymm_row_sum_zero_offDiag_ne_zero (K := K) h
  obtain ⟨β, hβ⟩ : ∃ β : Matrix n n K, ∀ i j, V i j * β j i - V j i * β i j = 2 * s i j :=
    ⟨of fun i j => s j i / V j i, fun i j => by
      simp only [of_apply, mul_div_cancel₀ _ (h2 _ _)]
      rw [s1 j i]; ring⟩
  refine ⟨β, of fun i j => -(V * β - β * V) i j / (a i - a j), ?_, fun i j ij => by simp [hβ, s3 i j ij]⟩
  ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply, Matrix.zero_apply]
  by_cases ij : i = j
  · subst ij
    have : (V * β - β * V) i i = 2 * ∑ j, s i j := by
      simp only [Matrix.sub_apply, mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, ← hβ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp [this, s2]
  · have := sub_ne_zero.2 (h1 i j ij)
    field_simp
    ring
theorem c1_sc [Nonempty n] (a : n → K) (V Z : Matrix n n K) (h1 : ∀ i j, i ≠ j → a i ≠ a j) (h2 : ∀ i j, V i j ≠ 0)
    (z1 : Z * diagonal a = diagonal a * Z) (z2 : Z * V = V * Z) : ∃ s, Z = scalar n s := by
  obtain ⟨o⟩ := ‹Nonempty n›
  obtain ⟨z, rfl⟩ : ∃ z, Z = diagonal z := ⟨fun i => Z i i, by
    ext i j
    by_cases ij : i = j
    · simp [ij]
    have := congrFun (congrFun z1 i) j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_ne _ ij]
    exact (mul_eq_mul_right_iff.1 this).resolve_left (h1 i j ij).symm⟩
  refine ⟨z o, ?_⟩
  rw [scalar_apply]
  congr 1
  ext i
  have := congrFun (congrFun z2 i) o
  rw [mul_diagonal, diagonal_mul, mul_comm] at this
  exact mul_left_cancel₀ (h2 _ _) this
end
theorem c1_lift {K T E F : Type} [NontriviallyNormedField K] [CompleteSpace K] [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] (Φ : T → E →ₗ[K] F) (h : ∀ x, Continuous fun t => Φ t x) (t₀ : T) (x : E)
    (s : Function.Surjective (Φ t₀)) (hx : Φ t₀ x = 0) : ∃ y : T → E, Tendsto y (𝓝 t₀) (𝓝 x) ∧ ∀ᶠ t in 𝓝 t₀, Φ t (y t) = 0 := by
  obtain ⟨R, hR⟩ := (Φ t₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  have := FiniteDimensional.complete K F
  let G (t : T) : F →L[K] F := LinearMap.toContinuousLinearMap (Φ t ∘ₗ R)
  have c : Continuous G := continuous_clm_apply.2 fun y => h (R y)
  have g : G t₀ = 1 := by
    ext y
    exact LinearMap.congr_fun hR y
  have u : ∀ᶠ t in 𝓝 t₀, IsUnit (G t) := (Units.isOpen.preimage c).mem_nhds (by simp [g])
  have i : ContinuousAt (fun t => Ring.inverse (G t)) t₀ := (NormedRing.inverse_continuousAt (1 : (F →L[K] F)ˣ)).comp_of_eq c.continuousAt g
  refine ⟨fun t => x - R (Ring.inverse (G t) (Φ t x)), ?_, u.mono fun t ht => ?_⟩
  · have : ContinuousAt (fun t => x - R (Ring.inverse (G t) (Φ t x))) t₀ :=
      continuousAt_const.sub (R.continuous_of_finiteDimensional.continuousAt.comp (i.clm_apply (h x).continuousAt))
    simpa [ContinuousAt, hx] using this
  · have := congrArg (fun f : F →L[K] F => f (Φ t x)) (Ring.mul_inverse_cancel _ ht)
    rw [map_sub, sub_eq_zero]
    exact this.symm
end ProPGrothendieck.SurfaceGroupOuterActions.A

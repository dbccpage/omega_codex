import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Subgroup Filter Topology
section
variable {F Ω Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ] (v : Valuation Ω Γ) {g : Ω ≃ₐ[F] Ω} (h : ∀ x, v (g x) = v x)
include h
theorem apply_eq_of_pow_apply_eq_of_valuation_lt {n : ℕ} (hn : v n = 1) {y : Ω} (e : (g ^ n) y = y) (s : g y - y ≠ 0 → v (g (g y - y) - (g y - y)) < v (g y - y)) : g y = y := by_contra fun o => by
  replace o := sub_ne_zero.2 o
  have z0 := (v.ne_zero_iff).2 o
  have a : ∀ i : ℕ, v ((g ^ i) (g y - y) - (g y - y)) < v (g y - y) := fun i => by
    induction i with
    | zero => simpa [zero_lt_iff] using o
    | succ i ih =>
      rw [← h, map_sub] at ih
      simpa [pow_succ'] using v.map_add_lt ih (s o)
  have b := v.map_sum_lt z0 fun i (_ : i ∈ Finset.range n) => a i
  have c : ∀ i : ℕ, (g ^ i) (g y - y) = (g ^ (i + 1)) y - (g ^ i) y := fun i => by simp [pow_succ]
  simp only [c] at b
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub fun i => (g ^ i) y, e] at b
  simp only [pow_zero, AlgEquiv.one_apply, sub_self, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, hn, one_mul, lt_irrefl] at b
variable (i : ∀ x, v x ≤ 1 → v (g x - x) < 1)
include i
theorem valuation_apply_mul_sub_lt {y c w : Ω} (hw : v w ≤ 1) (s : v (g y - c * y) < v y) : v (g (w * y) - c * (w * y)) < v y := by
  have e : g (w * y) - c * (w * y) = (g w - w) * g y + w * (g y - c * y) := by rw [map_mul]; ring
  rw [e]
  refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
  · rw [h]
    exact mul_lt_of_lt_one_left (zero_le.trans_lt s) (i w hw)
  · exact (mul_le_of_le_one_left' hw).trans_lt s
theorem valuation_pow_apply_sub_lt₂ {y c : Ω} (hc : v c ≤ 1) (s : v (g y - c * y) < v y) (k : ℕ) : v ((g ^ k) y - c ^ k * y) < v y := by
  induction k with
  | zero => simpa using zero_le.trans_lt s
  | succ k ih =>
    rw [← h, map_sub] at ih
    simpa [pow_succ', mul_assoc] using v.map_add_lt ih (valuation_apply_mul_sub_lt v h i (w := c ^ k) (by rw [map_pow]; exact pow_le_one' hc k) s)
theorem exists_rootOfUnity_valuation_sub_lt {n : ℕ} (n0 : 0 < n) {ζ : Ω} (z : IsPrimitiveRoot ζ n) {y : Ω} (y0 : y ≠ 0) (e : (g ^ n) y = y) : ∃ c, c ^ n = 1 ∧ v (g y - c * y) < v y := by
  classical
  have z0 := zero_lt_iff.2 ((v.ne_zero_iff).2 y0)
  have a := valuation_pow_apply_sub_lt₂ v h i (y := y) (c := g y / y) (by rw [map_div₀, h, div_self z0.ne']) (by simpa [y0] using z0) n
  rw [e, ← one_sub_mul, map_mul, mul_lt_iff_lt_one_left z0, v.map_sub_swap] at a
  have b := congrArg (Polynomial.eval (g y / y)) (Polynomial.X_pow_sub_one_eq_prod n0 z)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at b
  rw [b, map_prod] at a
  by_contra! w
  refine a.not_ge (Finset.one_le_prod' fun c m => ?_)
  have := w c ((Polynomial.mem_nthRootsFinset n0 1).1 m)
  rwa [← div_mul_cancel₀ (g y) y0, ← sub_mul, map_mul, le_mul_iff_one_le_left z0] at this
omit h
theorem conj_inertia_mem_topologicalClosure_zpowers [CharZero Ω] [IsAlgClosed Ω] [IsGalois F Ω] (h : ∀ k : ℕ, ∀ x, v ((g ^ k) x) = v x) (hn : ∀ n : ℕ, n ≠ 0 → v n = 1) {d : Ω ≃ₐ[F] Ω} (hd : ∀ x, v (d x) = v x) :
    d * g * d⁻¹ ∈ (zpowers g).topologicalClosure := by
  refine mem_closure_iff.2 fun O o m => ?_
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (show Continuous fun a => d * g * d⁻¹ * a⁻¹ by fun_prop)) (by simpa using m)
  have := quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have n0 : U.toSubgroup.index ≠ 0 := index_ne_zero_of_finite
  have : NeZero U.toSubgroup.index := ⟨n0⟩
  have h1 : ∀ x, v (g x) = v x := by simpa using h 1
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω U.toSubgroup.index
  obtain ⟨k, -, hk⟩ := z.eq_pow_of_pow_eq_one (ξ := d ζ) (by rw [← map_pow, z.pow_eq_one, map_one])
  refine ⟨g ^ k, ?_, k, by simp⟩
  generalize ha : (g ^ k)⁻¹ * (d * g * d⁻¹) = a
  have a1 : ∀ x, (g ^ k) (a x) = d (g (d.symm x)) := fun x => by rw [← ha, ← AlgEquiv.mul_apply, mul_inv_cancel_left]; rfl
  have d1 : ∀ x, v (d.symm x) = v x := fun x => by rw [← hd, d.apply_symm_apply]
  suffices a ∈ U.toSubgroup by simpa [← ha, mul_assoc] using hU this
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩).le ((mem_fixingSubgroup_iff _ _).2 fun y hy => ?_)
  have f : ∀ (b : Ω ≃ₐ[F] Ω), ∀ y ∈ fixedField U.toSubgroup, (b ^ U.toSubgroup.index) y = y := fun b y m => (mem_fixedField_iff _ _).1 m _ (U.toSubgroup.pow_index_mem b)
  refine apply_eq_of_pow_apply_eq_of_valuation_lt v (fun x => by rw [← h k, a1, hd, h1, d1]) (hn _ n0) (f a y hy) fun y0 => ?_
  have m : a y - y ∈ fixedField U.toSubgroup := sub_mem ((mem_fixedField_iff _ _).2 fun u hu =>
    a.symm_apply_eq.1 ((mem_fixedField_iff _ _).1 hy (a⁻¹ * u * a) (U.isNormal'.conj_mem' u hu a))) hy
  generalize a y - y = y at y0 m
  obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_valuation_sub_lt v h1 i (Nat.pos_of_ne_zero n0) z y0 (f g y m)
  obtain ⟨l, -, rfl⟩ := z.eq_pow_of_pow_eq_one c1
  have b1 := valuation_apply_mul_sub_lt v h1 i (w := d.symm y / y) (by rw [map_div₀, d1, div_self ((v.ne_zero_iff).2 y0)]) c2
  rw [div_mul_cancel₀ _ y0, ← hd, map_sub, map_mul, map_pow, ← hk, d.apply_symm_apply, pow_right_comm] at b1
  have b2 := valuation_pow_apply_sub_lt₂ v h1 i ((pow_le_one_iff n0).1 (by rw [← map_pow, c1, map_one])) c2 k
  rw [← h k, map_sub, a1]
  simpa using v.map_sub_lt b1 b2
end
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ClassTwoFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.LinearUniqueness

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.M
section
variable (p : ℕ) [Fact p.Prime] (V σ : Type) [Group V] [TopologicalSpace V]
def polynomialCoeffFamilies : Subsemiring (V → SurfaceGroupOuterActions.PS p σ) where
  carrier := {F | ∀ I, IsPolynomialInHoms fun v => coeff I (F v)}
  mul_mem' a b I := by
    classical
    simp only [Pi.mul_apply, coeff_mul]
    rw [← Finset.sum_fn]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (a x.1) (b x.2)
  one_mem' I := Subalgebra.algebraMap_mem _ (coeff I 1)
  add_mem' a b I := Subalgebra.add_mem _ (a I) (b I)
  zero_mem' _ := Subalgebra.zero_mem _
variable {p V}
theorem extensionByZero_con {f : V → ℂ_[p]} (h : IsPolynomialInHoms f) : Continuous f := by
  induction h using Algebra.adjoin_induction with
  | mem φ m => exact m.1
  | algebraMap => exact continuous_const
  | add _ _ _ _ u v => exact u.add v
  | mul _ _ _ _ u v => exact u.mul v
theorem Pa_ring_choose {f : V → ℂ_[p]} (h : IsPolynomialInHoms f) (n : ℕ) : IsPolynomialInHoms fun v => Ring.choose (f v) n := by
  have : Polynomial.aeval f (descPochhammer ℤ n) ∈ (Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | Continuous φ ∧ ∀ u v, φ (u * v) = φ u + φ v}).restrictScalars ℤ :=
    Algebra.adjoin_le (R := ℤ) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℤ f)
  have := Subalgebra.smul_mem _ ((Subalgebra.mem_restrictScalars ℤ).1 this) (n.factorial : ℂ_[p])⁻¹
  unfold IsPolynomialInHoms
  convert this using 1
  ext v
  rw [Ring.choose_eq_smul, Pi.smul_apply, Polynomial.aeval_pi_apply₂, Polynomial.aeval_eq_smeval]
end
theorem universal_character_coeff_polynomial : M.ForAllGroupsWithGenerators fun p _ V _ _ _ z => ∀ ch c, IsUniversalKoszulData z ch c → ⇑ch ∈ polynomialCoeffFamilies p V _ := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf ch d ⟨u1, u2, _⟩
  have e0 : ∀ v, ch v 0 = 1 := fun v => ((u2 0).2 v).2
  have e1 : ∀ i x y, ch (x * y) (.single i 1) = ch x (.single i 1) + ch y (.single i 1) := fun i x y => by
    rw [map_mul, (C.coeff_mul_single_one_and_two i _ _).1, e0, e0]; ring
  have e2 : ∀ i j, ch (Sum.elim a b j) (.single i 1) = ((if i = j then 1 else 0 : ℕ) : ℂ_[p]) := fun i j => by
    rw [u1]
    show coeff (.single i 1) (1 + X j : SurfaceGroupOuterActions.PS p _) = _
    simp [coeff_one, coeff_X, Finsupp.single_left_inj]
  choose φ f1 f2 using fun i : Fin g ⊕ Fin g => s3_sub (p := p) (fun _ : Unit => X i) fun _ => constantCoeff_X i
  let G : V → SurfaceGroupOuterActions.PS p _ := ∏ i, fun v => φ i (PowerSeries.binomialSeries ℂ_[p] (ch v (.single i 1)))
  have m : G ∈ polynomialCoeffFamilies p V _ := prod_mem fun i _ K => by
    obtain ⟨S, x, -, e⟩ := f2 i K
    simp only [coeff_apply, e]
    rw [← Finset.sum_fn]
    refine Subalgebra.sum_mem _ fun I _ => Subalgebra.smul_mem _ ?_ (x I)
    convert Pa_ring_choose (Algebra.subset_adjoin ⟨(u2 (.single i 1)).1, e1 i⟩) (I ()) using 1
    unfold IsPolynomialInHoms
    congr! 2 with v
    exact mul_one _
  convert m
  refine funext (mk_ind hP sf ⟨⟨{v | ch v = G v}, fun {x y} s t => ?_⟩, ?_⟩ (mk_cl (fun I => (u2 I).1) fun I => extensionByZero_con (m I)) fun j => ?_)
  · show _ = _
    rw [map_mul, s, t]
    simp only [G, Finset.prod_apply, e1, PowerSeries.binomialSeries_add, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (map_mul _ _ _).symm
  · show _ = _
    have : ∀ i, ch 1 (.single i 1) = 0 := fun i => by simpa using e1 i 1 1
    simp only [G, Finset.prod_apply, this, PowerSeries.binomialSeries_zero]
    rw [map_one]
    exact (Finset.prod_eq_one fun i _ => map_one _).symm
  · show _ = _
    simp only [G, Finset.prod_apply, e2, PowerSeries.binomialSeries_nat]
    rw [Finset.prod_eq_single j (fun i _ n => by rw [if_neg n]; exact map_one _) (by simp), if_pos rfl, pow_one, u1, ← f1 j ()]
    exact ((map_add (φ j) 1 (X ())).trans (by rw [map_one])).symm
theorem exists_metabelian_jet_on_commutator : M.ForAllGroupsWithGenerators fun p _ V _ _ _ _ => ∀ k (P : V → ℂ_[p]), IsPolynomialOfDegreeLt (k + 1) P → IsPolynomialInHoms P → ∃ (f : V → ℂ_[p]) (x y : V), IsPolynomialOfDegreeLt (k + 3) f ∧ (∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) ∧
    (∀ w, f (w * (x * y * x⁻¹ * y⁻¹)) - f w = P w ∧ f (x * y * x⁻¹ * y⁻¹ * w) - f w = P 1) ∧ ((∀ w, ‖P w‖ ≤ 1) → ∀ w, ‖f w‖ ≤ 1) := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf k P P1 P2
  obtain ⟨ch, d, u⟩ := unipotent_matrix_property_of_filtration A.ring_filtration_property p V g a b hP sf
  have sp := ((linearUniqueness_main p V g a b hP sf ch d _ u).2.2 P P1).1 P2
  have pv := (linearUniqueness_main p V g a b hP sf ch d (k + 3) u).2.1
  have pa := universal_character_coeff_polynomial p V g a b hP sf ch d u
  set F := (Finsupp.finite_of_degree_lt (σ := Fin g ⊕ Fin g) (k + 1)).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree < k + 1 := by simp [F]
  obtain ⟨x, hx⟩ : ∃ x : _ → ℂ_[p], ∀ w, P w = ∑ I ∈ F, x I * coeff I (ch w) := by
    refine Submodule.span_induction (p := fun P _ => ∃ x : _ → ℂ_[p], ∀ w, P w = ∑ I ∈ F, x I * coeff I (ch w)) ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨x, s⟩ ⟨y, t⟩ => ⟨x + y, fun w => by simp [s, t, add_mul, Finset.sum_add_distrib]⟩) (fun r _ _ ⟨x, s⟩ => ⟨r • x, fun w => by simp [s, Finset.mul_sum, mul_assoc]⟩) sp
    rintro _ ⟨I, o, rfl⟩
    exact ⟨Pi.single I 1, fun w => by simp [Pi.single_apply, (hF I).2 o]; rfl⟩
  obtain ⟨u1, u2, u3⟩ := u
  let i : Fin g := ⟨0, by have := sf.1; omega⟩
  obtain ⟨j, j1, j2, -⟩ := mk_four sf.1 (.inl i) (.inr i) (.inr i)
  obtain ⟨w1, w2, w3⟩ := u3 j (.inr i)
  generalize Sum.elim a b = z at *
  have c1 : ch (z (.inl i) * z j * (z (.inl i))⁻¹ * (z j)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, mul_right_comm (ch (z _)), ← map_mul ch, mul_inv_cancel, map_one, one_mul, ← map_mul ch, mul_inv_cancel, map_one]
  have c2 : d j (.inr i) (z (.inl i) * z j * (z (.inl i))⁻¹ * (z j)⁻¹) = monomial (.single (.inl i) 2) 1 := by
    have := w1 (z (.inl i) * z j * (z (.inl i))⁻¹ * (z j)⁻¹) (z j * z (.inl i))
    rw [c1, show _ * _ = z (.inl i) * z j by group, w1 (z _), w1 (z _), w3, w3, u1] at this
    rw [← X_pow_eq]
    simp only [j1.symm, j2, if_false, if_true, M.fx, Sum.elim_inr, reduceCtorEq] at this
    linear_combination -this
  refine ⟨fun w => ∑ I ∈ F, x I * coeff (I + .single (.inl i) 2) (d j (.inr i) w), z (.inl i), z j, ⟨continuous_finsetSum _ fun I _ => by exact continuous_const.mul (w2 _).1, fun l e => ?_⟩,
    fun y => ?_, fun w => ?_, fun n w => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I o => (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) ((w2 _).2 w).1)⟩
  · rw [← Finset.sum_fn]
    refine (map_sum (iteratedDifferenceLinearMap l) _ _).trans (Finset.sum_eq_zero fun I o => (map_smul (iteratedDifferenceLinearMap l) (x I) _).trans (smul_eq_zero_of_right _ (((pv _ ?_).2 _ _).2 l e)))
    have := (hF I).1 o
    rw [map_add, Finsupp.degree_single]
    omega
  · simp only [w1, map_add, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]
    rw [← Finset.sum_fn]
    exact Subalgebra.sum_mem _ fun I _ => Subalgebra.smul_mem _ (mul_mem pa (show (fun _ => d j (.inr i) y) ∈ polynomialCoeffFamilies p V _ from fun J => Subalgebra.algebraMap_mem _ _) _) _
  · generalize z (.inl i) * z j * (z (.inl i))⁻¹ * (z j)⁻¹ = v at c1 c2
    simp only [w1, c1, c2, hx, map_add, mul_add, Finset.sum_add_distrib, add_sub_cancel_left, one_mul, add_sub_cancel_right, coeff_add_mul_monomial, mul_one, true_and, map_one]
    exact Finset.sum_congr rfl fun I _ => by rw [← one_mul (monomial _ _), coeff_add_mul_monomial, mul_one]
  have t : ∀ (L : List (Fin g ⊕ Fin g)) w, ‖∑ I ∈ F, x I * coeff I ((L.map X).prod * ch w)‖ ≤ 1 := fun L => by
    induction L with
    | nil => simpa [hx] using n
    | cons s L h =>
      intro w
      rw [show _ * ch w = (L.map X).prod * ch (z s * w) - (L.map X).prod * ch w by rw [map_mul, u1, List.map_cons, List.prod_cons]; ring]
      simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _) ((norm_neg _).trans_le (h _)))
  have := t I.toMultiset.toList 1
  rw [prod_map_X_eq_monomial_toFinsupp] at this
  simpa [coeff_monomial, o] using this
end ProPGrothendieck.IR

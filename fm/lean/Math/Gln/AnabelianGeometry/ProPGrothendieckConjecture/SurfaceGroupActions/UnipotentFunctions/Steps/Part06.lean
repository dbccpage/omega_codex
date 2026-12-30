import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FamilySpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RegularRepresentation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.A (coeff_matrix_mul_eq_sum_antidiagonal norm_coeff_matrix_mul_le₂ exists_block_representation_of_dualNumber rpU rpU_mul_rpU rpU_one_zero)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
theorem norm_iteratedDifference_rep_coeff_le (ρ : X.Q →* Matrix n n (PS p σ)) (w : ℕ → (σ →₀ ℕ) → ℝ) (h : ∀ i j I J, w i I * w j J ≤ w (i + j) (I + J)) (a : ∀ y k l I, ‖ρ y k l I‖ ≤ w 0 I)
    (L : List X.Q) (b : ∀ x ∈ L, ∀ k l I, ‖(ρ x - 1) k l I‖ ≤ w 1 I) (k l I y) : ‖IteratedDifference₂ L (fun q => ρ q k l I) y‖ ≤ w L.length I := by
  obtain ⟨P, u, v⟩ : ∃ P : Matrix n n (PS p σ), (∀ k l I, ‖P k l I‖ ≤ w L.length I) ∧ ∀ y, IteratedDifference₂ L (fun q => ρ q k l I) y = (P * ρ y) k l I := by
    induction L with
    | nil => exact ⟨ρ 1, a 1, fun y => by rw [← map_mul, one_mul]; rfl⟩
    | cons x L i =>
      obtain ⟨P, u, v⟩ := i fun z m => b z (by simp [m])
      exact ⟨P * (ρ x - 1), norm_coeff_matrix_mul_le₂ u (b x (by simp)) (h _ 1), fun y => by rw [mul_sub, mul_one, sub_mul, mul_assoc, ← map_mul]; exact congrArg₂ (· - ·) (v _) (v _)⟩
  exact v y ▸ norm_coeff_matrix_mul_le₂ u (a y) (h _ 0) k l I
theorem norm_sub_one_coeff_le_one_of_isIntegralFamily {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (q k l I) : ‖(ρ q - 1) k l I‖ ≤ 1 := by
  rw [← map_one ρ]
  show ‖ρ q k l I - ρ 1 k l I‖ ≤ 1
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((f k l I).2 q).1 ((norm_neg _).trans_le ((f k l I).2 1).1))
theorem hasAugmentationDecay_coeff_of_isIntegralFamily {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (r : ℝ) (r1 : r < 1) (r0 : 0 < r) : ∃ δ < 1, ∀ k l (I : σ →₀ ℕ), HasAugmentationDecay (r⁻¹ ^ I.degree) δ fun q => ρ q k l I := by
  choose s t u using fun x : n × n => show ∃ s < 1, ∀ q, ‖(ρ q - 1) x.1 x.2 0‖ ≤ s from
    let ⟨q, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (((f x.1 x.2 0).1.sub (continuous_const (y := (1 : Matrix n n (PS p σ)) x.1 x.2 0))).norm.continuousOn)
    ⟨_, ((f x.1 x.2 0).2 q).2, fun y => h (Set.mem_univ y)⟩
  obtain ⟨δ, d1, d2, d3⟩ : ∃ δ < 1, r ≤ δ ∧ ∀ x, s x ≤ δ := by
    obtain ⟨x, h⟩ := Finite.exists_max fun x : Option (n × n) => x.elim r s
    exact ⟨_, by cases x; exacts [r1, t _], h none, fun y => h (some y)⟩
  have i1 : 1 ≤ r⁻¹ := (one_le_inv₀ r0).2 r1.le
  refine ⟨δ, d1, fun k l I => ⟨(f k l I).1, fun L y => norm_iteratedDifference_rep_coeff_le ρ (fun i I => r⁻¹ ^ I.degree * δ ^ i) (fun i j I J => by rw [map_add]; ring_nf; rfl)
    (fun y k l I => ((f k l I).2 y).1.trans (by simpa only [pow_zero, mul_one] using one_le_pow₀ i1)) L (fun x _ k l I => ?_) k l I y⟩⟩
  obtain rfl | h := eq_or_ne I 0
  · simpa using (u (k, l) x).trans (d3 _)
  refine (norm_sub_one_coeff_le_one_of_isIntegralFamily f x k l I).trans ?_
  rw [← inv_mul_cancel₀ r0.ne', pow_one]
  exact mul_le_mul (le_self_pow₀ i1 (mt (Finsupp.degree_eq_zero_iff _).1 h)) d2 r0.le (by positivity)
theorem degreeBelow_coeff_of_hasFiniteImageAtOrigin₂ {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (g : HasFiniteImageAtOrigin₂ ρ) :
    ∃ O : OpenNormalSubgroup X.Q, ∀ k l (I : σ →₀ ℕ), IsKilledByIteratedDifferences O.toSubgroup (I.degree + 1) fun q => ρ q k l I := by
  obtain ⟨O, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_iInter_of_finite fun x : n × n => (g x.1 x.2).isOpen_fiber (ρ 1 x.1 x.2 0))
    (Set.mem_iInter.2 fun _ => rfl)
  refine ⟨O, fun k l I => ⟨(f k l I).1, fun L a b => funext fun y => norm_le_zero_iff.1 ?_⟩⟩
  refine (norm_iteratedDifference_rep_coeff_le ρ (fun i I => if I.degree < i then 0 else 1) (fun i j I J => ?_) (fun y k l I => by simpa using ((f k l I).2 y).1) L (fun x m k l I => ?_) k l I y).trans (by simp [a])
  · rw [map_add]; split_ifs <;> first | omega | simp
  split_ifs with e
  · obtain rfl : I = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [← map_one ρ]
    exact norm_le_zero_iff.2 (sub_eq_zero.2 (Set.mem_iInter.1 (h (b x m)) (k, l)))
  exact norm_sub_one_coeff_le_one_of_isIntegralFamily f x k l I
theorem isFamilyDerivation_word_eval (an : LogarithmConvergenceBounds₂) {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (w : WordCombination X) : IsFamilyDerivation ρ (cw (ev w) ρ) := by
  classical
  obtain ⟨δ, a, b⟩ := hasAugmentationDecay_coeff_of_isIntegralFamily f 2⁻¹ (by norm_num) (by norm_num)
  have m : ∀ k l I, (fun q => ρ q k l I) ∈ evS X := fun k l I => ⟨_, δ, a, b k l I⟩
  refine ⟨fun k l I => let ⟨_, _, _, h⟩ := (ev_ev an w).mem (m k l I); h.1, fun x y => Matrix.ext fun k l => funext fun I => ?_⟩
  refine ((ev_ev an w).co (κ := n × Finset.HasAntidiagonal.antidiagonal I) (u := fun j q => ρ q k j.1 j.2.1.1) (v := fun j q => ρ q j.1 l j.2.1.2)
    (fun _ => ⟨m _ _ _, m _ _ _⟩) (m k l I) (fun x y => ?_) x y).trans (.trans ?_ (congrArg₂ (· + ·) (coeff_matrix_mul_eq_sum_antidiagonal _ _ k l I) (coeff_matrix_mul_eq_sum_antidiagonal _ _ k l I)).symm)
  · rw [map_mul, coeff_matrix_mul_eq_sum_antidiagonal, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_coe_sort _ _).symm
  · simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_coe_sort _ fun z : (σ →₀ ℕ) × (σ →₀ ℕ) => cw (ev w) ρ x k j z.1 * ρ y j l z.2 + ρ x k j z.1 * cw (ev w) ρ y j l z.2
def rpH {ρ : X.Q →* Matrix n n (PS p σ)} {D} (d : IsFamilyDerivation ρ D) : X.Q →* Matrix n n (DualNumber (PS p σ)) where
  toFun q := rpU (ρ q) (D q)
  map_one' := by rw [map_one, show D 1 = 0 by simpa using d.2 1 1, rpU_one_zero]
  map_mul' x y := by rw [rpU_mul_rpU, map_mul, d.2]
theorem hasAugmentationDecay_of_isFamilyDerivation {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (D) (d : IsFamilyDerivation ρ D) (k l I) : ∃ M, ∃ δ < 1, HasAugmentationDecay M δ fun q => D q k l I := by
  obtain ⟨m, _, _, Θ, a, b, c⟩ := exists_block_representation_of_dualNumber ρ D (fun y k l I => ⟨norm_sub_one_coeff_le_one_of_isIntegralFamily f y k l I, ((f k l I).2 y).2⟩)
    (fun k l I => by simpa using isCompact_univ.exists_bound_of_continuousOn (d.1 k l I).continuousOn) I
  obtain ⟨δ, u, v⟩ := hasAugmentationDecay_coeff_of_isIntegralFamily (ρ := Θ.toMonoidHom.comp (rpH d)) (fun i j J => ⟨let ⟨k, l, K, c, e, h⟩ := b i j J
    (((f k l K).1.const_mul c).add ((d.1 k l K).const_mul e)).congr fun q => (h (rpH d q)).symm, fun q => a q i j J⟩) 2⁻¹ (by norm_num) (by norm_num)
  obtain ⟨i, j, e, h⟩ := c k l
  exact ⟨_, δ, u, (funext fun q => (h (rpH d q)).symm : e • (fun q => Θ (rpH d q) i j 0) = fun q => D q k l I) ▸ hasAugmentationDecay_smul e (v i j 0)⟩
theorem unipotentFunctions_RP_of_AN (an : LogarithmConvergenceBounds₂) : FamiliesFromGenerators₂ :=
  ⟨fun _ _ X _ _ _ _ _ => r1_main X.pro X.fr, fun p _ X σ n _ _ _ _ ρ f => ⟨hasAugmentationDecay_coeff_of_isIntegralFamily f, isFamilyDerivation_word_eval an f, hasAugmentationDecay_of_isFamilyDerivation f, degreeBelow_coeff_of_hasFiniteImageAtOrigin₂ f, derivation_with_given_values p X σ n ρ f, fun _ => exists_integral_specialisation f⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K

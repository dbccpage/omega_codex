import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.TestFunctions.MetabelianJet
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.Commutation

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem polynomial_degree_additive_mul {m : X.F} (h : IsZeroExtendedHom O m) (n : ℕ) : ∀ g : X.F, SurfaceGroupOuterActions.IsKilledByAugmentationPower O n g → (∀ x ∉ O, g x = 0) → SurfaceGroupOuterActions.IsKilledByAugmentationPower O (n + 1) (m * g) := by
  induction n with
  | zero => intro g a _; rw [show g = 0 from a.2 [] rfl (by simp), mul_zero]; exact (evP O 1).zero_mem
  | succ n i =>
    intro g a z
    refine polynomial_succ_of_differences (h.1.mul a.1) fun x o => ?_
    have z' : ∀ y ∉ O, g (x * y) = 0 := fun y k => z _ (mt (O.mul_mem_cancel_left o).1 k)
    have b : SurfaceGroupOuterActions.IsKilledByAugmentationPower O n ((fun y => g (x * y)) - g) := ⟨(a.1.comp (continuous_const_mul x)).sub a.1, fun l u v => (iteratedDifference_concat_eq_sub l x g).symm.trans
      (a.2 _ (by simp [u]) (by simpa [or_imp, forall_and, o] using v))⟩
    convert (evP O (n + 1)).add_mem ((evP O _).smul_mem (m x) ((evP O _).add_mem (polynomialOnSubgroup_mono b le_rfl n.le_succ) a)) (i _ b fun y k => by simp [z y k, z' y k]) using 1
    refine iff_of_eq (congrArg (SurfaceGroupOuterActions.IsKilledByAugmentationPower O _) (funext fun y => ?_))
    by_cases k : y ∈ O
    · simp [h.2.2 x o y k]; ring
    · simp [z y k, z' y k]
theorem polynomial_degree_indicator_mul_prod (o : IsOpen (O : Set X.Q)) (k : ℕ) (m : Fin k → X.F) (h : ∀ i, IsZeroExtendedHom O (m i)) : SurfaceGroupOuterActions.IsKilledByAugmentationPower O (k + 1) (subgroupIndicator O * ∏ i, m i) := by
  induction k with
  | zero => simpa using (subgroupIndicator_locallyConstant o).2
  | succ k i =>
    rw [Fin.prod_univ_succ, mul_left_comm]
    exact polynomial_degree_additive_mul (h 0) _ _ (i _ fun j => h _) fun x n => by simp [subgroupIndicator_of_notMem n]
theorem exists_test_function_extended_by_zero (o : IsOpen (O : Set X.Q)) {k : ℕ} {m : Fin k → X.F} (h : ∀ i, IsZeroExtendedHom O (m i)) : ∃ (f : X.F) (v : X.Q), v ∈ O ∧ (∀ a : X.F, (∀ x ∈ O, ∀ y ∈ O, a (x * y) = a x + a y) → a v = 0) ∧
    SurfaceGroupOuterActions.IsKilledByAugmentationPower O (k + 3) f ∧ (∀ x ∉ O, f x = 0) ∧ (∀ y ∈ O, IsPolynomialInHomsOn O fun v => f (v * y) - f v) ∧ (∀ w ∈ O, f (w * v) - f w = ∏ i, m i w ∧ f (v * w) - f w = ∏ i, m i 1) ∧
      ((∀ i y, ‖m i y‖ ≤ 1) → ∀ w, ‖f w‖ ≤ 1) := by
  classical
  obtain ⟨hP, g, a, b, sf⟩ := M.isProPSurfaceGroup_of_isOpen_subgroup X O o
  have := OpenImageReduction.compactSpace_open_subgroup o
  have t := polynomial_degree_indicator_mul_prod o k m h
  obtain ⟨f, x, y, f1, f2, f3, f4⟩ := exists_metabelian_jet_on_commutator p O g a b hP sf k (fun v => ∏ i, m i v) (by
    rw [show (fun v : O => ∏ i, m i v) = fun v : O => (subgroupIndicator O * ∏ i, m i) v from funext fun v => by simp [subgroupIndicator_of_mem v.2]]
    exact ⟨t.1.comp continuous_subtype_val, fun l e => funext fun y => ((M.dl_map_coe_subgroup O _ l).1 y).symm.trans (congrFun (t.2 _ (by simpa using e) (by simp +contextual)) _)⟩) (by
    rw [← Finset.prod_fn]
    exact Subalgebra.prod_mem _ fun i _ => isPolynomialInHomsOn_of_isZeroExtendedHom (h i))
  obtain ⟨E, hE⟩ : ∃ E : X.F, ∀ q, E q = if h : q ∈ O then f ⟨q, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have e1 : ∀ v : O, E v = f v := fun v => by simp [hE]
  have e0 : ∀ x ∉ O, E x = 0 := fun x n => (hE x).trans (dif_neg n)
  refine ⟨E, (x * y * x⁻¹ * y⁻¹ :), Subtype.prop _, fun a e => ?_, ⟨continuousOn_univ.1 (Set.union_compl_self (O : Set X.Q) ▸ ContinuousOn.union_of_isOpen
    (continuousOn_iff_continuous_domRestrict.2 (f1.1.congr fun v => (e1 v).symm)) (continuousOn_const.congr e0) o (O.isClosed_of_isOpen o).isOpen_compl), fun l e u => funext fun y => ?_⟩, e0,
    fun y n => ?_, fun w n => ?_, fun n w => ?_⟩
  · have := e _ (x * y * x⁻¹ * y⁻¹).2 _ (y * x).2
    rw [← Subgroup.coe_mul, show _ * _ = x * y by group, O.coe_mul x y, O.coe_mul y x, e _ x.2 _ y.2, e _ y.2 _ x.2] at this
    linear_combination -this
  · lift l to List O using u
    by_cases n : y ∈ O
    · exact ((M.dl_map_coe_subgroup O _ l).1 ⟨y, n⟩).trans (by simp only [e1]; exact congrFun (f1.2 l (by simpa using e)) _)
    · exact (M.dl_map_coe_subgroup O _ l).2 e0 y n
  · lift y to O using n
    simp only [IsPolynomialInHomsOn, ← Subgroup.coe_mul, e1]
    exact f2 y
  · lift w to O using n
    simp only [← Subgroup.coe_mul, e1]
    exact f3 w
  · rw [hE]
    split_ifs
    · exact f4 (fun w => (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => n i w)) _
    · simp
theorem leibniz_and_locallyConstant_eq_zero_of_Pl {w : ℂ_[p]} {ν : Fam p X.E} {T : X.F → X.F} (h : IsNaturalTensorDerivation X.χ w ν) (hT : IsInducedOperator ν T) (o : IsOpen (O : Set X.Q)) {c} {f g : X.F} (hf : SurfaceGroupOuterActions.IsKilledByAugmentationPower O c f) (hg : SurfaceGroupOuterActions.IsKilledByAugmentationPower O c g) :
    T (f * g) = T f * g + f * T g ∧ (IsLocallyConstant f → T f = 0) := by
  obtain ⟨d, ρ, φ, a, -, b, -⟩ := ((openImage_an_holds p X).2 O c o).2.2
  obtain ⟨x, rfl⟩ := b f hf
  obtain ⟨y, rfl⟩ := b g hg
  rw [hT _ _ _ a, hT _ _ _ a]
  refine ⟨?_, op_lc h a x⟩
  rw [show cb φ x * cb φ y = cb (fun t q => φ t.1 q * φ t.2 q) fun t : _ × _ => x t.1 * y t.2 from funext fun q => (sum_mul_smul_mul_eq_combination_mul x y q q).symm, hT _ _ _ (transformsBy_matrixRepTensor a a)]
  ext q
  simp only [kronecker_tensorDerivation_matrixRepTensor h a.1 a.1, Pi.add_apply, Pi.mul_apply, ← sum_mul_smul_mul_eq_combination_mul, ← Finset.sum_add_distrib, ← smul_add, ← kroneckerSum_mulVec_mul]
  rfl
theorem Pa_comp_continuous_hom (c : O →* O) (k : Continuous c) {f : O → ℂ_[p]} (h : M.IsPolynomialInHoms f) : M.IsPolynomialInHoms (f ∘ c) := by
  induction h using Algebra.adjoin_induction with
  | mem φ m => exact Algebra.subset_adjoin ⟨m.1.comp k, fun u v => by simp [m.2]⟩
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v
theorem auxiliaryStatement_holds₂ : ProPGrothendieck.IR.MomentMassSizeInvariance := by
  intro p _ X w ν T nt op O k l m k1 ⟨o, st⟩ sk h
  have N : O.Normal := ⟨fun x a q => by simpa [(X.inn 1 q).2.1] using st (X.j q) x a⟩
  have cm := fun c f => cm_of openImage_an_holds layerCohomology_holds p X w ν T O c f nt op o
  obtain ⟨f, v, v1, v2, f1, f2, f3, f4, f5⟩ := exists_test_function_extended_by_zero o h
  have e : mo l m = T f v := (Finsupp.sum_congr fun y a => by rw [(f4 y (sk.1 a)).1]).trans (sk.2 f f1 f2 f3 v v1 fun a b => v2 a b.2.2).symm
  refine ⟨?_, fun k2 q => ?_, fun B b n => e ▸ b f f1 (f5 n) v⟩
  · rintro rfl
    have t : ∀ g : X.F, Continuous g → (∀ x ∉ O, g x = 0) → (∀ x ∈ O, ∀ y ∈ O, g (x * y) - f (x * y) + (g 1 - f 1) = g x - f x + (g y - f y)) → T g = T f := fun g c z a => by
      have := k1 O (g - f - (g 1 - f 1) • subgroupIndicator O) o ⟨(c.sub f1.1).sub ((subgroupIndicator_locallyConstant o).2.1.const_smul _), fun x n => by simp [z x n, f2 x n, subgroupIndicator_of_notMem n], fun x s y t => by
        simp only [Pi.sub_apply, Pi.smul_apply, subgroupIndicator_of_mem s, subgroupIndicator_of_mem t, subgroupIndicator_of_mem (mul_mem s t), smul_eq_mul]
        linear_combination a x s y t⟩
      rwa [map_sub, map_smul, (leibniz_and_locallyConstant_eq_zero_of_Pl nt op o (subgroupIndicator_locallyConstant o).2 (subgroupIndicator_locallyConstant o).2).2 (subgroupIndicator_locallyConstant o).1, smul_zero, sub_zero, map_sub, sub_eq_zero] at this
    have d := fun a (_ : a ∈ O) b (_ : b ∈ O) c (_ : c ∈ O) => congrFun (f1.2 [c, b, a] rfl (by simp [*])) 1
    simp only [IteratedDifference₂, mul_one, Pi.zero_apply] at d
    rw [e]
    refine v2 _ fun x s y u => ?_
    rw [(cm _ f f1).2, t (fun v => f (v * y)) (f1.1.comp (continuous_mul_const y)) (fun x n => f2 _ (mt (O.mul_mem_cancel_right u).1 n)) fun a r b r' => ?_,
      t (fun v => f (x * v)) (f1.1.comp (continuous_const_mul x)) (fun x n => f2 _ (mt (O.mul_mem_cancel_left s).1 n)) fun a r b r' => ?_]
    · simp only [mul_one]
      linear_combination d x s a r b r'
    · simp only [one_mul, mul_assoc]
      linear_combination d a r b r' y u
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have m1 : ∀ i, m i 1 = 0 := fun i => by simpa using (h i).2.2 1 O.one_mem 1 O.one_mem
  have cj : ∀ x, q * x * q⁻¹ ∈ O ↔ x ∈ O := fun x => ⟨fun a => by simpa [mul_assoc] using N.conj_mem' _ a q, (N.conj_mem _ · q)⟩
  have g1 : SurfaceGroupOuterActions.IsKilledByAugmentationPower O (k + 2 + 3) fun y => f (q * y * q⁻¹) := ⟨f1.1.comp (by fun_prop), fun L a b => funext fun y =>
    (iteratedDifference_map_comp_mulEquiv (MulAut.conj q) (.id _) f L y).trans (congrFun (f1.2 _ (by simpa using a) (by simpa [cj] using b)) _)⟩
  have g2 : SurfaceGroupOuterActions.IsKilledByAugmentationPower O (k + 2 + 3) fun y => f (q * y) := by simpa [mul_assoc] using polynomial_mul_right_translate g1 q
  have e' : mo l (fun i y => m i (q * y * q⁻¹)) = T (fun y => f (q * y * q⁻¹)) (q⁻¹ * v * q) := (Finsupp.sum_congr fun y a => by
      rw [← (f4 _ ((cj y).2 (sk.1 a))).1]
      simp [mul_assoc]).trans (sk.2 _ g1 (fun x n => f2 _ (mt (cj x).1 n)) (fun y n => by
      convert Pa_comp_continuous_hom (MulAut.conjNormal q).toMonoidHom (continuous_induced_rng.2 (show Continuous fun x : O => q * x * q⁻¹ by fun_prop)) (f3 _ ((cj y).2 n)) using 1
      refine iff_of_eq (congrArg M.IsPolynomialInHoms (funext fun x => ?_))
      simp [mul_assoc]) _ (N.conj_mem' _ v1 q) fun a b => v2 (fun y => a (q⁻¹ * y * q)) fun x s y t => by
        rw [← b.2.2 _ (N.conj_mem' _ s q) _ (N.conj_mem' _ t q)]
        simp [mul_assoc]).symm
  have c : ∀ u, T f u = T (fun y => f (y * q⁻¹ * u)) q + (T (fun y => f (q * y * q⁻¹)) (q⁻¹ * u * q) + T (fun y => f (u * (q * y))) q⁻¹) := fun u => by
    simpa [mul_assoc] using ((cm _ f f1).2 q (q⁻¹ * u * q * q⁻¹)).trans (congrArg _ ((cm _ _ g2).2 _ _))
  have a1 : (fun y => f (v * (q * y))) = fun y => f (1 * (q * y)) := funext fun y => by
    by_cases n : q * y ∈ O
    · simpa [m1, sub_eq_zero] using (f4 _ n).2
    · rw [one_mul, f2 _ n, f2 _ (mt (O.mul_mem_cancel_left v1).1 n)]
  have a2 : (fun y => f (y * q⁻¹ * v)) = (fun y => f (y * q⁻¹ * 1)) + (fun y => m 0 (y * q⁻¹)) * fun y => (subgroupIndicator O * ∏ i : Fin (k + 1), m i.succ) (y * q⁻¹) := funext fun y => by
    by_cases n : y * q⁻¹ ∈ O
    · have := (f4 _ n).1
      rw [Fin.prod_univ_succ] at this
      simp [subgroupIndicator_of_mem n, ← this]
    · simp [f2 _ n, f2 _ (mt (O.mul_mem_cancel_right v1).1 n), subgroupIndicator_of_notMem n]
  have c1 := c 1
  rw [(cm _ f f1).1, mul_one q⁻¹, inv_mul_cancel, (cm _ _ g1).1] at c1
  rw [e, e', c v, a1, a2, map_add, (leibniz_and_locallyConstant_eq_zero_of_Pl nt op o (polynomial_mul_right_translate (polynomialOnSubgroup_mono (polynomial_two_of_isOpen_of_isZeroExtendedHom o (h 0)) le_rfl (by omega)) _) (polynomial_mul_right_translate (polynomial_degree_indicator_mul_prod o _ _ fun i => h _) _)).1]
  simp only [Pi.add_apply, Pi.mul_apply, mul_inv_cancel, m1, Finset.prod_apply, Fin.prod_univ_succ, zero_mul, mul_zero]
  linear_combination c1
end ProPGrothendieck.IR

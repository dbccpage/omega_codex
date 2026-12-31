import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.UnipotentMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace MvPowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem coeff_mul_single_one_and_two {σ : Type} (i : σ) (a b : PS p σ) : (a * b) (.single i 1) = a 0 * b (.single i 1) + a (.single i 1) * b 0 ∧
    (a * b) (.single i 2) = a 0 * b (.single i 2) + a (.single i 1) * b (.single i 1) + a (.single i 2) * b 0 := by
  classical
  constructor
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply]
  · show coeff _ (a * b) = _
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_apply, add_assoc]
theorem hom_mem_span_heisenberg_factors : M.ForAllGroupsWithGenerators fun p _ V _ _ _ _ => ∀ φ : V → ℂ_[p], Continuous φ → (∀ x y, φ (x * y) = φ x + φ y) → φ ∈ Submodule.span ℂ_[p]
    {a : V → ℂ_[p] | Continuous a ∧ (∀ x y, a (x * y) = a x + a y) ∧ ∃ (b f : V → ℂ_[p]) (v : V), Continuous b ∧ (∀ x y, b (x * y) = b x + b y) ∧ Continuous f ∧
      (∀ x y, f (x * y) = f x + f y + a x * b y) ∧ a v = 0 ∧ b v ≠ 0} := by
  classical
  intro p _ V _ _ _ _ _ _ g a b hP sf φ c h
  obtain ⟨ch, d, u1, u2, u3⟩ := M.unipotent_matrix_property_of_filtration A.ring_filtration_property p V g a b hP sf
  have e0 : ∀ v, ch v 0 = 1 := fun v => ((u2 0).2 v).2
  have e1 : ∀ i x y, ch (x * y) (.single i 1) = ch x (.single i 1) + ch y (.single i 1) := fun i x y => by
    rw [map_mul, (coeff_mul_single_one_and_two i _ _).1, e0, e0]; ring
  have e2 : ∀ i j, ch (Sum.elim a b j) (.single i 1) = if i = j then 1 else 0 := fun i j => by
    rw [u1]
    show coeff (.single i 1) (1 + X j : PS p _) = _
    simp [coeff_one, coeff_X, Finsupp.single_left_inj]
  have : φ = ∑ i, φ (Sum.elim a b i) • fun v => ch v (.single i 1) := by
    obtain ⟨D, hD⟩ : ∃ D : V →* Multiplicative ℂ_[p], ∀ v, (D v).toAdd = φ v - ∑ i, φ (Sum.elim a b i) * ch v (.single i 1) :=
      ⟨.mk' (fun v => .ofAdd (φ v - ∑ i, φ (Sum.elim a b i) * ch v (.single i 1))) fun x y => by
        rw [← ofAdd_add]; simp only [h, e1, mul_add, Finset.sum_add_distrib]; congr 1; ring, fun _ => rfl⟩
    have k : ∀ v, v ∈ D.ker ↔ φ v = ∑ i, φ (Sum.elim a b i) * ch v (.single i 1) := fun v => by
      rw [← sub_eq_zero, ← hD]; rfl
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (k v).1 (M.mk_dense hP sf D.ker ?_ (fun j => (k _).2 (by simp only [e2]; simp [-Fintype.sum_sum_type])) v)
    convert isClosed_eq c (continuous_finsetSum Finset.univ fun i _ => (continuous_const (y := φ (Sum.elim a b i))).mul (u2 (.single i 1)).1)
    exact Set.ext k
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u2 _).1, e1 i, ?_⟩)
  obtain ⟨j, j1, j2, -⟩ := M.mk_four sf.1 i i.swap i
  obtain ⟨w1, w2, w3⟩ := u3 j i.swap
  have d0 : ∀ v, d j i.swap v 0 = 0 := fun v => ((w2 0).2 v).2
  refine ⟨fun v => d j i.swap v (.single i 1), fun v => d j i.swap v (.single i 2), Sum.elim a b j, (w2 _).1, fun x y => ?_, (w2 _).1, fun x y => ?_, ?_, ?_⟩
  · beta_reduce
    rw [w1]
    show _ + (ch x * _) _ = _
    rw [(coeff_mul_single_one_and_two i _ _).1, e0, d0]; ring
  · beta_reduce
    rw [w1]
    show _ + (ch x * _) _ = _
    rw [(coeff_mul_single_one_and_two i _ _).2, e0, d0]; ring
  · simp only [e2, if_neg j1.symm]
  · simp only [w3, if_pos, if_neg j2, sub_zero]
    show coeff (.single i 1) (M.fx p i.swap) ≠ _
    rcases i with i | i <;> simp [M.fx, coeff_X]
variable {X : Fr p} {V : Subgroup X.Q}
def isClassTwoFunction (V : Subgroup X.Q) (f a b a' b' : X.F) : Prop := IsZeroExtendedHom V a ∧ IsZeroExtendedHom V b ∧ IsZeroExtendedHom V a' ∧ IsZeroExtendedHom V b' ∧ Continuous f ∧ (∀ x ∉ V, f x = 0) ∧
  ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y + a x * b y + a' x * b' y
theorem zeroExtendedHom_mem_span_classTwo_factors (o : IsOpen (V : Set X.Q)) {φ : X.F} (h : IsZeroExtendedHom V φ) : φ ∈ Submodule.span ℂ_[p] {a | ∃ b f, ∃ v ∈ V, isClassTwoFunction V f a b 0 0 ∧ a v = 0 ∧ b v ≠ 0} := by
  classical
  obtain ⟨hP, g, a, b, sf⟩ := M.isProPSurfaceGroup_of_isOpen_subgroup X V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨E, hE⟩ : ∃ E : (V → ℂ_[p]) →ₗ[ℂ_[p]] X.F, ∀ f q, E f q = if h : q ∈ V then f ⟨q, h⟩ else 0 :=
    ⟨⟨⟨fun f q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun _ _ => funext fun q => by by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => funext fun q => by
      by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => rfl⟩
  have e1 : ∀ f (v : V), E f v = f v := fun f v => by simp [hE]
  have e0 : ∀ f, ∀ x ∉ V, E f x = 0 := fun f x n => (hE f x).trans (dif_neg n)
  have c : ∀ f, Continuous f → Continuous (E f) := fun f h => continuousOn_univ.1 (Set.union_compl_self (V : Set X.Q) ▸ ContinuousOn.union_of_isOpen
      (continuousOn_iff_continuous_domRestrict.2 (h.congr fun v => (e1 f v).symm)) (continuousOn_const.congr (e0 f)) o
      (V.isClosed_of_isOpen o).isOpen_compl)
  have k : ∀ f, Continuous f → (∀ x y, f (x * y) = f x + f y) → IsZeroExtendedHom V (E f) := fun f u w => ⟨c f u, e0 f, fun x s y t => by
    lift x to V using s; lift y to V using t; rw [← Subgroup.coe_mul, e1, e1, e1, w]⟩
  have z : IsZeroExtendedHom V (0 : X.F) := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  have := Submodule.mem_map_of_mem (f := E) (hom_mem_span_heisenberg_factors p V g a b hP sf (fun v => φ v) (h.1.comp continuous_subtype_val) fun x y => h.2.2 x x.2 y y.2)
  rw [Submodule.map_span, show E (fun v => φ v) = φ from funext fun q => by rw [hE]; split_ifs with y; exacts [rfl, (h.2.1 q y).symm]] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ⟨a1, a2, b, f, v, b1, b2, f1, f2, v1, v2⟩, rfl⟩
  refine ⟨E b, E f, v, v.2, ⟨k _ a1 a2, k _ b1 b2, z, z, c f f1, e0 f, fun x s y t => ?_⟩, by rwa [e1], by rwa [e1]⟩
  lift x to V using s; lift y to V using t
  rw [← Subgroup.coe_mul, e1, e1, e1, e1, e1, f2]; simp
def subgroupIndicator (V : Subgroup X.Q) : X.F := (V : Set X.Q).indicator 1
theorem subgroupIndicator_of_mem {x} (h : x ∈ V) : subgroupIndicator V x = 1 := Set.indicator_of_mem h _
theorem subgroupIndicator_of_notMem {x} (h : x ∉ V) : subgroupIndicator V x = 0 := Set.indicator_of_notMem h _
theorem polynomial_succ_of_differences {c} {f : X.F} (k : Continuous f) (h : ∀ x ∈ V, IsKilledByAugmentationPower V c ((fun y => f (x * y)) - f)) : IsKilledByAugmentationPower V (c + 1) f := ⟨k, fun l u v => by
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · simp at u
  · rw [iteratedDifference_concat_eq_sub]
    exact (h x (v x (by simp))).2 l (by simpa using u) fun z w => v z (by simp [w])⟩
theorem subgroupIndicator_locallyConstant (o : IsOpen (V : Set X.Q)) : IsLocallyConstant (subgroupIndicator V) ∧ IsKilledByAugmentationPower V 1 (subgroupIndicator V) := by
  have : IsLocallyConstant (subgroupIndicator V) := (LocallyConstant.indicator (1 : LocallyConstant X.Q ℂ_[p]) ⟨V.isClosed_of_isOpen o, o⟩).isLocallyConstant
  refine ⟨this, polynomial_succ_of_differences this.continuous fun x m => ?_⟩
  suffices (fun y => subgroupIndicator V (x * y)) = subgroupIndicator V by rw [this, sub_self]; exact (evP V 0).zero_mem
  funext y
  by_cases n : y ∈ V
  · rw [subgroupIndicator_of_mem n, subgroupIndicator_of_mem (V.mul_mem m n)]
  · rw [subgroupIndicator_of_notMem n, subgroupIndicator_of_notMem (mt (V.mul_mem_cancel_left m).1 n)]
variable {f a b a' b' : X.F}
theorem classTwo_left_translate (q : isClassTwoFunction V f a b a' b') {x} (m : x ∈ V) : (fun v => f (x * v)) = f + (f x • subgroupIndicator V + a x • b + a' x • b') := funext fun y => by
  obtain ⟨-, q2, -, q4, -, q6, q7⟩ := q
  by_cases n : y ∈ V
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, subgroupIndicator_of_mem n, q7 x m y n]; ring
  · simp [subgroupIndicator_of_notMem n, q2.2.1 y n, q4.2.1 y n, q6 y n, q6 _ (mt (V.mul_mem_cancel_left m).1 n)]
theorem classTwo_right_translate (q : isClassTwoFunction V f a b a' b') {x} (m : x ∈ V) : (fun v => f (v * x)) = f + (f x • subgroupIndicator V + b x • a + b' x • a') := funext fun y => by
  obtain ⟨q2, -, q4, -, -, q6, q7⟩ := q
  by_cases n : y ∈ V
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, subgroupIndicator_of_mem n, q7 y n x m]; ring
  · simp [subgroupIndicator_of_notMem n, q2.2.1 y n, q4.2.1 y n, q6 y n, q6 _ (mt (V.mul_mem_cancel_right m).1 n)]
theorem classTwo_of_hom (h : IsZeroExtendedHom V f) : isClassTwoFunction V f 0 0 0 0 :=
  have z : IsZeroExtendedHom V (0 : X.F) := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  ⟨z, z, z, z, h.1, h.2.1, by simpa using h.2.2⟩
theorem polynomial_two_of_isOpen_of_isZeroExtendedHom (o : IsOpen (V : Set X.Q)) (h : IsZeroExtendedHom V f) : IsKilledByAugmentationPower V 2 f := polynomial_succ_of_differences h.1 fun x m => by
  rw [classTwo_left_translate (classTwo_of_hom h) m]
  simpa using (show IsKilledByAugmentationPower V 1 _ from (evP V 1).smul_mem (f x) (subgroupIndicator_locallyConstant o).2)
theorem polynomial_three_of_isClassTwoFunction (o : IsOpen (V : Set X.Q)) (q : isClassTwoFunction V f a b a' b') : IsKilledByAugmentationPower V 3 f := polynomial_succ_of_differences q.2.2.2.2.1 fun x m => by
  rw [classTwo_left_translate q m, add_sub_cancel_left]
  exact (evP V 2).add_mem ((evP V 2).add_mem ((evP V 2).smul_mem _ (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl one_le_two)) ((evP V 2).smul_mem _ (polynomial_two_of_isOpen_of_isZeroExtendedHom o q.2.1)))
    ((evP V 2).smul_mem _ (polynomial_two_of_isOpen_of_isZeroExtendedHom o q.2.2.2.1))
theorem isPolynomialInHomsOn_of_isZeroExtendedHom (h : IsZeroExtendedHom V f) : IsPolynomialInHomsOn V f := Algebra.subset_adjoin ⟨h.1.comp continuous_subtype_val, fun u v => h.2.2 u u.2 v v.2⟩
theorem isPolynomialInHomsOn_difference_of_classTwo (q : isClassTwoFunction V f a b a' b') (y) (m : y ∈ V) : IsPolynomialInHomsOn V fun v => f (v * y) - f v := by
  convert add_mem (add_mem (algebraMap_mem _ (f y)) (Subalgebra.smul_mem _ (isPolynomialInHomsOn_of_isZeroExtendedHom q.1) (b y))) (Subalgebra.smul_mem _ (isPolynomialInHomsOn_of_isZeroExtendedHom q.2.2.1) (b' y)) using 1
  unfold IsPolynomialInHomsOn
  congr! 1
  funext v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q.2.2.2.2.2.2 v v.2 y m, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring
def isCompatibleOperator (V : Subgroup X.Q) (T : X.F →ₗ[ℂ_[p]] X.F) : Prop := T (subgroupIndicator V) = 0 ∧ ∀ c f, IsKilledByAugmentationPower V c f → IsKilledByAugmentationPower V c (T f) ∧ ((∀ x ∉ V, f x = 0) → ∀ x ∉ V, T f x = 0) ∧
  ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y
theorem exists_isCompatibleOperator_isInducedOperator (an : LogarithmConvergenceBounds) (op : InducedOperatorExists) (cm : InducedOperatorGroupLaw) (o : IsOpen (V : Set X.Q)) {w ν} (nt : IsNaturalTensorDerivation X.χ w ν) : ∃ T, isCompatibleOperator V T ∧ IsInducedOperator ν T ∧ ∀ T0, IsInducedOperator ν T0 → ∀ c f, IsKilledByAugmentationPower V c f → T0 f = T f := by
  obtain ⟨T, o', pl, -⟩ := op p X w ν nt
  have u := (pl V 1 _ _ o (subgroupIndicator_locallyConstant o).2 (subgroupIndicator_locallyConstant o).2).2.2 (subgroupIndicator_locallyConstant o).1
  refine ⟨T, ⟨u, fun c f h => ⟨(pl V c f f o h h).1, fun s x n => ?_, (cm p X w ν T V c f nt o' o h).2⟩⟩, o', fun T0 o0 c f m => ?_⟩
  · have := (pl V (c + 1) f _ o (polynomialOnSubgroup_mono h le_rfl c.le_succ) (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl (by omega))).2.1
    rw [show f * subgroupIndicator V = f from funext fun y => by by_cases n : y ∈ V <;> simp [subgroupIndicator_of_mem, s, n], u] at this
    rw [this]; simp [subgroupIndicator_of_notMem n]
  · obtain ⟨k, r, φ, c, -, e, -⟩ := ((an p X).2 V c o).2.2
    obtain ⟨x, rfl⟩ := e _ m
    rw [o0 _ r φ c, o' _ r φ c]
variable {T : X.F →ₗ[ℂ_[p]] X.F}
theorem compatibleOperator_classTwo_mul (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (q : isClassTwoFunction V f a b 0 0) : Continuous (T f) ∧ (∀ x ∉ V, T f x = 0) ∧
    ∀ x ∈ V, ∀ y ∈ V, T f (x * y) = T f x + T f y + T a x * b y + a x * T b y := by
  obtain ⟨t1, t2, t3⟩ := t.2 3 f (polynomial_three_of_isClassTwoFunction o q)
  refine ⟨t1.1, t2 q.2.2.2.2.2.1, fun x m y n => ?_⟩
  rw [t3, classTwo_left_translate q m, classTwo_right_translate q n]
  simp [t.1]; ring
theorem isZeroExtendedHom_apply_of_isCompatibleOperator (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (h : IsZeroExtendedHom V f) : IsZeroExtendedHom V (T f) := by simpa [IsZeroExtendedHom] using compatibleOperator_classTwo_mul o t (classTwo_of_hom h)
theorem isClassTwoFunction_apply_of_isCompatibleOperator (o : IsOpen (V : Set X.Q)) (t : isCompatibleOperator V T) (q : isClassTwoFunction V f a b 0 0) : isClassTwoFunction V (T f) (T a) b a (T b) :=
  ⟨isZeroExtendedHom_apply_of_isCompatibleOperator o t q.1, q.2.1, q.1, isZeroExtendedHom_apply_of_isCompatibleOperator o t q.2.1, compatibleOperator_classTwo_mul o t q⟩
def finsuppPointPairing (l : V →₀ ℂ_[p]) : X.F →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := l.sum fun y x => x * f y
  map_add' _ _ := by simp [mul_add, Finsupp.sum_add]
  map_smul' r _ := by simp [mul_left_comm _ r, Finsupp.mul_sum]
theorem finsuppPointPairing_congr (l : V →₀ ℂ_[p]) {f h : X.F} (e : ∀ v : V, f v = h v) : finsuppPointPairing l f = finsuppPointPairing l h := by simp [finsuppPointPairing, e]
theorem finsuppPointPairing_operator_eq_zero (o : IsOpen (V : Set X.Q)) {T' : X.F →ₗ[ℂ_[p]] X.F} (t : isCompatibleOperator V T) (t' : isCompatibleOperator V T') (cm : ∀ f, IsKilledByAugmentationPower V 3 f → T (T' f) = T' (T f)) (l w : V →₀ ℂ_[p])
    (l0 : finsuppPointPairing l (subgroupIndicator V) = 0) (w0 : finsuppPointPairing w (subgroupIndicator V) = 0) (h : ∀ f, IsKilledByAugmentationPower V 3 f → (∀ x ∉ V, f x = 0) → (∀ y ∈ V, IsPolynomialInHomsOn V fun v => f (v * y) - f v) → ∀ v ∈ V,
      T' f v = finsuppPointPairing l ((fun y => f (y * v)) - f) + finsuppPointPairing w ((fun y => f (v * y)) - f)) (s : IsZeroExtendedHom V f) : finsuppPointPairing l (T f) = 0 := by
  have k : ∀ f a b a' b', isClassTwoFunction V f a b a' b' → T' f = finsuppPointPairing l a • b + finsuppPointPairing l a' • b' + finsuppPointPairing w b • a + finsuppPointPairing w b' • a' := fun f a b a' b' q => funext fun v => by
    by_cases n : v ∈ V
    · rw [h f (polynomial_three_of_isClassTwoFunction o q) q.2.2.2.2.2.1 (isPolynomialInHomsOn_difference_of_classTwo q) v n, classTwo_left_translate q n, classTwo_right_translate q n]
      simp [l0, w0]; ring
    · rw [(t'.2 3 f (polynomial_three_of_isClassTwoFunction o q)).2.1 q.2.2.2.2.2.1 v n]
      simp [q.1.2.1 v n, q.2.1.2.1 v n, q.2.2.1.2.1 v n, q.2.2.2.1.2.1 v n]
  refine (Submodule.span_le (p := LinearMap.ker (finsuppPointPairing l ∘ₗ T))).2 ?_ (zeroExtendedHom_mem_span_classTwo_factors o s)
  rintro a ⟨b, f, v, m, q, v1, v2⟩
  have := congrFun (cm f (polynomial_three_of_isClassTwoFunction o q)) v
  rw [k _ _ _ _ _ q, k _ _ _ _ _ (isClassTwoFunction_apply_of_isCompatibleOperator o t q)] at this
  simp only [map_add, map_smul, map_zero, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, mul_zero] at this
  exact (mul_eq_zero.1 (show finsuppPointPairing l (T a) * b v = 0 by linear_combination -this)).resolve_right v2
theorem polynomial_mul_right_translate {c} (h : IsKilledByAugmentationPower V c f) (y) : IsKilledByAugmentationPower V c fun v => f (v * y) := ⟨h.1.comp (continuous_mul_const y), fun l u v => by
  have : ∀ (l : List X.Q) x, IteratedDifference₂ l (fun v => f (v * y)) x = IteratedDifference₂ l f (x * y) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons z l i => exact fun x => by simp only [IteratedDifference₂, i, mul_assoc]
  exact funext fun x => (this l x).trans (congrFun (h.2 l u v) _)⟩
theorem leftMulVanishesOnNonzeroWeights_of_layerCohomology : LogarithmConvergenceBounds → InducedOperatorExists → LayerCohomology → InducedOperatorGroupLaw → LeftMulVanishesOnNonzeroWeights := by
  classical
  intro an op _ cm p _ X Θ ν T0 T1 V m φ c f n0 n1 np o0 o1 mb o hφ pl su ad
  obtain ⟨T, t, s0, e0⟩ := exists_isCompatibleOperator_isInducedOperator an op cm o n0
  obtain ⟨T', t', s1, e1⟩ := exists_isCompatibleOperator_isInducedOperator an op cm o n1
  choose l w w0 dl hT using fun c => mb V c o
  replace dl : ∀ c f h, IsPolynomialInHomsOn V f → IsPolynomialInHomsOn V h → IsKilledByAugmentationPower V c f → IsKilledByAugmentationPower V c h → finsuppPointPairing (l c) (f * h) = finsuppPointPairing (l c) f * h 1 + f 1 * finsuppPointPairing (l c) h := dl
  have u : ∀ v : V, subgroupIndicator V v = 1 := fun v => subgroupIndicator_of_mem v.2
  have pu : IsPolynomialInHomsOn V (subgroupIndicator V) := by unfold IsPolynomialInHomsOn; rw [funext u]; exact one_mem _
  have l0 : ∀ c ≥ 1, finsuppPointPairing (l c) (subgroupIndicator V) = 0 := fun c k => by
    have := dl c _ _ pu pu (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl k) (polynomialOnSubgroup_mono (subgroupIndicator_locallyConstant o).2 le_rfl k)
    rw [finsuppPointPairing_congr _ (h := subgroupIndicator V) fun v => by simp [u], subgroupIndicator_of_mem V.one_mem] at this
    linear_combination -this
  have l1 : ∀ c ≥ 3, ∀ i, finsuppPointPairing (l c) (φ i) = 0 := fun c k i => by
    obtain ⟨h, z, z0, e⟩ := hφ i
    have := finsuppPointPairing_operator_eq_zero o t t' (fun f m => by
      obtain ⟨k, r, φ, c, -, e, -⟩ := ((an p X).2 V 3 o).2.2
      obtain ⟨x, rfl⟩ := e _ m
      simp only [s0 _ r φ c, s1 _ r φ c, mulVec_mulVec, (np _ r).2.1.eq]) (l c) (w c) (l0 c (by omega)) (by simpa [finsuppPointPairing, u] using w0 c)
      (fun f a b d v n => (congrFun (e1 _ o1 _ _ a) v).symm.trans ((hT c f (polynomialOnSubgroup_mono a le_rfl k) b).2 d v n)) h
    rw [← e0 _ o0 _ _ (polynomial_two_of_isOpen_of_isZeroExtendedHom o h), e, map_smul] at this
    exact (mul_eq_zero.1 this).resolve_left z0
  have sub : UniformWeights.PolynomialFunctionAlgebra p (fun i (v : V) => φ i v) ≤ Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p V φ} :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact isPolynomialInHomsOn_of_isZeroExtendedHom (hφ i).1)
  have l2 : ∀ g ∈ UniformWeights.PolynomialFunctionAlgebra p (fun i (v : V) => φ i v), ∃ (n : ℕ) (h : X.F), (fun v : V => h v) = g ∧ IsKilledByAugmentationPower V n h ∧ ∀ c ≥ n, finsuppPointPairing (l c) h = 0 := fun g s => by
    induction s using Algebra.adjoin_induction with
    | mem _ s => obtain ⟨i, rfl⟩ := s
                 exact ⟨3, φ i, rfl, polynomialOnSubgroup_mono (polynomial_two_of_isOpen_of_isZeroExtendedHom o (hφ i).1) le_rfl (by omega), fun c k => l1 c k i⟩
    | algebraMap r => exact ⟨1, r • subgroupIndicator V, funext fun v => by simp [u], (evP V 1).smul_mem r (subgroupIndicator_locallyConstant o).2, fun c k => by rw [map_smul, l0 c k, smul_zero]⟩
    | add _ _ _ _ i j =>
      obtain ⟨n, h, rfl, a, b⟩ := i
      obtain ⟨n', h', rfl, a', b'⟩ := j
      exact ⟨n + n', h + h', rfl, (evP V _).add_mem (polynomialOnSubgroup_mono a le_rfl (by omega)) (polynomialOnSubgroup_mono a' le_rfl (by omega)), fun c k => by
        rw [map_add, b c (by omega), b' c (by omega), add_zero]⟩
    | mul _ _ r s i j =>
      obtain ⟨n, h, rfl, a, b⟩ := i
      obtain ⟨n', h', rfl, a', b'⟩ := j
      exact ⟨n + n', h * h', rfl, polynomial_mul_of_add_eq _ _ _ _ _ rfl a a', fun c k => by
        rw [dl c h h' (sub r) (sub s) (polynomialOnSubgroup_mono a le_rfl (by omega)) (polynomialOnSubgroup_mono a' le_rfl (by omega)), b c (by omega), b' c (by omega)]; simp⟩
  obtain ⟨d, r, ψ, -, -, e, -⟩ := ((an p X).2 V c o).2.2
  obtain ⟨C, hC⟩ : ∃ C : (Fin d → ℂ_[p]) →ₗ[ℂ_[p]] X.F, ∀ x, C x = cb ψ x := ⟨⟨⟨cb ψ, fun _ _ => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩,
    fun _ _ => funext fun q => by simp [cb, Finset.mul_sum]⟩, fun _ => rfl⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian ℂ_[p] (Fin d → ℂ_[p]))
    ⟨fun n => ⨅ c ≥ n, LinearMap.ker (finsuppPointPairing (l c) ∘ₗ C), fun _ _ k => biInf_mono fun _ s => k.trans s⟩
  have l3 : ∀ v ∈ V, finsuppPointPairing (l (N + c)) (fun y => f (y * v) - f y) = 0 := fun v s => by
    obtain ⟨n, h, h1, -, h2⟩ := l2 _ (ad v s)
    obtain ⟨x, hx⟩ := e (fun y => f (y * v) - f y) ((evP V c).sub_mem (polynomial_mul_right_translate pl v) pl)
    have : x ∈ ⨅ c ≥ N, LinearMap.ker (finsuppPointPairing (l c) ∘ₗ C) ↔ x ∈ ⨅ c ≥ N + n, LinearMap.ker (finsuppPointPairing (l c) ∘ₗ C) := SetLike.ext_iff.1 (hN (N + n) (by omega)) x
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, hC, ← hx] at this
    exact this.2 (fun c k => (finsuppPointPairing_congr _ (congrFun h1)).symm.trans (h2 c (by omega))) _ (by omega)
  have := (hT (N + c) f (polynomialOnSubgroup_mono pl le_rfl (by omega)) su).2 fun y s => sub (ad y s)
  convert sub_mem (Subalgebra.sum_mem _ fun y (_ : y ∈ (w (N + c)).support) => Subalgebra.smul_mem _ (ad y y.2) (w (N + c) y)) (algebraMap_mem _ (finsuppPointPairing (w (N + c)) f)) using 1
  unfold IsPolynomialInFunctions₂
  congr! 1
  funext v
  have k := w0 (N + c)
  rw [this v v.2, show ((l (N + c)).sum fun y x => x * (f (y * v) - f y)) = 0 from l3 v v.2]
  simp only [Finsupp.sum, finsuppPointPairing, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul] at k ⊢
  rw [k]; simp
end ProPGrothendieck.SurfaceGroupOuterActions.C

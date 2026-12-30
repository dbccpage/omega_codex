import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImagePart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.Commutation
import Mathlib.RingTheory.MvPowerSeries.Derivative

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.M
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V : Type} [Group V] [TopologicalSpace V]
def isContinuousAdditiveFun (f : V → ℂ_[p]) : Prop := Continuous f ∧ ∀ u v, f (u * v) = f u + f v
def additiveProductsUpTo (n : ℕ) : Set (V → ℂ_[p]) := {f | ∃ L : List (V → ℂ_[p]), L.length ≤ n ∧ (∀ m ∈ L, isContinuousAdditiveFun m) ∧ f = L.prod}
theorem finsupp_nat_induction_single_one {σ : Type} {P : (σ →₀ ℕ) → Prop} (a : P 0) (b : ∀ I i, P I → P (I + .single i 1)) (I) : P I := by
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective I
  induction s using Multiset.induction with
  | empty => simpa using a
  | cons i s h => rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton]; exact b _ _ h
theorem coeff_X_mul_pderiv₅ {σ : Type} (i : σ) (f : SurfaceGroupOuterActions.PS p σ) (I : σ →₀ ℕ) : coeff I (X i * pderiv (R := ℂ_[p]) i f) = I i * coeff I f := by
  classical
  rw [X_def, coeff_monomial_mul]
  split_ifs with e
  · have := Finsupp.single_le_iff.1 e
    rw [coeff_pderiv, tsub_add_cancel_of_le e, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub this]; ring
  · rw [show I i = 0 by simpa [Finsupp.single_le_iff] using e]; simp
section
variable [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V}
theorem coeff_single_one_eq_constantCoeff_pderiv {σ : Type} (i : σ) (f : SurfaceGroupOuterActions.PS p σ) : coeff (.single i 1) f = constantCoeff (pderiv (R := ℂ_[p]) i f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
theorem coeff_single_one_mul_of_constantCoeff_one {σ : Type} (i : σ) {f k : SurfaceGroupOuterActions.PS p σ} (a : constantCoeff f = 1) (b : constantCoeff k = 1) : coeff (.single i 1) (f * k) = coeff (.single i 1) f + coeff (.single i 1) k := by
  simp only [coeff_single_one_eq_constantCoeff_pderiv, map_mul, Derivation.leibniz, smul_eq_mul, map_add, a, b]; ring
theorem universal_character_log_derivative (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch c} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch c) (i v) :
    (1 + X i) * pderiv (R := ℂ_[p]) i (ch v) = coeff (.single i 1) (ch v) • ch v := by
  have o : ∀ v, constantCoeff (ch v) = 1 := fun v => ((u.2.1 0).2 v).2
  have k : ∀ I, Continuous fun v => coeff I (ch v) := fun I => (u.2.1 I).1
  refine mk_ind hP sf ⟨⟨{v | (1 + X i) * pderiv (R := ℂ_[p]) i (ch v) = coeff (.single i 1) (ch v) • ch v}, fun {x y} s t => ?_⟩, ?_⟩ ?_ (fun j => ?_) v
  · rw [Set.mem_ofPred_eq, smul_eq_C_mul] at s t ⊢
    rw [map_mul, coeff_single_one_mul_of_constantCoeff_one i (o x) (o y), map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination ch y * s + ch x * t
  · show (1 + X i) * pderiv (R := ℂ_[p]) i (ch 1) = coeff (.single i 1) (ch 1) • ch 1
    simp [coeff_single_one_eq_constantCoeff_pderiv]
  · refine mk_cl (f := fun v => (1 + X i) * pderiv (R := ℂ_[p]) i (ch v)) (h := fun v => coeff (.single i 1) (ch v) • ch v)
      (mk_cm (a := fun _ => 1 + X i) (b := fun v => pderiv (R := ℂ_[p]) i (ch v)) (fun _ => continuous_const) fun I => ?_) fun I => (k _).mul (k I)
    show Continuous fun v => coeff I (pderiv (R := ℂ_[p]) i (ch v))
    simp only [coeff_pderiv]
    exact (k _).mul continuous_const
  · show (1 + X i) * pderiv (R := ℂ_[p]) i (ch _) = coeff (.single i 1) (ch _) • ch _
    rw [coeff_single_one_eq_constantCoeff_pderiv, u.1]
    obtain rfl | n := eq_or_ne j i
    · simp
    · simp [pderiv_X_of_ne n]
theorem universal_character_additive_aux_a (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch c} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch c) (i) : isContinuousAdditiveFun (ch · (.single i 1)) ∧ ∀ I, ∃ r s : ℂ_[p],
    (ch · (I + .single i 1)) = r • ((ch · (.single i 1)) * (ch · I)) + s • (ch · I) := by
  have h : ∀ x y, coeff (.single i 1) (ch (x * y)) = coeff (.single i 1) (ch x) + coeff (.single i 1) (ch y) := fun x y => by
    rw [map_mul]; exact coeff_single_one_mul_of_constantCoeff_one i ((u.2.1 0).2 x).2 ((u.2.1 0).2 y).2
  have k := universal_character_log_derivative hP sf u i
  refine ⟨⟨(u.2.1 _).1, h⟩, fun I => ⟨(I i + 1 : ℂ_[p])⁻¹, -(I i + 1 : ℂ_[p])⁻¹ * I i, funext fun v => ?_⟩⟩
  have t := congrArg (coeff I) (k v)
  rw [add_mul, one_mul, map_add, coeff_X_mul_pderiv₅, coeff_pderiv, map_smul, smul_eq_mul] at t
  have n : (I i + 1 : ℂ_[p]) ≠ 0 := Nat.cast_add_one_ne_zero _
  show coeff (I + .single i 1) (ch v) = _ * (coeff (.single i 1) (ch v) * coeff I (ch v)) + _ * coeff I (ch v)
  field_simp
  linear_combination t
theorem universal_character_additive_aux_b (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch c} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch c) (I : _ →₀ ℕ) : ∀ n, I.degree ≤ n → (ch · I) ∈ Submodule.span ℂ_[p] (additiveProductsUpTo n) := by
  induction I using finsupp_nat_induction_single_one with
  | a => exact fun n _ => Submodule.subset_span ⟨[], n.zero_le, by simp, funext fun v => ((u.2.1 0).2 v).2⟩
  | b I i h =>
    intro n d
    obtain ⟨x, y⟩ := universal_character_additive_aux_a hP sf u i
    obtain ⟨r, s, e⟩ := y I
    rw [map_add, Finsupp.degree_single] at d
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (h n (by omega)))
    refine (Submodule.span_le (p := (Submodule.span ℂ_[p] (additiveProductsUpTo n)).comap (LinearMap.mulLeft ℂ_[p] _))).2 ?_ (h _ le_rfl)
    rintro _ ⟨L, l1, l2, rfl⟩
    exact Submodule.subset_span ⟨_ :: L, by rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨x, l2⟩, rfl⟩
omit [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem Pa_of_mem_span_additive_products {n} {f : V → ℂ_[p]} (h : f ∈ Submodule.span ℂ_[p] (additiveProductsUpTo n)) : IsPolynomialInHoms f :=
  (Submodule.span_le (p := Subalgebra.toSubmodule _)).2 (by rintro _ ⟨L, -, l, rfl⟩; exact Subalgebra.list_prod_mem _ fun m e => Algebra.subset_adjoin (l m e)) h
omit [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem moments_point_derivation_leibniz {n} (l : V →₀ ℂ_[p]) (h : ∀ L : List (V → ℂ_[p]), L.length ≤ n + n → L.length ≠ 1 → (∀ m ∈ L, isContinuousAdditiveFun m) → (l.sum fun y x => x * L.prod y) = 0) {f k}
    (a : f ∈ Submodule.span ℂ_[p] (additiveProductsUpTo n)) (b : k ∈ Submodule.span ℂ_[p] (additiveProductsUpTo n)) : (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k 1 + f 1 * l.sum fun y x => x * k y := by
  refine finsupp_sum_mul_leibniz_of_mem_span l 1 ?_ a b
  rintro _ _ ⟨L, l1, l2, rfl⟩ ⟨M, m1, m2, rfl⟩
  have o := h [] (by simp) (by simp) (by simp)
  have z : ∀ m : V → ℂ_[p], isContinuousAdditiveFun m → m 1 = 0 := fun m e => by simpa using e.2 1 1
  rcases L with _ | ⟨x, L⟩
  · rw [o]; simp
  rcases M with _ | ⟨y, M⟩
  · rw [o]; simp
  have := h (x :: L ++ y :: M) (by rw [List.length_append]; omega) (by simp) (List.forall_mem_append.2 ⟨l2, m2⟩)
  rw [List.prod_append] at this
  refine this.trans ?_
  simp [z x (l2 x (by simp)), z y (m2 y (by simp))]
omit [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] in
theorem character_and_cocycle_commutator {R : Type} [CommRing R] (ch : V →* R) {D : V → R} (e : ∀ x y, D (x * y) = D x + ch x * D y) (x u) :
    ch (x * u * (u * x)⁻¹) = 1 ∧ D (x * u * (u * x)⁻¹) = (ch x - 1) * D u - (ch u - 1) * D x := by
  have o : ch (x * u * (u * x)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (ch x), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have := e (x * u * (u * x)⁻¹) (u * x)
  rw [inv_mul_cancel_right, o, e x, e u] at this
  exact ⟨o, by linear_combination -this⟩
end
def isLeftMulOnCommutator (T : (V → ℂ_[p]) → V → ℂ_[p]) (c : ℕ) (l : V →₀ ℂ_[p]) : Prop := ∀ f, IsPolynomialOfDegreeLt c f → (∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) → ∀ v, (∀ m : V → ℂ_[p], isContinuousAdditiveFun m → m v = 0) →
  T f v = l.sum fun y x => x * (f (y * v) - f y)
omit [TopologicalSpace V] in
theorem linearCombination_character_mul_right {σ : Type} (ch : V →* SurfaceGroupOuterActions.PS p σ) (l : V →₀ ℂ_[p]) (r : SurfaceGroupOuterActions.PS p σ) : Finsupp.linearCombination ℂ_[p] (fun y => ch y * r) l = Finsupp.linearCombination ℂ_[p] ch l * r := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
theorem coeff_eq_zero_of_coeff_mul_X_eq_zero {σ : Type} (i : σ) {n} {A : SurfaceGroupOuterActions.PS p σ} (h : ∀ I : σ →₀ ℕ, I.degree < n + 1 → coeff I (A * X i) = 0) (I : σ →₀ ℕ) (d : I.degree < n) : coeff I A = 0 := by
  have := h (I + .single i 1) (by rw [map_add, Finsupp.degree_single]; omega)
  rwa [X_def, coeff_add_mul_monomial, mul_one] at this
variable [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {a b : Fin g → V}
theorem universal_character_additive_aux_c (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch d} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch d) {T n l} (k : isLeftMulOnCommutator T n l) (i j x y) (I : _ →₀ ℕ) (e : I.degree < n) :
    cf T (d i j) (x * y * (y * x)⁻¹) I = (Finsupp.linearCombination ℂ_[p] ch l * d i j (x * y * (y * x)⁻¹)) I := by
  classical
  have c1 := (u.2.2 i j).1
  refine (k _ (((linearUniqueness_main p V g a b hP sf ch d n u).2.1 I e).2 i j) (fun y => ?_) _ fun m h => ?_).trans
    (((congrFun (linearCombination_character_mul_right ch l _) I).symm.trans ((linearCombination_series_apply _ _ _).trans ?_)).symm)
  · rw [show (fun v => d i j (v * y) I - d i j v I) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal I, coeff t.2 (d i j y) • (ch · t.1) from funext fun v => by
      show coeff I (d i j (v * y)) - coeff I (d i j v) = _
      rw [c1, map_add, add_sub_cancel_left, coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _]
    exact Subalgebra.sum_mem _ fun t _ => Subalgebra.smul_mem _ (Pa_of_mem_span_additive_products (universal_character_additive_aux_b hP sf u _ _ le_rfl)) _
  · simpa using (character_and_cocycle_commutator (1 : V →* ℂ_[p]) (by simpa using h.2) x y).2
  · exact Finsupp.sum_congr fun t _ => congrArg _ (congrFun (show _ = d i j (t * _) - d i j t by rw [c1 t]; ring) I)
theorem universal_character_additive_aux_d (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch d} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch d) (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p])
    (pl : ∀ m f h, IsPolynomialOfDegreeLt m f → IsPolynomialOfDegreeLt m h → T (f * h) = T f * h + f * T h) (k1 : ∀ m f, IsPolynomialOfDegreeLt m f → isContinuousAdditiveFun f → T f = 0) (I) : T (ch · I) = 0 := by
  have k := fun m I e => ((linearUniqueness_main p V g a b hP sf ch d m u).2.1 I e).1
  induction I using finsupp_nat_induction_single_one with
  | a =>
    have := pl 1 _ _ (k 1 0 (by simp)) (k 1 0 (by simp))
    rw [show (ch · 0) = 1 from funext fun v => ((u.2.1 0).2 v).2] at this ⊢
    simpa using this
  | b I i h =>
    obtain ⟨x, y⟩ := universal_character_additive_aux_a hP sf u i
    obtain ⟨r, s, e⟩ := y I
    have t := k (I.degree + 2) (.single i 1) (by rw [Finsupp.degree_single]; omega)
    rw [e, map_add, map_smul, map_smul, pl _ _ _ t (k _ I (by omega)), h, k1 _ _ t x]
    simp
theorem universal_character_scalar (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) {ch d} (u : IsUniversalKoszulData (p := p) (Sum.elim a b) ch d) (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (z : ∀ I, T (ch · I) = 0)
    (cm : ∀ m f, IsPolynomialOfDegreeLt m f → ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y) (sk : ∀ n, ∃ l, isLeftMulOnCommutator T n l) :
    ∃ (s : SurfaceGroupOuterActions.PS p _) (w : Fin g ⊕ Fin g → SurfaceGroupOuterActions.PS p _), (∀ i j v, cf T (d i j) v = s * d i j v + (ch v - 1) * (w i * M.fx p j - w j * M.fx p i)) ∧
      ∀ n l, isLeftMulOnCommutator T (n + 2) l → ∀ I : _ →₀ ℕ, I.degree < n → (l.sum fun y x => x * ch y I) = s I := by
  let o : Fin g ⊕ Fin g := .inl ⟨0, by have := sf.1; omega⟩
  obtain ⟨k, k1, -⟩ := mk_four sf.1 o o o
  obtain ⟨r, r1, r2, -⟩ := mk_four sf.1 o k k
  have z1 : mkL T ch = 0 := funext fun v => funext fun I => congrFun (z I) v
  have z2 : mkL T (fun _ => (1 : SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g))) = 0 := funext fun v => funext fun I => by
    have := congrFun (congrArg (coeff I (1 : SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g)) • ·) (z 0)) v
    simp only [← map_smul, smul_zero] at this
    exact (congrArg (T · v) (funext fun y => by simp [((u.2.1 0).2 y).2]; rfl)).trans this
  have cc : ∀ i j x y, cf T (d i j) (x * y) = cf T (d i j) x + ch x * cf T (d i j) y := fun i j x y => by
    have c1 := (u.2.2 i j).1
    have : cf T (d i j) (x * y) = mkL T (fun v => d i j (v * y)) x + mkL T (fun v => d i j (x * v)) y := funext fun I =>
      cm _ _ (((linearUniqueness_main p V g a b hP sf ch d _ u).2.1 I (Nat.lt_succ_self _)).2 i j) x y
    rw [this, show (fun v => d i j (v * y)) = d i j + d i j y • ⇑ch from funext fun v => by simp [c1, mul_comm],
      show (fun v => d i j (x * v)) = d i j x • (fun _ => 1) + ch x • d i j from funext fun v => by simp [c1], map_add, map_add, map_smul, map_smul, map_smul, z1, z2]
    simp only [smul_zero, add_zero, zero_add]
    rfl
  obtain ⟨q, hq⟩ : ∃ q, q = Sum.elim a b o * Sum.elim a b k * (Sum.elim a b k * Sum.elim a b o)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q1, q2⟩ := character_and_cocycle_commutator ch (u.2.2 k r).1 (Sum.elim a b o) (Sum.elim a b k)
  rw [(u.2.2 k r).2.2, (u.2.2 k r).2.2, u.1, if_pos rfl, if_neg r2.symm, if_neg k1.symm, if_neg r1.symm, sub_self, mul_zero, sub_zero, sub_zero, add_sub_cancel_left, ← hq] at q2
  rw [← hq] at q1
  have kq := fun n l (h : isLeftMulOnCommutator T n l) I e => hq ▸ universal_character_additive_aux_c hP sf u h k r (Sum.elim a b o) (Sum.elim a b k) I e
  obtain ⟨s, w, h⟩ := mk_alg sf.1 o (d := fun v => ch v - 1) (N := fun i j => cf T (d i j)) (fun i => by rw [u.1, add_sub_cancel_left]) (fun i j => (u.2.2 i j).2.2)
    (fun i j => ⟨d k r q * X o, cf T (d k r) q * X o, d k r q * cf T (d i j) (Sum.elim a b o) - cf T (d k r) q * d i j (Sum.elim a b o),
      mul_ne_zero (q2 ▸ mul_ne_zero (mk_ne o) (mk_fp r).1) (mk_ne o), fun v => by
        have e : cf T (d i j) (Sum.elim a b o * v * (v * Sum.elim a b o)⁻¹) * d k r q = cf T (d k r) q * d i j (Sum.elim a b o * v * (v * Sum.elim a b o)⁻¹) := funext fun I => by
          obtain ⟨l, h⟩ := sk (I.degree + 1)
          rw [coeff_mul_congr_of_degree_le (fun J e => universal_character_additive_aux_c hP sf u h i j _ _ J (by omega)), coeff_mul_congr_of_degree_le (fun J e => kq _ l h J (by omega)), mul_right_comm]
        rw [(character_and_cocycle_commutator ch (cc i j) _ _).2, (character_and_cocycle_commutator ch (u.2.2 i j).1 _ _).2, u.1] at e
        linear_combination e⟩) (fun j k => congrFun (mk_rel hP sf u o j k)) fun j k v => by
      have := congrArg (mkL T) (mk_rel hP sf u o j k)
      rw [map_sub, map_smul, map_smul, map_smul] at this
      exact congrFun this v
  refine ⟨s, w, h, fun n l m I e => (linearCombination_series_apply l ch I).symm.trans (sub_eq_zero.1 ((map_sub (coeff I) (Finsupp.linearCombination ℂ_[p] ch l) s).symm.trans ?_))⟩
  obtain ⟨t, t1, t2⟩ := exists_mul_self_eq_one_eq_X_swap_mul (p := p) r
  refine coeff_eq_zero_of_coeff_mul_X_eq_zero r.swap (coeff_eq_zero_of_coeff_mul_X_eq_zero o fun J e => ?_) I e
  have : coeff J (_ * t) = coeff J (_ * t) := coeff_mul_congr_of_degree_le (I := J) (fun K f => kq _ l m K (by omega)) t
  rw [h, q1, q2, t2, eq_comm, ← sub_eq_zero, ← map_sub] at this
  refine .trans (congrArg (coeff J) ?_) this
  linear_combination -(Finsupp.linearCombination ℂ_[p] ch l - s) * X o * X r.swap * t1
theorem operator_eq_sum_left_right_differences (hP : ProP p V) (sf : IsProPSurfaceGroup p a b) (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (c : ℕ) (pl : ∀ m f h, IsPolynomialOfDegreeLt m f → IsPolynomialOfDegreeLt m h → T (f * h) = T f * h + f * T h)
    (k1 : ∀ m f, IsPolynomialOfDegreeLt m f → isContinuousAdditiveFun f → T f = 0) (cm : ∀ m f, IsPolynomialOfDegreeLt m f → ∀ x y, T f (x * y) = T (fun v => f (v * y)) x + T (fun v => f (x * v)) y)
    (sk : ∀ n, ∃ l, isLeftMulOnCommutator T n l ∧ ∀ L : List (V → ℂ_[p]), L.length ≤ n → L.length ≠ 1 → (∀ m ∈ L, isContinuousAdditiveFun m) → (l.sum fun y x => x * L.prod y) = 0) :
    ∃ l W : V →₀ ℂ_[p], (W.sum fun _ x => x) = 0 ∧ (∀ f k, IsPolynomialInHoms f → IsPolynomialInHoms k → IsPolynomialOfDegreeLt c f → IsPolynomialOfDegreeLt c k →
      (l.sum fun y x => x * (f y * k y)) = (l.sum fun y x => x * f y) * k 1 + f 1 * l.sum fun y x => x * k y) ∧ ∀ f, IsPolynomialOfDegreeLt c f → (IsPolynomialInHoms f → T f = 0) ∧
      ((∀ y, IsPolynomialInHoms fun v => f (v * y) - f v) → ∀ v, T f v = (l.sum fun y x => x * (f (y * v) - f y)) + W.sum fun y x => x * (f (v * y) - f y)) := by
  classical
  obtain ⟨ch, d, u⟩ := unipotent_matrix_property_of_filtration A.ring_filtration_property p V g a b hP sf
  have z := universal_character_additive_aux_d hP sf u T pl k1
  obtain ⟨s, w, h, hs⟩ := universal_character_scalar hP sf u T z cm fun n => (sk n).imp fun _ e => e.1
  obtain ⟨l, l1, l2⟩ := sk (c + c + 1 + 2)
  have hl := hs _ l l1
  choose L hL using fun i => (linearUniqueness_main p V g a b hP sf ch d c u).1 (w i)
  have sp := (linearUniqueness_main p V g a b hP sf ch d c u).2.2
  have sq : ∀ f, IsPolynomialOfDegreeLt c f → IsPolynomialInHoms f → f ∈ Submodule.span ℂ_[p] (additiveProductsUpTo c) := fun f x y => Submodule.span_le.2 (by rintro _ ⟨I, e, rfl⟩; exact universal_character_additive_aux_b hP sf u I c e.le) ((sp f x).1 y)
  obtain ⟨W, hW⟩ : ∃ W : V →₀ ℂ_[p], ∀ F : V → SurfaceGroupOuterActions.PS p (Fin g ⊕ Fin g), Finsupp.linearCombination ℂ_[p] F W =
      ∑ i, Finsupp.linearCombination ℂ_[p] (fun y => F (y * Sum.elim a b i) - F y) (L i) := ⟨∑ i, ((L i).mapDomain (· * Sum.elim a b i) - L i), fun F => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Finsupp.linearCombination_mapDomain]
    simp [Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub]⟩
  have lc := linearCombination_character_mul_right ch
  refine ⟨l, W, ?_, fun f k f1 k1 f2 k2 => moments_point_derivation_leibniz l (fun L e => l2 L (by omega)) (sq _ f2 f1) (sq _ k2 k1), fun f m => ⟨fun q => ?_, fun q v => ?_⟩⟩
  · have := congrArg (coeff 0) (hW fun _ => 1)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  · exact (Submodule.span_le (p := LinearMap.ker T)).2 (by rintro _ ⟨I, -, rfl⟩; exact z I) ((sp _ m).1 q)
  have := Submodule.span_induction (p := fun f _ => T f v = (l.sum fun y x => x * (f (y * v) - f y)) + W.sum fun y x => x * (f (v * y) - f y)) ?_ (by simp)
    (fun _ _ _ _ x y => ?_) (fun r _ _ x => ?_) ((sp _ m).2 q)
  · rw [show (fun v => f v - f 1) = f - f 1 • (ch · 0) from funext fun v => by simp [((u.2.1 0).2 v).2], map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, z] at this
    simpa [ ((u.2.1 0).2 _).2] using this
  · rintro _ ⟨i, j, I, x, rfl⟩
    have c1 := (u.2.2 i j).1
    have w1 := hW fun y => d i j (v * y) - d i j y
    rw [Finset.sum_congr rfl fun k _ => (congrArg (Finsupp.linearCombination ℂ_[p] · (L k)) (funext fun y => by simp only [c1]; ring)).trans
      (lc (L k) ((ch v - 1) * d i j (Sum.elim a b k)))] at w1
    simp only [(u.2.2 i j).2.2, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at w1
    refine (congrArg (coeff I) (h i j v)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply l ch J).trans (hl J (by omega))).symm) _).trans ((congrFun (lc l _) I).symm.trans ((linearCombination_series_apply _ _ _).trans ?_))
      exact Finsupp.sum_congr fun y _ => congrArg _ (congrFun (show _ = d i j (y * v) - d i j y by rw [c1]; ring) I)
    · refine .trans ?_ ((congrArg (coeff I) w1).symm.trans (linearCombination_series_apply _ _ _))
      rw [mul_sub, mul_left_comm, mul_left_comm _ (w j)]
      rw [map_sub, map_sub]
      exact congrArg₂ (· - ·) (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply _ ch J).trans (hL i J (by omega))).symm) _) (coeff_mul_congr_of_degree_le (fun J e => ((linearCombination_series_apply _ ch J).trans (hL j J (by omega))).symm) _)
  · simp only [map_add, Pi.add_apply, add_sub_add_comm, mul_add, Finsupp.sum_add, x, y]; ring
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm _ r, ← Finsupp.mul_sum, x]; ring
theorem metabelianQuotients_holds₂ : MomentExistenceStatement := by
  classical
  intro p _ Y w ν T0 nt o0 k1 sk V c o
  obtain ⟨T', o', pl, -⟩ := inducedOperatorExists_holds p Y w ν nt
  obtain ⟨hP, g, a, b, sf⟩ := isProPSurfaceGroup_of_isOpen_subgroup Y V o
  have := OpenImageReduction.compactSpace_open_subgroup o
  obtain ⟨E, hE⟩ : ∃ E : (V → ℂ_[p]) →ₗ[ℂ_[p]] Y.F, ∀ f q, E f q = if h : q ∈ V then f ⟨q, h⟩ else 0 :=
    ⟨⟨⟨fun f q => if h : q ∈ V then f ⟨q, h⟩ else 0, fun _ _ => funext fun q => by by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => funext fun q => by
      by_cases h : q ∈ V <;> simp [h]⟩, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p], ∀ f v, T f v = T' (E f) v := ⟨LinearMap.funLeft _ _ Subtype.val ∘ₗ T' ∘ₗ E, fun _ _ => rfl⟩
  have e1 : ∀ f (v : V), E f v = f v := fun f v => by simp [hE]
  have p1 : ∀ m f, SurfaceGroupOuterActions.IsKilledByAugmentationPower V m f → IsPolynomialOfDegreeLt m fun v : V => f v := fun m f h => ⟨h.1.comp continuous_subtype_val, fun l e => funext fun y =>
    ((dl_map_coe_subgroup V f l).1 y).symm.trans (congrFun (h.2 _ (by simpa using e) (by simp +contextual)) _)⟩
  have p0 : ∀ f, Continuous f → Continuous (E f) := fun f h => continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ ContinuousOn.union_of_isOpen
      (continuousOn_iff_continuous_domRestrict.2 (h.congr fun v => (e1 f v).symm)) (continuousOn_const.congr fun x n => (hE f x).trans (dif_neg n)) o
      (V.isClosed_of_isOpen o).isOpen_compl)
  have p2 : ∀ m f, IsPolynomialOfDegreeLt m f → SurfaceGroupOuterActions.IsKilledByAugmentationPower V m (E f) := fun m f h => ⟨p0 f h.1, fun l e u => funext fun y => by
    lift l to List V using u
    by_cases n : y ∈ V
    · exact ((dl_map_coe_subgroup V _ l).1 ⟨y, n⟩).trans (by simp only [e1]; exact congrFun (h.2 l (by simpa using e)) _)
    · exact (dl_map_coe_subgroup V _ l).2 (fun x n => (hE f x).trans (dif_neg n)) y n⟩
  have e0 : ∀ f, ∀ x ∉ V, E f x = 0 := fun f x n => (hE f x).trans (dif_neg n)
  have p3 : ∀ f, isContinuousAdditiveFun f → C.IsZeroExtendedHom V (E f) := fun f h => ⟨p0 f h.1, e0 f, fun x a y b => (e1 f (⟨x, a⟩ * ⟨y, b⟩)).trans ((h.2 _ _).trans (congrArg₂ (· + ·) (e1 f ⟨x, a⟩).symm (e1 f ⟨y, b⟩).symm))⟩
  have t1 : ∀ c f, SurfaceGroupOuterActions.IsKilledByAugmentationPower V c f → T0 f = T' f := fun c f m => by
    obtain ⟨k, r, φ, c, -, e, -⟩ := ((openImage_an_holds p Y).2 V c o).2.2
    obtain ⟨x, rfl⟩ := e _ m
    rw [o0 _ r φ c, ← o' _ r φ c]
  have t0 : ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower V c f → (∀ x ∉ V, f x = 0) → ∀ v : V, T0 f v = T (fun v => f v) v := fun f m n v => by
    rw [hT, t1 c f m]
    exact congrArg (T' · _) (funext fun q => by rw [hE]; split_ifs with y; exacts [rfl, n q y])
  obtain ⟨l, W, a1, a2, a3⟩ := operator_eq_sum_left_right_differences hP sf T c (fun m f h u v => funext fun y => by
      rw [hT, show E _ = E f * E h from funext fun q => by by_cases n : q ∈ V <;> simp [hE, n], (pl V _ _ _ o (p2 _ _ u) (p2 _ _ v)).2.1]
      simp [← hT, e1]) (fun m f u h => funext fun v => by rw [hT, ← t1 m _ (p2 m f u), k1 V _ o (p3 f h)]; rfl) (fun m f u x y => by
      rw [hT, hT, hT]
      refine ((C.cm_of openImage_an_holds C.layerCohomology_holds p Y w ν T' V m _ nt o' o (p2 m f u)).2 x y).trans (congrArg₂ (T' · x + T' · y) (funext fun q => ?_) (funext fun q => ?_))
      · by_cases n : q ∈ V
        exacts [(e1 f (⟨q, n⟩ * y)).trans (e1 (fun v => f (v * y)) ⟨q, n⟩).symm, (e0 _ _ fun m => n ((V.mul_mem_cancel_right y.2).1 m)).trans (e0 _ _ n).symm]
      · by_cases n : q ∈ V
        exacts [(e1 f (x * ⟨q, n⟩)).trans (e1 (fun v => f (x * v)) ⟨q, n⟩).symm, (e0 _ _ fun m => n ((V.mul_mem_cancel_left x.2).1 m)).trans (e0 _ _ n).symm]) fun n => by
    obtain ⟨l, ⟨l1, l2⟩, l3⟩ := sk V n o
    have s : ∀ F : Y.Q → ℂ_[p] → ℂ_[p], ((l.subtypeDomain (· ∈ V)).sum fun y x => F y x) = l.sum F := fun F => Finsupp.sum_subtypeDomain_index fun x e => l1 e
    refine ⟨l.subtypeDomain (· ∈ V), fun f u q v z => ?_, fun L x y z => .trans ?_ ((s _).trans (l3 _ x y (fun i => E L[i]) fun i => p3 _ (z _ (List.getElem_mem _))))⟩
    · rw [hT, ← t1 n _ (p2 n f u), l2 _ (p2 n f u) (e0 f) (fun y e => ?_) v v.2 fun m h => z (fun v => m v) ⟨h.1.comp continuous_subtype_val, fun a b => h.2.2 _ a.2 _ b.2⟩, ← s]
      · exact Finsupp.sum_congr fun y _ => congrArg _ (congrArg₂ (· - ·) (e1 f (y * v)) (e1 f y))
      · have := q ⟨y, e⟩
        simp only [← e1 f] at this
        exact this
    · refine Finsupp.sum_congr fun y _ => congrArg _ ?_
      rw [← Fin.prod_univ_getElem, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => (e1 _ y).symm
  exact ⟨l, W, a1, fun f k f1 k1 f2 k2 => a2 _ _ f1 k1 (p1 _ _ f2) (p1 _ _ k2), fun f m n => ⟨fun q v y => (t0 f m n ⟨v, y⟩).trans (congrFun ((a3 _ (p1 _ _ m)).1 q) _),
    fun q v y => (t0 f m n ⟨v, y⟩).trans ((a3 _ (p1 _ _ m)).2 (fun y => q y y.2) _)⟩⟩
end ProPGrothendieck.IR

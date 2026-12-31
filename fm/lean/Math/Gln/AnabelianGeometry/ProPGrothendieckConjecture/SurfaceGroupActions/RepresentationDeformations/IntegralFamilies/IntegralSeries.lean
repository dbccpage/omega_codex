import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {V σ : Type} [Group V] [TopologicalSpace V]
section
variable {σ τ : Type}
theorem s3_sub [Finite σ] (a : σ → PS p τ) (h : ∀ i, constantCoeff (a i) = 0) : ∃ φ : PS p σ →+* PS p τ, (∀ i, φ (X i) = a i) ∧ ∀ K : τ →₀ ℕ,
    ∃ (S : Finset (σ →₀ ℕ)) (x : _ → ℂ_[p]), (∀ I ∈ S, I.degree ≤ K.degree) ∧ ∀ f, φ f K = ∑ I ∈ S, x I * f I := by
  have H := hasSubst_of_constantCoeff_zero h
  refine ⟨(substAlgHom (R := ℂ_[p]) H).toRingHom, substAlgHom_X H, fun K => ⟨(Finsupp.finite_of_degree_le K.degree).toFinset, fun I => coeff K (I.prod fun s e => a s ^ e),
    fun I m => by simpa using m, fun f => ?_⟩⟩
  show coeff K (substAlgHom H f) = _
  rw [substAlgHom_apply, coeff_subst H, finsum_eq_sum_of_support_subset (s := (Finsupp.finite_of_degree_le K.degree).toFinset) _ fun I m => ?_]
  · exact Finset.sum_congr rfl fun I _ => mul_comm _ _
  by_contra n
  refine m ?_
  dsimp only [Finsupp.prod]
  rw [coeff_of_lt_order (d := K) (lt_of_lt_of_le (b := (I.degree : ℕ∞)) (by simpa using n) (le_trans ?_ (le_order_prod _ _))), smul_zero]
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => le_trans (by simpa using nsmul_le_nsmul_right (one_le_order_iff_constCoeff_eq_zero.2 (h i)) (I i)) (le_order_pow _)
theorem rename_inl_mul_rename_inr_apply_sumElim [Finite σ] [Finite τ] (f : PS p σ) (h : PS p τ) (I J) : (rename Sum.inl f * rename Sum.inr h : PS p (σ ⊕ τ)) (I.sumElim J) = f I * h J := by
  classical
  show coeff _ (rename Sum.inl f * rename Sum.inr h) = _
  rw [coeff_mul, Finset.sum_eq_single (I.embDomain .inl, J.embDomain .inr) (fun x m n => ?_) fun n => (n (by simp [Finsupp.sumElim_eq_add, Finsupp.embDomain_eq_mapDomain]; skip)).elim]
  · exact congrArg₂ (· * ·) (coeff_embDomain_rename .inl f I) (coeff_embDomain_rename .inr h J)
  by_contra o
  obtain ⟨x, y⟩ := x
  obtain ⟨A, rfl⟩ := not_not.1 fun u => left_ne_zero_of_mul o (coeff_rename_eq_zero _ f u)
  obtain ⟨B, rfl⟩ := not_not.1 fun u => right_ne_zero_of_mul o (coeff_rename_eq_zero _ h u)
  rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.sumElim_eq_add] at m
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (a₁ := (A, B)) (a₂ := (I, J)) m)
  exact n (by simp only [Finsupp.embDomain_eq_mapDomain]; rfl)
variable (p σ) in
def s3O : Subring (PS p σ) where
  carrier := {f | ∀ I, ‖coeff I f‖ ≤ 1}
  mul_mem' a b I := by
    classical
    rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => (norm_mul_le _ _).trans (mul_le_one₀ (a _) (norm_nonneg _) (b _))
  one_mem' I := by classical rw [coeff_one]; split_ifs <;> simp
  add_mem' a b I := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a I) (b I))
  zero_mem' I := by simp
  neg_mem' a I := by rw [map_neg, norm_neg]; exact a I
theorem s3_X (i : σ) : X i ∈ s3O p σ := fun I => by classical rw [coeff_X]; split_ifs <;> simp
end
theorem coeff_mul_congr_of_degree_le {σ : Type} {A B : PS p σ} {I : σ →₀ ℕ} (h : ∀ J : σ →₀ ℕ, J.degree ≤ I.degree → A J = B J) (C : PS p σ) : (A * C) I = (B * C) I := by
  classical
  show coeff I (A * C) = coeff I (B * C)
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_congr rfl fun x m => congrArg (· * _) (h _ (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add]; exact le_self_add))
theorem linearCombination_series_apply {σ V : Type} (l : V →₀ ℂ_[p]) (F : V → PS p σ) (I) : Finsupp.linearCombination ℂ_[p] F l I = l.sum fun y x => x * F y I :=
  map_finsuppSum (coeff I) l fun y x => x • F y
theorem mk_c0 {f : PS p σ} (h : constantCoeff f = 0) : f 0 = 0 := h
theorem mk_ind [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {a b : Fin g → V} (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (D : Submonoid V)
    (c : IsClosed (D : Set V)) (m : ∀ i, Sum.elim a b i ∈ D) (y) : y ∈ D :=
  mk_dense hP h ⟨D, fun {x} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem u n) c ((closure_range_zpow_eq_pow x).le (subset_closure ⟨-1, zpow_neg_one x⟩))⟩ c m y
omit [Group V] in
theorem mk_cl {f h : V → PS p σ} (a : ∀ I, Continuous fun v => f v I) (b : ∀ I, Continuous fun v => h v I) : IsClosed {v | f v = h v} := by
  convert isClosed_iInter fun I => isClosed_eq (a I) (b I)
  exact Set.ext fun v => ⟨fun e => Set.mem_iInter.2 (congrFun e), fun e => funext fun I => (Set.mem_iInter.1 e I :)⟩
def s3M {R : Type} [CommRing R] (e u : R) (h : e * e = e) : R × R →* Matrix (Fin 3) (Fin 3) R where
  toFun x := !![x.1 * x.2, e * (x.1 - 1) * x.2, e * (1 - x.2 + u * (x.1 * x.2 - 1)); 0, x.2, e * (x.2 - 1); 0, 0, 1]
  map_one' := by simp [one_fin_three]
  map_mul' x y := by
    rw [mul_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination -(x.1 - 1) * x.2 * (y.2 - 1) * h
theorem s3_alg {R : Type} [CommRing R] [NoZeroDivisors R] {A B A' B' s s1 s2 b1 b2 e n n' : R} {Z : Matrix (Fin 3) (Fin 3) R} (s0 : s ≠ 0) (a : A - 1 ≠ 0) (b : B - 1 ≠ 0) (b0 : B ≠ 0)
    (a' : A' - 1 ≠ 0) (b' : B' - 1 ≠ 0) (b0' : B' ≠ 0) {M M' : Matrix (Fin 3) (Fin 3) R} (m : M = !![A * B, (A - 1) * B, e; 0, B, B - 1; 0, 0, 1])
    (m' : M' = !![A' * B', 0, 0; 0, B', 0; 0, 0, 1]) (h1 : s * ((s1 + b1) * (A - 1) * B) = (Z * M - M * Z) 0 1) (h2 : s * ((s2 + b2) * (B - 1)) = (Z * M - M * Z) 1 2)
    (h3 : s * n = (Z * M - M * Z) 0 2) (k1 : s * (b1 * (A' - 1) * B') = (Z * M' - M' * Z) 0 1) (k2 : s * (b2 * (B' - 1)) = (Z * M' - M' * Z) 1 2)
    (k3 : s * n' = (Z * M' - M' * Z) 0 2) (k4 : s * 0 = (Z * M' - M' * Z) 1 0) (k5 : s * 0 = (Z * M' - M' * Z) 2 1) :
    (A' * B' - 1) * (n - (s1 + s2) * e + b1 * (B - 1) - b2 * (A - 1) * B) = (A * B - 1) * n' := by
  have := NoZeroDivisors.to_isCancelMulZero R
  subst m m'
  simp only [Matrix.sub_apply, mul_apply, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, cons_val] at h1 h2 h3 k1 k2 k3 k4 k5
  have z1 : Z 1 0 = 0 := mul_right_cancel₀ (mul_ne_zero a' b0') (by linear_combination -k4)
  have z2 : Z 2 1 = 0 := mul_right_cancel₀ b' (by linear_combination -k5)
  have z3 : Z 0 1 = -s * b1 := mul_right_cancel₀ (mul_ne_zero a' b0') (by linear_combination k1)
  have z4 : Z 1 2 = -s * b2 := mul_right_cancel₀ b' (by linear_combination k2)
  rw [z2, z3] at h1
  rw [z1, z4] at h2
  rw [z3, z4] at h3
  have z5 : Z 0 0 = Z 1 1 + s * s1 := mul_right_cancel₀ (mul_ne_zero a b0) (by linear_combination -h1)
  have z6 : Z 1 1 = Z 2 2 + s * s2 := mul_right_cancel₀ b (by linear_combination -h2)
  rw [z5, z6] at h3
  exact mul_left_cancel₀ s0 (by linear_combination (A' * B' - 1) * h3 - (A * B - 1) * k3)
section
variable {R : Type} [CommRing R] (A B c d f : R)
def s3N : Matrix (Fin 3) (Fin 3) R := !![A * B, c * B, f; 0, B, d; 0, 0, 1]
theorem upperTriangularThree_mul₂ (A' B' c' d' f' : R) : s3N A B c d f * s3N A' B' c' d' f' = s3N (A * A') (B * B') (c + A * c') (d + B * d') (A * B * f' + c * B * d' + f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s3N, mul_apply, Fin.sum_univ_three] <;> ring
theorem upperTriangularThree_one₂ : s3N 1 1 0 0 0 = (1 : Matrix (Fin 3) (Fin 3) R) := by simp [s3N, one_fin_three]
theorem apply_one_add_eq_upperTriangularThree (e u x y : R) (h) : s3M e u h (1 + x, 1 + y) = s3N (1 + x) (1 + y) (e * x) (e * y) (e * (u * ((1 + x) * (1 + y) - 1) - y)) := by
  simp [s3M, s3N, sub_eq_neg_add]
theorem upperTriangularThree_entry_of_entries {V : Type} {P : (V → R) → Prop} (A B c d f : V → R) (h : P (A * B) ∧ P (c * B) ∧ P f ∧ P B ∧ P d ∧ P 0 ∧ P 1) (k l) :
    P fun v => s3N (A v) (B v) (c v) (d v) (f v) k l := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  fin_cases k <;> fin_cases l
  exacts [a1, a2, a3, a6, a4, a5, a6, a6, a7]
theorem map_upperTriangularThree_sub_one {S : Type} [CommRing S] (φ : R →+* S) (k l) : φ ((s3N A B c d f - 1) k l) = (s3N (φ A) (φ B) (φ c) (φ d) (φ f) - 1) k l := by
  fin_cases k <;> fin_cases l <;> simp [s3N]
end
end ProPGrothendieck.SurfaceGroupOuterActions.M

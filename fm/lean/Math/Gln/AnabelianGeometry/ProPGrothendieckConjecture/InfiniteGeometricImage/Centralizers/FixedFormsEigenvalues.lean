import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
theorem t2_lin {K I J : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A : Matrix I I K} {B : Matrix J J K} {d : K} (h : ∀ j : ℕ, 2 - (A ^ j).trace = d * (2 - (B ^ j).trace))
    {S F : K[X]} (s : S.Separable) (a : aeval A S = 0) {c : ℕ} (b : B.charpoly ∣ F ^ c) (f : F.eval 1 = 0) : aeval A F = 0 := by
  classical
  have t : ∀ g : K[X], (aeval A g).trace = d * (aeval B g).trace + (2 - 2 * d) * g.eval 1 := fun g => by
    simp only [aeval_eq_sum_range, eval_eq_sum_range, Matrix.trace_sum, Matrix.trace_smul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-g.coeff j) * h j + (2 * d - 2) * g.coeff j * (one_pow j : (1 : K) ^ j = 1)
  obtain ⟨S', e⟩ := EuclideanDomain.gcd_dvd_right F S
  obtain ⟨F', e'⟩ := EuclideanDomain.gcd_dvd_left F S
  obtain ⟨u, v, w⟩ : IsCoprime F S' := isCoprime_of_dvd _ _ (fun o => s.ne_zero (by rw [e, o.2, mul_zero])) fun z n _ x y => n (s.squarefree z (e ▸ mul_dvd_mul (EuclideanDomain.dvd_gcd x (y.trans (Dvd.intro_left _ e.symm))) y))
  have r : aeval A F * aeval A (u * F) = aeval A F := by
    rw [← map_mul, show F * (u * F) = F - v * F' * S by linear_combination F * w - v * S' * e' + v * F' * e, map_sub, map_mul, a, mul_zero, sub_zero]
  have i : IsIdempotentElem (aeval A (u * F)) := by rw [IsIdempotentElem, map_mul, mul_assoc, ← map_mul, r, map_mul]
  have z := t ((u * F) ^ (c + 1))
  rw [aeval_eq_zero_of_dvd_aeval_eq_zero (b.trans (pow_dvd_pow_of_dvd_of_le (Dvd.intro_left u rfl) c.le_succ)) B.aeval_self_charpoly, map_pow, i.pow_succ_eq, ← Matrix.trace_toLin'_eq] at z
  rw [← r, show aeval A (u * F) = 0 from (map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := K)).injective).1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (i.map (Matrix.toLinAlgEquiv' (R := K)))).1 (z.trans (by simp [f]))), mul_zero]
theorem t2_ev {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] {T : Module.End K V} {P : K[X]} {v : V} (h : aeval T P v = 0) (r : ∀ z, IsOfFinOrder z → P.eval z ≠ 0) {n : ℕ} (n0 : n ≠ 0)
    (φ : V →ₗ[K] K) (f : ∀ j, φ (((T ^ n) ^ j) v) = φ v) : φ v = 0 := by
  have p0 : P ≠ 0 := fun o => r 1 .one (by simp [o])
  obtain ⟨g, e⟩ : P ∣ expand K n (P.roots.map fun z => X - C (z ^ n)).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    exact (isUnit_C.2 (leadingCoeff_ne_zero.2 p0).isUnit).mul_left_dvd.2 (Multiset.prod_dvd_prod_of_dvd _ _ fun z _ => by simpa using sub_dvd_pow_sub_pow X (C z) n)
  have := congrArg φ (congrArg (aeval T g) h)
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, ← e, expand_aeval, aeval_eq_sum_range, map_zero, map_zero] at this
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, f, smul_eq_mul, ← Finset.sum_mul] at this
  refine (mul_eq_zero.1 this).resolve_left fun o => ?_
  have : (P.roots.map fun z => X - C (z ^ n)).prod.eval 1 = 0 := by simpa [eval_eq_sum_range] using o
  rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at this
  obtain ⟨z, a, b⟩ := Multiset.mem_map.1 this
  exact r z (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, (sub_eq_zero.1 (by simpa using b)).symm⟩) ((mem_roots p0).1 a)
theorem t2_of (rm : LefschetzNumbersIntegralSum) (od : LongOrbits) (s1 : S1) (t1 : T1) : T2 := by
  intro p hp Y s t q hs hq ht cm ps pt V oV
  classical
  replace t1 := t1 p Y s t q hs hq ht cm ps pt
  obtain ⟨N, -, cr, hN⟩ := exists_lefschetz_ne_zero_near_one oV
  have := normal_of_Cr cr
  obtain ⟨a, a0, fa, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr ht.1)
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y oV
  let A := (zC p).mapMatrix (mx l (Subtype.val ∘ x) (t ^ a))
  obtain ⟨m, m0, hm⟩ : ∃ m ≠ 0, ∀ z ∈ A.charpoly.roots, IsOfFinOrder z → z ^ m = 1 := ⟨∏ z ∈ A.charpoly.roots.toFinset with IsOfFinOrder z, orderOf z,
    Finset.prod_ne_zero_iff.2 fun z o => (Finset.mem_filter.1 o).2.orderOf_pos.ne', fun z o w => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 o, w⟩))⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t ^ (a * m) := ⟨_, rfl⟩
  have h1 : ∀ j, HasMultiplier₂ (u ^ j) 1 := fun j => by simpa [hu] using hasMultiplier_pow (hasMultiplier_pow ht (a * m)) j
  have cu : Continuous u := pow_one u ▸ (h1 1).1
  obtain ⟨-, uV, l0⟩ := hN u cu fun y => QuotientGroup.eq.1 (by rw [hu, pow_mul]; exact (congrFun (comp_pow_eq_of_comp_eq (l := QuotientGroup.mk) (_root_.funext fun y => (QuotientGroup.eq.2 (fa y)).symm) m) y).symm)
  obtain ⟨P, e, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (mx l (Subtype.val ∘ x) u).charpoly_monic.ne_zero 1
  rw [dvd_iff_isRoot] at p1
  replace e := (Matrix.charpoly_map _ (zC p)).trans (congrArg (Polynomial.map (zC p)) e)
  have nr : ∀ z, IsOfFinOrder z → (P.map (zC p)).eval z ≠ 0 := fun z o w => by
    have : z ∈ spectrum ℂ_[p] (A ^ m) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
      rw [← map_pow, ← B.pow (continuous_coe_pow ht.1 a) (hN _ (continuous_coe_pow ht.1 a) fa).2.1, ← pow_mul, ← hu]; exact (congrArg (eval z) e).trans (by simp [w]))
    rw [spectrum.map_pow_of_pos A m0.bot_lt] at this
    obtain ⟨y, b, rfl⟩ := this
    beta_reduce at w
    rw [show y ^ m = 1 from hm y ((mem_roots A.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 b)) (o.of_pow m0), eval_one_map] at w
    exact p1 (zC_injective (w.trans (map_zero _).symm))
  have tu : u ∈ Subgroup.closure {s, t} ⊔ In Y := hu ▸ pow_mem (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))) _
  have eo : ∀ W d, IsOpenInvariant u W → (∀ j : ℕ, 2 - tr p (u ^ j) W = d * (2 - tr p (u ^ j) V)) → EqOnHomology W (aeval (pb u) (((X - 1) * P).map (zC p))) 0 := fun W d k w => by
    obtain ⟨_, x', l', -, B'⟩ := exists_surface_generators_dual_basis Y k.1
    obtain ⟨S, b, c⟩ := exists_separable_annihilator_pb_pow ht.1 (s1 p Y s t q hs hq ht cm ps pt) (mul_ne_zero a0 m0) (hu ▸ k)
    refine (Eo_aeval_pb_iff_aeval_matrix B' cu k _).2 (t2_lin (B := (zC p).mapMatrix (mx l (Subtype.val ∘ x) u)) (d := d) (fun j => ?_) b ((Eo_aeval_pb_iff_aeval_matrix B' cu k _).1 (hu ▸ c)) (c := rootMultiplicity 1 (mx l (Subtype.val ∘ x) u).charpoly + 1) (e.dvd.trans ?_) (by simp))
    · have := w j
      rwa [B'.tr (h1 j).1 (k.pow j), B.tr (h1 j).1 (uV.pow j), B'.pow cu k, B.pow cu uV, AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow, map_pow] at this
    · rw [← Polynomial.map_pow, mul_pow]
      exact Polynomial.map_dvd _ (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (dvd_pow_self P (Nat.succ_ne_zero _)))
  have main : ∀ i, ∃ d ≠ 0, IsOpenInvariant u ((nx p s t)^[i] V) ∧ IsNormalIn V ((nx p s t)^[i] V) ∧ (∀ j : ℕ, 2 - tr p (u ^ j) ((nx p s t)^[i] V) = d * (2 - tr p (u ^ j) V)) ∧ ∀ y ∈ V, y⁻¹ * u y ∈ (nx p s t)^[i] V := fun i => by
    induction i with
    | zero => exact ⟨1, one_ne_zero, uV, ⟨le_rfl, V.le_normalizer⟩, by simp, fun y o => V.mul_mem (V.inv_mem o) ((uV.2 y).2 o)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (nx p s t)^[i] V = W at ih
      obtain ⟨d, d0, k, n, w, v⟩ := ih
      obtain ⟨oO, lt, -, kk, -⟩ := t1 W k.1
      have k' := kk u tu k
      have n' : IsNormalIn V (nx p s t W) := ⟨lt.le.trans n.1, fun y o z => ((kk _ (Subgroup.mem_sup_right ⟨y, rfl⟩) (n.ke k.1 o)).2 z).symm⟩
      have n2 : IsNormalIn W (nx p s t W) := ⟨lt.le, n.1.trans n'.2⟩
      have fu : ∀ f ∈ PowerFixedForms p t W, f ∘ u = f := fun f ⟨b, r, r0, c⟩ => _root_.funext fun y => zC_injective (sub_eq_zero.1 (t2_ev (T := pb u) (v := (pb u - 1) (zC p ∘ f)) (by
        have := eo W d k w _ (isForm_padicComplex_comp b)
        rwa [mul_comm, Polynomial.map_mul, map_mul, show aeval (pb u) ((X - 1 : ℤ_[p][X]).map (zC p)) = pb u - 1 by simp] at this) nr r0 (LinearMap.proj y) fun j => by
        have g : f ∘ ⇑((u ^ r) ^ j) = f := comp_pow_eq_of_comp_eq (by rw [hu, pow_right_comm]; exact comp_pow_eq_of_comp_eq c _) j
        rw [pb_pow₂, pb_pow₂]
        exact congrArg₂ (zC p · - zC p ·) ((congrArg f (DFunLike.congr_fun (((Commute.refl u).pow_right r).pow_right j).eq y)).trans (congrFun g _)) (congrFun g y)))
      obtain ⟨N', cr', le⟩ := exists_Cr_subset_of_isOpen Y oO (one_mem _)
      have := normal_of_Cr cr'
      obtain ⟨b, b0, fb, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr' hs.1)
      have sW : IsOpenInvariant (s ^ b) W := ⟨k.1, fun y => by rw [← mul_inv_cancel_left y ((s ^ b) y), W.mul_mem_cancel_right (lt.le (le (fb y)))]⟩
      have z : ∀ j : ℕ, ∀ y ∈ W, y ∉ nx p s t W → 2 - tr p (conj y * u ^ j) (nx p s t W) = 0 := fun j y yW yO => by_contra fun ne => by
        obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖2 - tr p (conj y * u ^ j) (nx p s t W)‖⁻¹ (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
        have c0 : Commute (s ^ b) (u ^ j) := hu ▸ (cm.pow_pow b _).pow_right j
        refine ((inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 ne)).1 hM).not_ge (od p Y _ _ W _ 1 (one_mem _) y yW M (h1 j) (ps.pow b) oO n2 (fun g o => ⟨dvd_form_of_annihilated_no_root_of_unity.2 ⟨W.mul_mem (W.inv_mem o) (((k.pow j).2 g).2 o), fun f c _ _ _ _ _ => by
          rw [add_eq_left.1 ((c.1.2.2 g o _ (W.mul_mem (W.inv_mem o) (((k.pow j).2 g).2 o))).symm.trans ((congrArg f (mul_inv_cancel_left _ _)).trans (congrFun (comp_pow_eq_of_comp_eq (fu f c) j) g)))]; simp⟩, le (fb g)⟩) (by simpa using c0.eq) fun o oo g gW c => yO ?_)
        rw [← Subgroup.mul_mem_cancel_right _ oo]
        have yo := W.mul_mem yW (lt.le oo)
        generalize y * o = y at c yo
        obtain ⟨σ, hσ⟩ : ∃ σ, σ = (s ^ b) ^ p ^ M := ⟨_, rfl⟩
        have kσ : IsOpenInvariant σ W := hσ ▸ sW.pow _
        have c1 : y * (u ^ j) g = g * σ y := eq_of_conj_eq_conj (mul_right_cancel (b := u ^ j * σ) (by
          rw [show conj (y * (u ^ j) g) * (u ^ j * σ) = conj y * u ^ j * (conj g * σ) from MulEquiv.ext fun _ => by simp [mul_assoc], hσ, c.eq, ← (c0.pow_left _).eq, ← hσ]; exact MulEquiv.ext fun _ => by simp [mul_assoc]))
        have c2 : ∀ (i : ℕ), ∀ f ∈ PowerFixedForms p t W, f ((σ ^ i) y) = f y := fun i => i.rec (fun _ _ => rfl) fun i ih f ⟨b', r, r0, c⟩ => by
          rw [pow_succ']
          refine (ih (f ∘ σ) ⟨isForm_comp_of_isOpenInvariant b' (hσ ▸ continuous_coe_pow (continuous_coe_pow hs.1 b) _) kσ, r, r0, _root_.funext fun v => (congrArg f (DFunLike.congr_fun (hσ ▸ (cm.pow_pow b r).pow_left _ : Commute σ _).eq v)).trans (congrFun c _)⟩).trans ?_
          have := congrArg f c1
          rw [b'.2.2 y yo _ (((k.pow j).2 g).2 gW), b'.2.2 g gW _ ((kσ.2 y).2 yo), show f ((u ^ j) g) = f g from congrFun (comp_pow_eq_of_comp_eq (fu f ⟨b', r, r0, c⟩) j) g, add_comm] at this
          exact (add_left_cancel this).symm
        refine dvd_form_of_annihilated_no_root_of_unity.2 ⟨yo, fun f c r r0 S e1 e2 => (zC_injective ((t2_ev (T := pb (s ^ r)) (P := S.map (zC p)) (v := zC p ∘ f) (_root_.funext fun v => ?_) (by simpa only [eval_map] using e2) (mul_ne_zero b0 (pow_ne_zero M hp.1.ne_zero)) (LinearMap.proj y) fun i => by
          rw [pb_pow₂, pb_pow₂, pow_right_comm s, pow_mul, ← hσ, ← pow_mul]; exact congrArg (zC p) (c2 _ f c)).trans (map_zero _).symm)).symm ▸ dvd_zero _⟩
        have pw : ∀ i : ℕ, (LinearMap.funLeft ℤ_[p] ℤ_[p] (s ^ r) ^ i : Module.End _ _) = LinearMap.funLeft ℤ_[p] ℤ_[p] ((s ^ r) ^ i) := fun i => i.rec rfl fun i q => by rw [pow_succ', pow_succ (s ^ r), q]; rfl
        simpa [aeval_eq_sum_range, natDegree_map_eq_of_injective zC_injective, pb_pow₂, pw] using congrArg (zC p) (congrFun e1 v)
      have := (nx p s t W).quotient_finite_of_isOpen oO
      have := (nx p s t W).finiteIndex_of_finite_quotient
      have w' : ∀ j : ℕ, 2 - tr p (u ^ j) (nx p s t W) = (nx p s t W).relIndex W * d * (2 - tr p (u ^ j) V) := fun j => by
        have i1 : ∀ g : W ⧸ (nx p s t W).subgroupOf W, g.out.1 ∈ nx p s t W ↔ g = (1 : W) := fun g => by
          conv_rhs => rw [← g.out_eq', eq_comm, QuotientGroup.eq]
          simp [Subgroup.mem_subgroupOf]
        rw [mul_assoc, ← w, ← finsum_lefschetz_conj_eq_relIndex_mul rm (h1 j) (k.pow j) (k'.pow j) n2, finsum_eq_single _ _ fun g o => z j _ g.out.2 (mt (i1 g).1 o), tr_conj_mul (h1 j).1 (k'.pow j) ((i1 _).2 rfl)]
      have d1 := mul_ne_zero (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := (nx p s t W).subgroupOf W))) d0
      refine ⟨_, d1, k', n', w', fun y o => by_contra fun ne => mul_ne_zero d1 l0 ?_⟩
      have := z 1 _ (v y o) ne
      rwa [show conj (y⁻¹ * u y) * u ^ 1 = conj y⁻¹ * u ^ 1 * (conj y⁻¹)⁻¹ from MulEquiv.ext fun _ => by simp [mul_assoc], trace_conj_of_isOpenInvariant (h1 1).1 (hasMultiplier_conj_one _).1 (k'.pow 1) (n'.ke oO (V.inv_mem o)), w', pow_one] at this
  exact ⟨a * m, P, mul_ne_zero a0 m0, p1, fun y o => Subgroup.mem_iInf.2 fun i => (main i).elim fun _ w => hu ▸ w.2.2.2.2 y o, fun i => (main i).elim fun d w => hu ▸ eo _ d w.2.1 w.2.2.2.1⟩
end ProPGrothendieck.SO.C

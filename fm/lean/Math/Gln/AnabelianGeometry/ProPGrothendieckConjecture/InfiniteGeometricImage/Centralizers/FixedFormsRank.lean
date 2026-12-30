import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsEigenvalues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem exists_poly_of_proportional_lefschetz {t : MulAut Y.Q} (ht : Continuous t) (s1 : ∀ O, IsOpenCharacteristicSubgroup O → ∃ P : ℂ_[p][X], P.Separable ∧ EqOnHomology O (aeval (pb t) P) 0) {V : Subgroup Y.Q} {a : ℕ} (a0 : a ≠ 0) (kV : IsOpenInvariant (t ^ a) V) : ∃ m ≠ 0, ∃ P : ℤ_[p][X], P.eval 1 ≠ 0 ∧
    (∀ z, IsOfFinOrder z → (P.map (zC p)).eval z ≠ 0) ∧ ∀ u, u = t ^ (a * m) → ∀ W d, IsOpenInvariant u W → (∀ j : ℕ, 2 - tr p (u ^ j) W = d * (2 - tr p (u ^ j) V)) → EqOnHomology W (aeval (pb u) (((X - 1) * P).map (zC p))) 0 ∧ ∀ f ∈ PowerFixedForms p t W, f ∘ u = f := by
  classical
  have oV := kV.1
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y oV
  let A := (zC p).mapMatrix (mx l (Subtype.val ∘ x) (t ^ a))
  obtain ⟨m, m0, hm⟩ : ∃ m ≠ 0, ∀ z ∈ A.charpoly.roots, IsOfFinOrder z → z ^ m = 1 := ⟨∏ z ∈ A.charpoly.roots.toFinset with IsOfFinOrder z, orderOf z,
    Finset.prod_ne_zero_iff.2 fun z o => (Finset.mem_filter.1 o).2.orderOf_pos.ne', fun z o w => orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 o, w⟩))⟩
  obtain ⟨u, hu⟩ : ∃ u, u = t ^ (a * m) := ⟨_, rfl⟩
  have cu : Continuous u := hu ▸ continuous_coe_pow ht _
  have uV : IsOpenInvariant u V := by rw [hu, pow_mul]; exact kV.pow m
  obtain ⟨P, e, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (mx l (Subtype.val ∘ x) u).charpoly_monic.ne_zero 1
  rw [dvd_iff_isRoot] at p1
  replace e := (Matrix.charpoly_map _ (zC p)).trans (congrArg (Polynomial.map (zC p)) e)
  have nr : ∀ z, IsOfFinOrder z → (P.map (zC p)).eval z ≠ 0 := fun z o w => by
    have : z ∈ spectrum ℂ_[p] (A ^ m) := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
      rw [← map_pow, ← B.pow (continuous_coe_pow ht a) kV, ← pow_mul, ← hu]; exact (congrArg (eval z) e).trans (by simp [w]))
    rw [spectrum.map_pow_of_pos A m0.bot_lt] at this
    obtain ⟨y, b, rfl⟩ := this
    beta_reduce at w
    rw [show y ^ m = 1 from hm y ((mem_roots A.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 b)) (o.of_pow m0), eval_one_map] at w
    exact p1 (zC_injective (w.trans (map_zero _).symm))
  have eo : ∀ W d, IsOpenInvariant u W → (∀ j : ℕ, 2 - tr p (u ^ j) W = d * (2 - tr p (u ^ j) V)) → EqOnHomology W (aeval (pb u) (((X - 1) * P).map (zC p))) 0 := fun W d k w => by
    obtain ⟨_, x', l', -, B'⟩ := exists_surface_generators_dual_basis Y k.1
    obtain ⟨S, b, c⟩ := exists_separable_annihilator_pb_pow ht s1 (mul_ne_zero a0 m0) (hu ▸ k)
    refine (Eo_aeval_pb_iff_aeval_matrix B' cu k _).2 (t2_lin (B := (zC p).mapMatrix (mx l (Subtype.val ∘ x) u)) (d := d) (fun j => ?_) b ((Eo_aeval_pb_iff_aeval_matrix B' cu k _).1 (hu ▸ c)) (c := rootMultiplicity 1 (mx l (Subtype.val ∘ x) u).charpoly + 1) (e.dvd.trans ?_) (by simp))
    · have := w j
      rwa [B'.tr (continuous_coe_pow cu j) (k.pow j), B.tr (continuous_coe_pow cu j) (uV.pow j), B'.pow cu k, B.pow cu uV, AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow, map_pow] at this
    · rw [← Polynomial.map_pow, mul_pow]
      exact Polynomial.map_dvd _ (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (dvd_pow_self P (Nat.succ_ne_zero _)))
  refine ⟨m, m0, P, p1, nr, fun _ o W d => (hu.trans o.symm) ▸ fun k w => ⟨eo W d k w, ?_⟩⟩
  exact fun f ⟨b, r, r0, c⟩ => _root_.funext fun y => zC_injective (sub_eq_zero.1 (t2_ev (T := pb u) (v := (pb u - 1) (zC p ∘ f)) (by
        have := eo W d k w _ (isForm_padicComplex_comp b)
        rwa [mul_comm, Polynomial.map_mul, map_mul, show aeval (pb u) ((X - 1 : ℤ_[p][X]).map (zC p)) = pb u - 1 by simp] at this) nr r0 (LinearMap.proj y) fun j => by
        have g : f ∘ ⇑((u ^ r) ^ j) = f := comp_pow_eq_of_comp_eq (by rw [hu, pow_right_comm]; exact comp_pow_eq_of_comp_eq c _) j
        rw [pb_pow₂, pb_pow₂]
        exact congrArg₂ (zC p · - zC p ·) ((congrArg f (DFunLike.congr_fun (((Commute.refl u).pow_right r).pow_right j).eq y)).trans (congrFun g _)) (congrFun g y)))
variable {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} {W : Subgroup Y.Q} {t u : MulAut Y.Q} {P : ℤ_[p][X]} {n : ℕ}
theorem Ho_and_fixed_of_polynomial_sum (c : Continuous u) (k : IsOpenInvariant u W) (h : EqOnHomology W (aeval (pb u) (((X - 1) * P).map (zC p))) 0) {m : Y.Q → ℤ_[p]} (a : IsZeroExtendedHom W m) {μ} (e : μ = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • m ∘ ⇑(u ^ i)) : IsZeroExtendedHom W μ ∧ μ ∘ u = μ :=
  ⟨e ▸ Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_comp_of_isOpenInvariant a (continuous_coe_pow c i) (k.pow i)))),
    _root_.funext fun w => zC_injective (by simpa [e, mul_sub, sub_eq_zero, aeval_eq_sum_range (p := P.map _), natDegree_map_eq_of_injective zC_injective, pb_pow₂] using congrFun (h _ (isForm_padicComplex_comp a)) w)⟩
theorem sum_coeff_trace_eq_eval_one_mul_rank (B : IsDualBasisOfForms W l x) (n0 : n ≠ 0) (hu : u = t ^ n) (c : Continuous u) (k : IsOpenInvariant u W) (h : EqOnHomology W (aeval (pb u) (((X - 1) * P).map (zC p))) 0) (f : ∀ f ∈ PowerFixedForms p t W, f ∘ u = f) :
    ∑ i ∈ Finset.range (P.natDegree + 1), zC p (P.coeff i) * tr p (u ^ i) W = zC p (P.eval 1) * fx p t W := by
  let φ := (LinearMap.funLeft ℤ_[p] ℤ_[p] x).domRestrict (Submodule.span _ (PowerFixedForms p t W))
  have i : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun v u => Subtype.ext (_root_.funext fun y => (B.z (mem_powerFixedForms_of_mem_span v.2).1 y).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun u i)))
  have := Module.Finite.of_injective φ i
  let ψ : (I → ℤ_[p]) →ₗ[ℤ_[p]] Submodule.span ℤ_[p] (PowerFixedForms p t W) := Fintype.linearCombination _ fun j => ⟨_, Submodule.subset_span ⟨(Ho_and_fixed_of_polynomial_sum c k h (B.1 j).1 rfl).1, n, n0, hu ▸ (Ho_and_fixed_of_polynomial_sum c k h (B.1 j).1 rfl).2⟩⟩
  have e : ψ ∘ₗ φ = P.eval 1 • .id := LinearMap.ext fun v => Subtype.ext (_root_.funext fun y => by
    simp only [ψ, φ, eval_eq_sum_range, one_pow, mul_one, LinearMap.comp_apply, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, LinearMap.smul_apply]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Eq.trans ?_ (congrArg _ ((B.z (mem_powerFixedForms_of_mem_span v.2).1 _).symm.trans (congrFun (comp_pow_eq_of_comp_eq (f _ (mem_powerFixedForms_of_mem_span v.2)) j) y))))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans (congrArg _ (mul_comm _ _)))
  have := LinearMap.trace_comp_comm' φ ψ
  rw [e, map_smul, LinearMap.trace_id, LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _)] at this
  rw [fx, ← map_natCast (zC p), ← map_mul, ← smul_eq_mul, this, Finset.sum_congr rfl fun j _ => by rw [B.tr (continuous_coe_pow c j) (k.pow j), ← map_mul], ← map_sum]
  simp only [Matrix.trace, Finset.mul_sum]
  exact congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => by simp [φ, ψ, mx]))
theorem fixedRankIndexFormula_of_commutingPairUniform (s1 : S1) (uu : CommutingPairUniform) : FixedRankIndexFormula := by
  intro p hp Y s t q hs hq ht cm ps pt
  classical
  replace s1 := s1 p Y s t q hs hq ht cm ps pt
  have kT : ∀ k : MulAut Y.Q, IsOpenInvariant k ⊤ := fun _ => ⟨isOpen_univ, by simp⟩
  obtain ⟨l, B⟩ := exists_dual_basis_of_isProPSurfaceGroup Y (U := ⊤) isOpen_univ (x := fun i => ⟨Sum.elim Y.a Y.b i, trivial⟩) ⟨Y.sf.1, (isProPSurfaceGroup_surfaceSystem_top Y.sf).2.1, fun G _ _ o α β r => by simpa [funext_iff] using (isProPSurfaceGroup_surfaceSystem_top Y.sf).2.2 G o α β r⟩
  have a : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → fx p t V + 2 * V.index = V.index * fx p t ⊤ + 2 := fun V o => by
    obtain ⟨O, c, le⟩ := exists_Cr_subset_of_isOpen Y o V.one_mem
    obtain ⟨j, u, v⟩ := ((uu p Y s t q hs hq ht cm ps pt V o).and (eventually_pPow_trivial_mod c pt)).exists
    have j0 := pow_ne_zero j hp.1.ne_zero
    obtain ⟨m, m0, P, p1, -, h⟩ := exists_poly_of_proportional_lefschetz ht.1 s1 j0 (kT _)
    have k : IsOpenInvariant (t ^ (p ^ j * m)) V := ⟨o, fun y => by rw [← mul_inv_cancel_left y ((t ^ _) y), V.mul_mem_cancel_right (le (v m y))]⟩
    replace u : ∀ i : ℕ, 2 - tr p ((t ^ (p ^ j * m)) ^ i) V = V.index * (2 - tr p ((t ^ (p ^ j * m)) ^ i) ⊤) := fun i => by rw [← pow_mul, mul_assoc]; exact u _
    obtain ⟨_, _, _, -, B'⟩ := exists_surface_generators_dual_basis Y o
    have e := sum_coeff_trace_eq_eval_one_mul_rank B' (mul_ne_zero j0 m0) rfl (continuous_coe_pow ht.1 _) k (h _ rfl V _ k u).1 (h _ rfl V _ k u).2
    have e' := (h _ rfl ⊤ 1 (kT _) (by simp)).elim (sum_coeff_trace_eq_eval_one_mul_rank B (mul_ne_zero j0 m0) rfl (continuous_coe_pow ht.1 _) (kT _))
    refine Nat.cast_injective (R := ℂ_[p]) (mul_left_cancel₀ ((map_ne_zero_iff _ zC_injective).2 p1) ?_)
    push_cast
    rw [mul_add, mul_add, mul_left_comm _ (V.index : ℂ_[p]), ← e, ← e', eval_eq_sum_range]
    simp only [map_sum, one_pow, mul_one, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination -zC p (P.coeff i) * u i
  obtain ⟨r, hr⟩ : Even (fx p t ⊤) := by
    obtain ⟨m, m0, P, p1, -, h⟩ := exists_poly_of_proportional_lefschetz ht.1 s1 one_ne_zero (kT _)
    obtain ⟨e, f⟩ := h _ rfl ⊤ 1 (kT _) (by simp)
    let ω : LinearMap.BilinForm ℤ_[p] (Y.Q → ℤ_[p]) := ∑ i, ((LinearMap.mul _ _).compl₁₂ (.proj (Y.a i)) (.proj (Y.b i)) - (LinearMap.mul _ _).compl₁₂ (.proj (Y.b i)) (.proj (Y.a i)))
    have w : ∀ l m, ω l m = ∑ i, (l (Y.a i) * m (Y.b i) - l (Y.b i) * m (Y.a i)) := fun l m => by simp [ω, LinearMap.sum_apply]
    have iv : ∀ (i : ℕ) l m, IsZeroExtendedHom ⊤ l → IsZeroExtendedHom ⊤ m → ω (l ∘ ⇑(t ^ i)) (m ∘ ⇑(t ^ i)) = ω l m := fun i l m a b => by
      rw [w, w]
      exact ((hasMultiplier_pow ht i).2 (.mk' (fun y => .ofAdd (l y)) fun y z => a.2.2 y trivial z trivial) (.mk' (fun y => .ofAdd (m y)) fun y z => b.2.2 y trivial z trivial) a.1 b.1).trans (by rw [one_pow, Units.val_one, one_mul]; rfl)
    have z : ∀ v : Y.Q → ℤ_[p], IsZeroExtendedHom ⊤ v → (∀ i, v (Sum.elim Y.a Y.b i) = 0) → v = 0 := fun v o u => _root_.funext fun y => (B.z o y).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (u i))
    have := Module.Finite.of_injective _ ((injective_iff_map_eq_zero ((LinearMap.funLeft ℤ_[p] ℤ_[p] (Sum.elim Y.a Y.b)).domRestrict (Submodule.span _ (PowerFixedForms p t ⊤)))).2 fun v u => Subtype.ext (z _ (mem_powerFixedForms_of_mem_span v.2).1 (congrFun u)))
    let β := Module.finBasis ℤ_[p] (Submodule.span ℤ_[p] (PowerFixedForms p t ⊤))
    let G := Matrix.of fun i j => ω (β i) (β j)
    by_contra o
    rw [fx] at o
    have d := Matrix.det_neg G
    rw [show -G = G.transpose from Matrix.ext fun i j => by simp [G, w, mul_comm], Matrix.det_transpose, Fintype.card_fin, (Nat.not_even_iff_odd.1 o).neg_one_pow, neg_one_mul, CharZero.eq_neg_self_iff] at d
    obtain ⟨c, c0, d⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d
    obtain ⟨v, rfl⟩ := β.equivFun.surjective c
    have k : ω v ∘ₗ Submodule.subtype _ = 0 := β.ext fun j => by
      conv_lhs => rw [← β.sum_repr v]
      simp only [LinearMap.comp_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact congrFun d j
    have k' : ∀ j, ω v (l j) = 0 := fun j => (mul_eq_zero.1 (Eq.trans (by
      simp only [eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul, LinearMap.comp_apply, Submodule.subtype_apply, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [← iv (1 * m * i) _ _ (mem_powerFixedForms_of_mem_span v.2).1 (B.1 j).1, pow_mul, comp_pow_eq_of_comp_eq (f _ (mem_powerFixedForms_of_mem_span v.2))]) (LinearMap.congr_fun k ⟨_, Submodule.subset_span ((Ho_and_fixed_of_polynomial_sum (continuous_coe_pow ht.1 _) (kT _) e (B.1 j).1 rfl).imp_right fun o => ⟨_, mul_ne_zero one_ne_zero m0, o⟩)⟩))).resolve_left p1
    have b1 : ∀ i j, l i (Y.a j) = _ := fun i j => (B.1 i).2.2 (.inl j)
    have b2 : ∀ i j, l i (Y.b j) = _ := fun i j => (B.1 i).2.2 (.inr j)
    exact c0 (by rw [show v = 0 from Subtype.ext (z _ (mem_powerFixedForms_of_mem_span v.2).1 (Sum.rec (fun i => by simpa [w, b1, b2] using k' (.inr i)) fun i => by simpa [w, b1, b2] using k' (.inl i))), map_zero])
  obtain ⟨O, c, le⟩ := exists_Cr_subset_of_isOpen Y (isOpen_compl_singleton (x := Y.a ⟨0, zero_lt_two.trans_le Y.sf.1⟩)) fun o => one_ne_zero ((((B.1 (.inl _)).2.2 _).trans (if_pos rfl)).symm.trans ((congrArg _ o.symm).trans (by simpa using (B.1 _).1.2.2 1 trivial 1 trivial)))
  have := O.quotient_finite_of_isOpen c.1
  have i : 1 < O.index := Subgroup.one_lt_index_of_ne_top fun o => le (o.ge trivial) rfl
  rw [hr] at a
  obtain _ | r := r
  · have := a O c.1
    omega
  exact ⟨r, fun V o => by nlinarith [a V o]⟩
end ProPGrothendieck.SO.C

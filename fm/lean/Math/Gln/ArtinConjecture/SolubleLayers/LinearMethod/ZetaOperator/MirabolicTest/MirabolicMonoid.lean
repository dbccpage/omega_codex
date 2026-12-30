import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.LocalHeckeOperators
noncomputable section
namespace ArtinSoluble.L.Op.MirabolicTest
open Classical NumberField Matrix ZetaEulerProduct
variable {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {N c j : ℕ} {g k t : GL (Fin N) (w.adicCompletion K)}
  {x y : Matrix (Fin N) (Fin N) (w.adicCompletion K)} {ϖ : (w.adicCompletion K)ˣ} {l l' l'' : Fin N → w.adicCompletion K}

variable (w c) in
def rad : ℝ := (SymplecticTransfer.qv w)⁻¹ ^ c

theorem rad_pos : 0 < rad w c := pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) _

variable (c l l') in
def IsCongruentModRadius : Prop := ∀ i, ‖(l - l') i‖ ≤ rad w c

theorem norm_vecMul_le_of_integral₃ {r : ℝ} (a : ∀ i, ‖l i‖ ≤ r) (h : IsIntegralLocalMatrix₄ x) (i) : ‖(l ᵥ* x) i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (a i)) fun j _ => (norm_mul_le_of_le (a j) (h j i)).trans (mul_one _).le

theorem add_le {a b : w.adicCompletion K} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem sub_le {a b : w.adicCompletion K} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact add_le h (by rwa [norm_neg])

theorem sub_lt {a b : w.adicCompletion K} {r : ℝ} (h : ‖a‖ < r) (k : ‖b‖ < r) : ‖a - b‖ < r := (sub_le le_sup_left le_sup_right).trans_lt (max_lt h k)

theorem IsCongruentModRadius.refl : IsCongruentModRadius c l l := fun _ => by simp [rad_pos.le]
theorem IsCongruentModRadius.symm (h : IsCongruentModRadius c l l') : IsCongruentModRadius c l' l := fun i => (norm_sub_rev _ _).trans_le (h i)
theorem IsCongruentModRadius.trans (h : IsCongruentModRadius c l l') (k : IsCongruentModRadius c l' l'') : IsCongruentModRadius c l l'' := fun i => by simpa using add_le (h i) (k i)
theorem IsCongruentModRadius.mul (h : IsCongruentModRadius c l l') (k : IsIntegralLocalMatrix₄ x) : IsCongruentModRadius c (l ᵥ* x) (l' ᵥ* x) := by rw [IsCongruentModRadius, ← sub_vecMul]; exact norm_vecMul_le_of_integral₃ h k

theorem integralMatrix_mul (a : IsIntegralLocalMatrix₄ x) (b : IsIntegralLocalMatrix₄ y) : IsIntegralLocalMatrix₄ (x * y) := fun i => norm_vecMul_le_of_integral₃ (a i) b
theorem integral_of_mem_KO (h : k ∈ RamanujanSelberg.KO w N) : IsIntegralLocalMatrix₄ k.val := (mem_KO_iff_isIntegralLocalMatrix.1 h).1
theorem mem_maximalCompact_iff_integral_and_norm_det : k ∈ RamanujanSelberg.KO w N ↔ IsIntegralLocalMatrix₄ k.val ∧ ‖k.val.det‖ = 1 := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.mem_integralGL_iff_norm_det

variable (w N c) in
def mir : Submonoid (Matrix (Fin N) (Fin N) (w.adicCompletion K)) where
  carrier := {x | IsIntegralLocalMatrix₄ x ∧ IsCongruentModRadius c (1 ᵥ* x) 1}
  one_mem' := ⟨integral_of_mem_KO (k := 1) (one_mem _), by rw [vecMul_one]; exact .refl⟩
  mul_mem' a b := ⟨integralMatrix_mul a.1 b.1, by rw [← vecMul_vecMul]; exact (a.2.mul b.1).trans b.2⟩

variable (w N c) in
def K1 : Subgroup (GL (Fin N) (w.adicCompletion K)) := (mir w N c).units

theorem mem_mirabolic_zero_iff_integral : x ∈ mir w N 0 ↔ IsIntegralLocalMatrix₄ x := and_iff_left_of_imp fun h i => by
  rw [rad, pow_zero]; exact sub_le (norm_vecMul_le_of_integral₃ (l := 1) (by simp) h i) (by simp)

theorem inv_mul_mem_mirabolic_iff (h : g.val ∈ mir w N c) : g⁻¹.val * x ∈ mir w N c ↔ x ∈ mir w N c ∧ IsIntegralLocalMatrix₄ (g⁻¹.val * x) :=
  ⟨fun k => ⟨g.mul_inv_cancel_left x ▸ mul_mem h k, k.1⟩, fun k => ⟨k.2, (h.2.mul k.2).symm.trans (by
    rw [vecMul_vecMul, g.mul_inv_cancel_left]; exact k.1.2)⟩⟩

theorem mem_K1 : k ∈ K1 w N c ↔ k.val ∈ mir w N c ∧ k ∈ RamanujanSelberg.KO w N := (Submonoid.mem_units_iff _ _).trans <| and_congr_right fun h => by
  rw [← mul_one k⁻¹.val, inv_mul_mem_mirabolic_iff h, mul_one, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  exact ⟨fun a => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h.1, a.2⟩, fun a => ⟨one_mem _, (SymplecticTransfer.mem_integralGLSubgroup.1 a).2⟩⟩

theorem K1_le : K1 w N c ≤ RamanujanSelberg.KO w N := fun _ h => (mem_K1.1 h).2

theorem K1_zero : K1 w N 0 = RamanujanSelberg.KO w N := K1_le.antisymm fun _ h => mem_K1.2 ⟨mem_mirabolic_zero_iff_integral.2 (integral_of_mem_KO h), h⟩

theorem mul_mul_mem_mirabolic_iff (a : g ∈ K1 w N c) (b : k ∈ K1 w N c) : g.val * x * k.val ∈ mir w N c ↔ x ∈ mir w N c := by
  rw [K1, Submonoid.mem_units_iff] at a b
  exact ⟨fun h => by simpa only [Units.mul_inv_cancel_right, Units.inv_mul_cancel_left] using mul_mem a.2 (mul_mem h b.2), fun h => mul_mem (mul_mem a.1 h) b.1⟩

theorem isClopen_mirabolicMonoid : IsClopen (mir w N c : Set (Matrix (Fin N) (Fin N) (w.adicCompletion K))) := by
  have b {r : ℝ} (h : 0 < r) : IsClopen {a : w.adicCompletion K | ‖a‖ ≤ r} := by
    simpa only [Metric.closedBall, dist_zero_right] using IsUltrametricDist.isClopen_closedBall (0 : w.adicCompletion K) h.ne'
  show IsClopen {x | IsIntegralLocalMatrix₄ x ∧ _}
  simp only [IsIntegralLocalMatrix₄, IsCongruentModRadius, Set.setOf_and, Set.setOf_forall]
  exact (isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j => (b one_pos).preimage (continuous_id.matrix_elem i j)).inter
    (isClopen_iInter_of_finite fun i => (b rad_pos).preimage ((continuous_apply i).comp ((continuous_const.matrix_vecMul continuous_id).sub continuous_const)))

theorem isOpen_K1 : IsOpen (K1 w N c : Set (GL (Fin N) (w.adicCompletion K))) := Submonoid.isOpen_units isClopen_mirabolicMonoid.2

theorem isCompact_K1 : IsCompact (K1 w N c : Set (GL (Fin N) (w.adicCompletion K))) :=
  SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_K1) (K1_le.trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL.le)

theorem exists_row (h : ∀ i, ‖l i‖ ≤ 1) {i} (u : ‖l i‖ = 1) : ∃ k ∈ RamanujanSelberg.KO w N, 1 ᵥ* k⁻¹.val = l := by
  have d : (1 + vecMulVec (Pi.single i 1) (l - 1)).det = l i := by rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero _ (d.trans_ne (norm_ne_zero_iff.1 (u.trans_ne one_ne_zero))))⁻¹,
    inv_mem (mem_maximalCompact_iff_integral_and_norm_det.2 ⟨fun a b => add_le (integral_of_mem_KO (k := 1) (one_mem _) a b) ?_, (congrArg norm d).trans u⟩), ?_⟩
  · rw [vecMulVec_apply, Pi.single_apply]; split_ifs
    exacts [by rw [one_mul]; exact sub_le (h b) (by simp), by simp]
  · show 1 ᵥ* (1 + _) = _
    simp [vecMul_add, vecMul_vecMulVec]

variable (w N c) in
def mirabolicGL : Set (GL (Fin N) (w.adicCompletion K)) := {g | g.val ∈ mir w N c}

variable (c t) in
def reps : Finset (GL (Fin N) (w.adicCompletion K)) :=
  {y ∈ orb t | y ∈ QuotientGroup.mk '' mirabolicGL w N c}.image (Function.invFunOn QuotientGroup.mk (mirabolicGL w N c))

theorem of_mem_reps (h : g ∈ reps c t) : g.val ∈ mir w N c ∧ dg g = dg t := by
  obtain ⟨y, m, e⟩ := Finset.mem_image.1 h
  rw [Finset.mem_filter] at m
  have := Function.invFunOn_pos m.2
  rw [e] at this
  obtain ⟨b, k⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) g
  exact ⟨this.1, by rw [← dg_out_eq_of_mem_orb m.1, ← this.2, k, detOrder_mul₂, (mem_KO_iff_isIntegralLocalMatrix.1 b.2).2, add_zero]⟩

variable {M : Type} [AddCommMonoid M] {f : GL (Fin N) (w.adicCompletion K) → M}

variable (c f) in
def lift (y : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N) : M :=
  if y ∈ QuotientGroup.mk '' mirabolicGL w N c then f (Function.invFunOn QuotientGroup.mk (mirabolicGL w N c) y) else 0

theorem sum_reps : ∑ g ∈ reps c t, f g = ∑ y ∈ orb t, lift c f y := by
  rw [reps, Finset.sum_image ((Function.invFunOn_injOn_image _ _).mono fun _ h => (Finset.mem_filter.1 h).2), Finset.sum_filter]; rfl

theorem lift_zero (h : ∀ k ∈ RamanujanSelberg.KO w N, (g * k).val ∈ mir w N c → f (g * k) = 0) : lift c f g = 0 := ite_eq_right_iff.2 fun m => by
  have := h _ (QuotientGroup.eq.1 (Function.invFunOn_eq m).symm)
  rw [mul_inv_cancel_left] at this; exact this (Function.invFunOn_mem m)

theorem lift_mk (inv : ∀ g, ∀ k ∈ K1 w N c, f (g * k) = f g) (h : g.val ∈ mir w N c) : lift c f g = f g := by
  have m : (g : _ ⧸ RamanujanSelberg.KO w N) ∈ QuotientGroup.mk '' mirabolicGL w N c := ⟨g, h, rfl⟩
  have k := QuotientGroup.eq.1 (Function.invFunOn_eq m).symm
  have l := Function.invFunOn_mem m
  rw [lift, if_pos m]
  generalize Function.invFunOn QuotientGroup.mk (mirabolicGL w N c) (g : _ ⧸ RamanujanSelberg.KO w N) = a at k l
  rw [← inv g (g⁻¹ * a) (mem_K1.2 ⟨(inv_mul_mem_mirabolic_iff (x := a.val) h).2 ⟨l, integral_of_mem_KO (k := g⁻¹ * a) k⟩, k⟩), mul_inv_cancel_left]

theorem sum_orb (h : k ∈ RamanujanSelberg.KO w N) (f : _ → M) : ∑ y ∈ orb t, f (k • y) = ∑ y ∈ orb t, f y :=
  Finset.sum_equiv (MulAction.toPerm (⟨k, h⟩ : RamanujanSelberg.KO w N)) (fun y => by
    simp only [← Finset.mem_coe, ← coe_orb, ← MulAction.orbit_eq_iff, MulAction.toPerm_apply, MulAction.orbit_smul]) fun _ _ => rfl

theorem sum_reps_mul (inv : ∀ g, ∀ k ∈ K1 w N c, f (g * k) = f g) (h : k ∈ K1 w N c) : ∑ g ∈ reps c t, f (k * g) = ∑ g ∈ reps c t, f g := by
  rw [sum_reps, sum_reps, ← sum_orb (K1_le h) (lift c f)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases m : y ∈ QuotientGroup.mk '' mirabolicGL w N c
  · obtain ⟨g, m, rfl⟩ := m
    exact (lift_mk (fun a b m => by rw [← mul_assoc, inv _ b m]) m).trans (lift_mk (g := k * g) inv ((mir w N c).mul_mem h.1 m)).symm
  · rw [lift, lift, if_neg m, if_neg fun ⟨g, a, b⟩ => m ⟨k⁻¹ * g, (mir w N c).mul_mem h.2 a, inv_smul_eq_iff.2 b⟩]

theorem integral_dia_of_uniformizer (h : RamanujanSelberg.Unif w ϖ) : IsIntegralLocalMatrix₄ (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _).val := fun a b => by
  simp only [RamanujanSelberg.blockScalarDiagonal, diagonal_apply]; split_ifs
  exacts [Valued.toNormedField.norm_le_one_iff.2 (h.le.trans (by decide)), by simp, by simp]

theorem integral_out_of_mem_orb (ht : IsIntegralLocalMatrix₄ t.val) {y} (m : y ∈ orb t) : IsIntegralLocalMatrix₄ y.out.val := by
  obtain ⟨a, rfl⟩ := mem_orb.1 m
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (a.1 * t)
  rw [e]; exact (integral_mul_mul_iff_of_mem_KO a.2 b.2).2 ht

theorem sum_reps_zero (inv : ∀ g, ∀ k ∈ RamanujanSelberg.KO w N, f (g * k) = f g) (ht : IsIntegralLocalMatrix₄ t.val) : ∑ g ∈ reps 0 t, f g = ∑ y ∈ orb t, f y.out :=
  sum_reps.trans (Finset.sum_congr rfl fun y m => by rw [← lift_mk (c := 0) (f := f) (by rwa [K1_zero]) (mem_mirabolic_zero_iff_integral.2 (integral_out_of_mem_orb ht m)), QuotientGroup.out_eq'])

theorem count_reps [NeZero N] (ht : IsIntegralLocalMatrix₄ t.val) : (∑ g ∈ reps c t, if g⁻¹.val * x ∈ mir w N c then 1 else 0) = if x ∈ mir w N c then cnt t x else 0 := by
  rw [Finset.sum_congr rfl fun g m => if_congr (inv_mul_mem_mirabolic_iff (of_mem_reps m).1) rfl rfl]
  split_ifs with h
  swap; · simp only [h, false_and, if_false, Finset.sum_const_zero]
  simp only [h, true_and]
  rw [sum_reps, cnt_eq]
  refine Finset.sum_congr rfl fun y m => ?_
  replace m := integral_out_of_mem_orb ht m
  conv_lhs => rw [← QuotientGroup.out_eq' y]
  generalize y.out = g at m
  have inv (g k) (m : k ∈ RamanujanSelberg.KO w N) : IsIntegralLocalMatrix₄ ((g * k)⁻¹.val * x) ↔ IsIntegralLocalMatrix₄ (g⁻¹.val * x) := by
    rw [← integral_mul_mul_iff_of_mem_KO (x := g⁻¹.val * x) (inv_mem m) (one_mem _), _root_.mul_inv_rev, Units.val_mul, Units.val_one, mul_one, mul_assoc]
  split_ifs with z
  swap; · exact lift_zero fun k m _ => if_neg (mt (inv g k m).1 z)
  obtain ⟨k, a, b⟩ : ∃ k ∈ RamanujanSelberg.KO w N, (g * k).val ∈ mir w N c := by
    obtain rfl | c0 := eq_or_ne c 0
    · exact ⟨1, one_mem _, by rwa [mul_one, mem_mirabolic_zero_iff_integral]⟩
    have le := norm_vecMul_le_of_integral₃ (l := 1) (r := 1) (by simp) m
    obtain ⟨i, u⟩ : ∃ i, ‖(1 ᵥ* g.val) i‖ = 1 := by
      by_contra! n
      have := (SymplecticTransfer.norm_lt_one_iff _).2 (norm_vecMul_le_of_integral₃ (fun i => (SymplecticTransfer.norm_lt_one_iff _).1 ((le i).lt_of_ne (n i))) z 0)
      rw [vecMul_vecMul, g.mul_inv_cancel_left] at this
      simpa using sub_lt this ((h.2 0).trans_lt (pow_lt_one₀ (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).le (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)) c0))
    obtain ⟨k, a, e⟩ := exists_row le u
    exact ⟨k, a, integralMatrix_mul m (integral_of_mem_KO a), by rw [Units.val_mul, ← vecMul_vecMul, ← e, vecMul_vecMul, k.inv_mul, vecMul_one]; exact .refl⟩
  rw [← QuotientGroup.mk_mul_of_mem g a, lift_mk (fun g k m => by simp only [inv g k (K1_le m)]) b, if_pos ((inv g k a).2 z)]

end ArtinSoluble.L.Op.MirabolicTest

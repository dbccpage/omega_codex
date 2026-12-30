import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {k : MulAut Y.Q} {I : Type} [Fintype I] [DecidableEq I]
theorem commute_sub_one_geom_sum {R : Type} [Ring R] (A : R) (n : ℕ) : Commute (A - 1) (∑ i ∈ Finset.range n, A ^ i) := .sum_right _ _ _ fun i _ => ((Commute.refl A).pow_right i).sub_left (.one_left _)
theorem isNilpotent_pow_sub_one_of_sub_one {R : Type} [Ring R] {A : R} (h : IsNilpotent (A - 1)) (n : ℕ) : IsNilpotent (A ^ n - 1) := mul_geom_sum A n ▸ (commute_sub_one_geom_sum A n).isNilpotent_mul_right h
theorem prime_pow_suffices_near_one {A : Matrix I I ℤ_[p]} (a : (PadicInt.toZMod (p := p)).mapMatrix A = 1) {n : ℕ} (n0 : n ≠ 0) (h : IsNilpotent (A ^ n - 1)) : ∃ j : ℕ, IsNilpotent (A ^ p ^ j - 1) := by
  obtain ⟨j, m, pm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
  rw [pow_mul, ← mul_geom_sum, IsUnit.isNilpotent_mul_unit_of_commute_iff _ (commute_sub_one_geom_sum _ m)] at h
  · exact ⟨j, h⟩
  refine (Matrix.isUnit_iff_isUnit_det _).2 (by_contra fun o => ?_)
  have := PadicInt.ker_toZMod.ge o
  rw [RingHom.mem_ker, RingHom.map_det, map_sum] at this
  simp only [map_pow, a, one_pow, Finset.sum_const, Finset.card_range] at this
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pm ((ZMod.natCast_eq_zero_iff _ _).1 (pow_eq_zero_iff'.1 this).1)
theorem exists_lg_iff_isNilpotent_mx_sub_one {l : I → Y.Q → ℤ_[p]} {x} (b : IsDualBasisOfForms O l x) (o : IsOpenCharacteristicSubgroup O) (c : Continuous k) : (∃ N, IsUnipotentLogarithm O k N) ↔ IsNilpotent (mx l x k - 1) := by
  rw [← IsNilpotent.map_iff (f := (zC p).mapMatrix) (Matrix.map_injective zC_injective), map_sub, map_one]
  have := fun m : ℕ => Eo_aeval_pb_iff_aeval_matrix b c (Ke_of_Cr o c) ((X - 1) ^ m)
  simp only [map_pow, map_sub, aeval_X, map_one] at this
  exact ⟨fun ⟨_, m, h, _⟩ => ⟨m, (this m).1 h⟩, fun ⟨m, h⟩ => ⟨_, m, (this m).2 h, rfl⟩⟩
theorem exists_conj_mul_pow_eq_conj_mul {Q : Type} [Group Q] (O : Subgroup Q) [O.Normal] (w : MulAut Q) (q : Q) (n : ℕ) : ∃ r : Q, (conj q * w) ^ n = conj r * w ^ n ∧ ((∀ y, y⁻¹ * w y ∈ O) → (r : Q ⧸ O) = (q : Q ⧸ O) ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨r, a, b⟩ := ih
    refine ⟨q * w r, by rw [pow_succ', a, pow_succ']; ext; simp [mul_assoc], fun h => ?_⟩
    rw [QuotientGroup.mk_mul, ← QuotientGroup.eq.2 (h r), b h, pow_succ']
theorem auxiliary_proposition_of : VirtuallyUnipotentPower := by
  classical
  intro p _ Y k c vu
  obtain ⟨N, -, cr, h⟩ := exists_lefschetz_ne_zero_near_one (Y := Y) (U := ⊤) isOpen_univ
  have := normal_of_Cr cr
  obtain ⟨n, n0, t, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cr c)
  have pk := (h (k ^ n) (continuous_coe_pow c n) t).1
  have : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨g q, by ext; simp⟩⟩
  refine ⟨n, n0, fun u m O o => ?_⟩
  rw [sup_comm, Subgroup.mem_sup_of_normal_left] at m
  obtain ⟨_, ⟨q, rfl⟩, w, m, rfl⟩ := m
  have le : Subgroup.zpowers (k ^ n) ≤ Subgroup.zpowers k := Subgroup.zpowers_le.2 (pow_mem (Subgroup.mem_zpowers k) n)
  obtain ⟨d, d0, g⟩ := vu w (le m) O o
  have pw : IsFrattiniTrivial p w := by
    obtain ⟨z, rfl⟩ := m
    obtain ⟨z, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa using pk.pow z
    have := pk.pow z
    simp only [zpow_neg, zpow_natCast]
    exact ⟨continuous_inv_mulAut_of_t2 this.1, fun f a => funext fun y => (congrFun (this.2 f a) _).symm.trans (congrArg f (MulAut.apply_inv_self _ _ y))⟩
  have pu := Pp_conj_mul q pw
  obtain ⟨_, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o.1
  have := normal_of_Cr o
  have := O.quotient_finite_of_isOpen o.1
  obtain ⟨a, a0, s, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr o pw.1)
  obtain ⟨r, e, -⟩ := exists_conj_mul_pow_eq_conj_mul O w q a
  obtain ⟨r', e', f⟩ := exists_conj_mul_pow_eq_conj_mul O (w ^ a) r (Nat.card (Y.Q ⧸ O) * d)
  have r1 : r' ∈ O := (QuotientGroup.eq_one_iff _).1 (by rw [f s, pow_mul, pow_card_eq_one', one_pow])
  have ni := isNilpotent_pow_sub_one_of_sub_one ((exists_lg_iff_isNilpotent_mx_sub_one b o (continuous_coe_pow pw.1 d)).1 g) (a * Nat.card (Y.Q ⧸ O))
  have mi : ∀ t, mx l (Subtype.val ∘ x) t = mx l (Subtype.val ∘ x) (conj r' * t) := fun t => Matrix.ext fun i j => (congrFun (form_comp_conj (b.1 i).1 r1) (t (x j))).symm
  rw [← b.pow (continuous_coe_pow pw.1 d) (Ke_of_Cr o (continuous_coe_pow pw.1 d)), ← pow_mul, mul_comm d, mul_assoc, pow_mul, mi,
    ← e', ← e, ← pow_mul, b.pow pu.1 (Ke_of_Cr o pu.1)] at ni
  generalize conj q * w = u at pu ni ⊢
  obtain ⟨M, cm, hM⟩ := exists_Cr_subset_of_isOpen Y (o.1.inter (isOpen_iInter_of_finite fun i => isOpen_lt (b.1 i).1.1.norm (continuous_const (y := (1 : ℝ)))))
    ⟨O.one_mem, Set.mem_iInter.2 fun i => show ‖l i 1‖ < 1 by rw [show l i 1 = 0 by simpa using (b.1 i).1.2.2 1 O.one_mem 1 O.one_mem]; simp⟩
  have := normal_of_Cr cm
  obtain ⟨_, -, v, v'⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cm pu.1)
  obtain ⟨i, rfl⟩ := v' (proP_surfaceGroup Y) pu
  obtain ⟨j, z⟩ := prime_pow_suffices_near_one (A := mx l (Subtype.val ∘ x) u ^ p ^ i) (by
    rw [← b.pow pu.1 (Ke_of_Cr o pu.1), ← map_one (PadicInt.toZMod (p := p)).mapMatrix, ← b.one]
    refine Matrix.ext fun s t => show PadicInt.toZMod (l s ((u ^ p ^ i) (x t))) = PadicInt.toZMod (l s (x t)) from ?_
    rw [← mul_inv_cancel_left (x t).1 ((u ^ p ^ i) _), (b.1 s).1.2.2 _ (x t).2 _ (hM (v _)).1, map_add, add_eq_left]
    exact PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (Set.mem_iInter.1 (hM (v _)).2 s))) (mul_ne_zero a0 (mul_ne_zero (Nat.card_pos (α := Y.Q ⧸ O)).ne' d0)) (by
    rw [← pow_mul, mul_comm, pow_mul]
    exact isNilpotent_pow_sub_one_of_sub_one ni _)
  rw [← pow_mul, ← pow_add, ← b.pow pu.1 (Ke_of_Cr o pu.1)] at z
  exact ⟨_, (exists_lg_iff_isNilpotent_mx_sub_one b o (continuous_coe_pow pu.1 _)).2 z⟩
end ProPGrothendieck.SO.U

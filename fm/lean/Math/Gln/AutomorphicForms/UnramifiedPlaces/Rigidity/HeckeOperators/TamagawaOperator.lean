import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.ElementaryStatements
import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.PieriRule
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHaarMeasure

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open scoped Classical ENNReal Pointwise
open GeneralLinearForms.Arcs GeneralLinearForms.Arcs.RecursiveChain GeneralLinearForms.Arcs.PieriHermiteIntegrals
open GeneralLinearForms.SymmetricFunctions (twoRhoPairing)
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {v : Place E} {ψ : AddChar (Loc v) ℂ}

lemma strip_iff {l m : Fin n → ℤ} (h : l ≤ m) : Strip l m ↔ ∀ j j' : Fin n, j.1 + 1 = j'.1 → m j' ≤ l j := by
  refine ⟨fun a j j' e => a.2 j j' (by show j.1 < j'.1; omega), fun a => ⟨h, fun i i' e => ?_⟩⟩
  obtain ⟨d, hd⟩ : ∃ d, i'.1 = i.1 + d + 1 := ⟨i'.1 - i.1 - 1, by have : i.1 < i'.1 := e; omega⟩
  clear e
  induction d generalizing i' with
  | zero => exact a i i' hd.symm
  | succ d ih =>
    have := i'.2
    exact (a ⟨i.1 + d + 1, by omega⟩ i' (by show i.1 + d + 1 + 1 = _; omega)).trans ((h _).trans (ih _ rfl))

lemma hasSum_tuple (j : ℕ) (G : (Fin n → ℤ) → ℂ) : HasSum (fun δ : Fin n → ℤ => if 0 ≤ δ ∧ ∑ i, δ i = j then G δ else 0)
    (∑ δ ∈ Finset.Nat.antidiagonalTuple n j, G fun i => (δ i : ℤ)) := by
  have inj : Function.Injective fun (δ : Fin n → ℕ) i => (δ i : ℤ) := fun a b e => funext fun i => Nat.cast_injective (congrFun e i)
  have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (f := fun δ : Fin n → ℤ => if 0 ≤ δ ∧ ∑ i, δ i = j then G δ else 0)
    (s := (Finset.Nat.antidiagonalTuple n j).map ⟨_, inj⟩) fun δ h => ite_eq_right fun ⟨a, b⟩ => h (Finset.mem_map.2
      ⟨fun i => (δ i).toNat, Finset.Nat.mem_antidiagonalTuple.2 (by zify; rw [← b]; exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a i)),
        funext fun i => Int.toNat_of_nonneg (a i)⟩)
  rw [Finset.sum_map] at this
  convert this using 2 with δ h
  refine (ite_eq_left ⟨fun i => Int.natCast_nonneg _, ?_⟩).symm
  rw [← Finset.Nat.mem_antidiagonalTuple.1 h]
  simp

variable (v) in
def Q : ℂ := ((√(pnorm v : ℝ) : ℝ) : ℂ)
lemma Q_ne : Q v ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pnorm_pos v)).ne'
lemma Q_sq : Q v ^ 2 = pnorm v := by rw [Q, ← Complex.ofReal_pow, Real.sq_sqrt (pnorm_pos v).le]; simp
lemma prod_Q (a : Fin n → ℕ) (δ : Fin n → ℤ) : ∏ j, ((pnorm v : ℂ) ^ a j) ^ δ j = Q v ^ ∑ j, 2 * a j * δ j := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert b s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ Q_ne, ← Q_sq, ← pow_mul, ← zpow_natCast, ← _root_.zpow_mul]
    simp

def wt (f : GL (Fin n) (Loc v) → ℂ) : WeightFunction₂ n := fun l => f (tt v l) * Q v ^ twoRhoPairing l
def IsRightMaximalCompactInvariant (f : GL (Fin n) (Loc v) → ℂ) : Prop := ∀ κ ∈ maximalCompact n v, ∀ g, f (g * κ) = f g
def IsLocalWhittakerEquivariant (ψ : AddChar (Loc v) ℂ) (f : GL (Fin n) (Loc v) → ℂ) : Prop := ∀ y g, f (upper y * g) = ψ (simple y) * f g
structure IsBoundedDoubleCosetUnion (A : Set (GL (Fin n) (Loc v))) : Prop where
  inv : ∀ κ ∈ maximalCompact n v, ∀ x, (κ * x ∈ A ↔ x ∈ A) ∧ (x * κ ∈ A ↔ x ∈ A)
  cpt : ∃ Ω, IsCompact Ω ∧ A ⊆ Ω
variable {A : Set (GL (Fin n) (Loc v))} {f : GL (Fin n) (Loc v) → ℂ}

lemma IsBoundedDoubleCosetUnion.symm (h : IsBoundedDoubleCosetUnion A) : IsBoundedDoubleCosetUnion A⁻¹ where
  inv κ m x := by simpa only [Set.mem_inv, _root_.mul_inv_rev] using (h.inv _ (inv_mem m) x⁻¹).symm
  cpt := let ⟨Ω, a, b⟩ := h.cpt; ⟨Ω⁻¹, a.inv, Set.inv_subset_inv.2 b⟩

lemma IsBoundedDoubleCosetUnion.cosets (h : IsBoundedDoubleCosetUnion A) : ∃ s : Finset (GL (Fin n) (Loc v)), (∀ x ∈ s, x ∈ A) ∧ ∀ F, IsRightMaximalCompactInvariant F →
    Integrable (fun x => if x ∈ A then F x else 0) (muAt n v) ∧ (intAt fun x => if x ∈ A then F x else 0) = ∑ x ∈ s, F x := by
  have hh := s_haar (E := E)
  obtain ⟨h1, -⟩ := hh.haar n v
  obtain ⟨Ω, c, sub⟩ := h.cpt
  have : DiscreteTopology (GL (Fin n) (Loc v) ⧸ maximalCompact n v) := QuotientGroup.discreteTopology Bounded.isOpen_maximalCompact
  have fin := ((c.image (QuotientGroup.continuous_mk (N := maximalCompact n v))).finite_of_discrete).subset (Set.image_mono sub)
  have mem : ∀ x : GL (Fin n) (Loc v), (x : _ ⧸ maximalCompact n v) ∈ fin.toFinset ↔ x ∈ A := fun x => by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun ⟨y, a, e⟩ => ?_, fun a => ⟨x, a, rfl⟩⟩
    have := (h.inv _ (QuotientGroup.eq.1 e) y).2.2 a
    rwa [mul_inv_cancel_left] at this
  refine ⟨fin.toFinset.map ⟨Quotient.out, Quotient.out_injective⟩, fun x m => ?_, fun F hF => ?_⟩
  · obtain ⟨c, a, rfl⟩ := Finset.mem_map.1 m
    exact (mem _).1 (by simpa using a)
  have mK := (Bounded.isOpen_maximalCompact (n := n) (v := v)).measurableSet
  have e : (fun x => if x ∈ A then F x else 0) = fun x => ∑ c ∈ fin.toFinset, (maximalCompact n v : Set _).indicator (fun _ => F c.out) (c.out⁻¹ * x) := by
    funext x
    have k (c : GL (Fin n) (Loc v) ⧸ maximalCompact n v) : c.out⁻¹ * x ∈ maximalCompact n v ↔ (x : _ ⧸ maximalCompact n v) = c := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
    simp only [Set.indicator, SetLike.mem_coe, k, Finset.sum_ite_eq, mem]
    obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n v) x
    rw [e, hF _ κ.2]
  have i (c : GL (Fin n) (Loc v) ⧸ maximalCompact n v) :
      Integrable (fun x => (maximalCompact n v : Set _).indicator (fun _ => F c.out) (c.out⁻¹ * x)) (muAt n v) :=
    ((integrable_indicator_iff mK).2 (integrableOn_const (by rw [hh.one]; simp))).comp_mul_left _
  rw [hh.int, e]
  refine ⟨integrable_finsetSum _ fun c _ => i c, ?_⟩
  rw [integral_finsetSum _ fun c _ => i c, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_mul_left_eq_self, integral_indicator_const _ mK, Measure.real, hh.one]
  simp

def op (A : Set (GL (Fin n) (Loc v))) (f : GL (Fin n) (Loc v) → ℂ) (g : GL (Fin n) (Loc v)) : ℂ := intAt fun x => if x ∈ A then f (g * x) else 0

lemma IsRightMaximalCompactInvariant.left (h : IsRightMaximalCompactInvariant f) (g) : IsRightMaximalCompactInvariant fun x => f (g * x) := fun κ m x => by simp only [← mul_assoc, h κ m]

lemma IsLocalWhittakerEquivariant.op (w : IsLocalWhittakerEquivariant ψ f) : IsLocalWhittakerEquivariant ψ (op A f) := fun y g => by
  simp only [Hk.op, (s_haar (E := E)).int, ← integral_const_mul, mul_assoc, w y, mul_ite, mul_zero]

lemma IsBoundedDoubleCosetUnion.fx (h : IsBoundedDoubleCosetUnion A) : IsRightMaximalCompactInvariant (op A f) := fun κ m g => by
  obtain ⟨h1, -⟩ := (s_haar (E := E)).haar n v
  simp only [op, (s_haar (E := E)).int]
  rw [← integral_mul_left_eq_self (fun x => if x ∈ A then f (g * x) else 0) κ]
  simp only [(h.inv κ m _).1, mul_assoc]

lemma IsBoundedDoubleCosetUnion.herm (h : IsBoundedDoubleCosetUnion A) (k : IsRightMaximalCompactInvariant f) (g) :
    HasSum (fun δ => ∫ y, if (upper y * tt v δ)⁻¹ ∈ A then f (g * (upper y * tt v δ)⁻¹) else 0) (op A f g) := by
  have hh := s_haar (E := E)
  obtain ⟨h1, -, h3, -⟩ := hh.haar n v
  obtain ⟨s, -, hs⟩ := h.cosets
  have := hasSum_hermite hh (F := fun x => if x⁻¹ ∈ A then f (g * x⁻¹) else 0)
    (fun κ m x => by simp only [_root_.mul_inv_rev, (h.inv _ (inv_mem m) _).2, ← mul_assoc, k _ (inv_mem m)]) (hs _ (k.left g)).1.comp_inv
  rwa [hh.int, integral_inv_eq_self (fun x => if x ∈ A then f (g * x) else 0), ← hh.int] at this

variable (v n) in
def ij (j : ℤ) : Set (GL (Fin n) (Loc v)) := {x | (∀ a b, ‖x.1 a b‖ ≤ 1) ∧ ordAt x.1.det = j}

lemma det_ne (x : GL (Fin n) (Loc v)) : x.1.det ≠ 0 := (GeneralLinearGroup.det x).ne_zero

lemma ord_mul (x y : GL (Fin n) (Loc v)) : ordAt (x * y).1.det = ordAt x.1.det + ordAt y.1.det :=
  ord_of_norm (by rw [Units.val_mul, det_mul, norm_mul, norm_ord (det_ne x), norm_ord (det_ne y), neg_add, zpow_add₀ (pnorm_pos v).ne'])

lemma isBoundedDoubleCosetUnion_integral (j : ℤ) : IsBoundedDoubleCosetUnion (ij n v j) where
  inv κ m x := by simp only [ij, Set.mem_ofPred_eq, int_left m, int_right m, ord_mul, ord_unit (mem_max.1 m).2, zero_add, add_zero, and_self]
  cpt := by
    set R := max 1 ((pnorm v : ℝ) ^ j)
    have Z : IsCompact (X := Matrix (Fin n) (Fin n) (Loc v)) (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 R) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine ⟨_, Bessel.isCompact_units Z, fun x ⟨a, b⟩ => ⟨fun i _ j _ => mem_closedBall_zero_iff.2 ((a i j).trans (le_max_left _ _)),
      fun i _ l _ => mem_closedBall_zero_iff.2 ?_⟩⟩
    have u : x⁻¹.1.det * x.1.det = 1 := by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    have d : ‖x⁻¹.1.det‖ = (pnorm v : ℝ) ^ j := by
      rw [eq_inv_of_mul_eq_one_left u, norm_inv, norm_ord (det_ne x), b, _root_.zpow_neg, inv_inv]
    have e : x⁻¹.1 = x⁻¹.1.det • x.1.adjugate := by
      calc x⁻¹.1 = x⁻¹.1.det • (x⁻¹.1 * (x.1 * x.1.adjugate)) := by rw [mul_adjugate, Matrix.mul_smul, smul_smul, u, one_smul, mul_one]
        _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (d.trans_le (le_max_right _ _))
    rw [adjugate_apply]
    refine int_det fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact a k l

lemma card_cosets_le (j : ℕ) : ‖op (ij n v j)⁻¹ (fun _ => 1) 1‖ ≤ 2 ^ n * (pnorm v : ℝ) ^ (n * j) := by
  have hh := s_haar (E := E)
  obtain ⟨h1, -, h3, -⟩ := hh.haar n v
  have h0 := pnorm_pos v
  have b : volume (Metric.closedBall (0 : Mv n v) 1) = 1 := by
    rw [closedBall_pi _ zero_le_one, volume_pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [closedBall_pi _ zero_le_one, volume_pi_pi]
    exact Finset.prod_eq_one fun i _ => RamanujanBound.Change.volume_ball
  have := hh.le n v ((Metric.closedBall (0 : Mv n v) 1).indicator 1)
  rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet, b, mul_one] at this
  rw [op, hh.int, ← integral_inv_eq_self]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  rw [mul_comm, ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal (2 ^ n) = 2 ^ n by rw [ENNReal.ofReal_pow zero_le_two]; simp]
  refine le_trans ?_ (mul_le_mul_right this _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  simp only [Set.mem_inv, inv_inv]
  split_ifs with m
  · rw [Set.indicator_of_mem, Pi.one_apply, one_mul, ← ofReal_norm, norm_ord (det_ne x), m.2, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), _root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm j, mul_inv_cancel₀ (by positivity), norm_one]
    exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 (m.1 a))
  · simp

lemma twoRho_sub (l δ : Fin n → ℤ) : ∑ j : Fin n, 2 * (j.1 : ℤ) * δ j + twoRhoPairing l = (∑ j, δ j) * (n - 1) + twoRhoPairing (l - δ) := by
  simp only [twoRhoPairing, Finset.sum_mul, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma twoRho_add₂ (l δ : Fin n → ℤ) : ∑ j : Fin n, 2 * (j.1 : ℤ) * δ j.rev + twoRhoPairing l = (∑ j, δ j) * (n - 1) + twoRhoPairing (l + δ) := by
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [twoRhoPairing, Finset.sum_mul, ← Finset.sum_add_distrib, Pi.add_apply, Fin.revPerm_apply, Fin.rev_rev]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j.rev.1 : ℤ) = n - 1 - j.1 by have := j.2; rw [Fin.val_rev]; omega]
  ring

theorem wt_dn (s : SelfDual ψ) (w : IsLocalWhittakerEquivariant ψ f) (k : IsRightMaximalCompactInvariant f) (j : ℕ) : wt (op (ij n v j)⁻¹ f) = Q v ^ ((j : ℤ) * (n - 1)) • hDn j (wt f) := by
  funext ν
  rw [Pi.smul_apply, smul_eq_mul, hDn]
  refine (((isBoundedDoubleCosetUnion_integral j).symm.herm k (tt v ν)).mul_right (Q v ^ twoRhoPairing ν)).unique ?_
  convert (hasSum_tuple j fun δ => if Strip (ν - δ) ν then wt f (ν - δ) else 0).mul_left _ using 2 with δ
  simp only [Set.mem_inv, inv_inv, ij, Set.mem_ofPred_eq, int_upper_tt, ord_of_norm (det_upper_tt _ δ)]
  by_cases d : 0 ≤ δ ∧ ∑ i, δ i = j
  swap
  · simp only [and_right_comm (c := _ = _), d, false_and, ite_false, integral_zero, zero_mul, mul_zero]
  have e : ∀ y, (if (0 ≤ δ ∧ y ∈ box v δ) ∧ ∑ i, δ i = j then f (tt v ν * (upper y * tt v δ)⁻¹) else 0) =
      f (tt v (ν - δ)) * (box v δ).indicator (fun y => ψ (-simple fun p : Above n =>
      ((fin v (primeIdele v) ^ (ν - δ) p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ (ν - δ) p.1.2 : (Loc v)ˣ) : Loc v) * y p)) y := fun y => by
    by_cases m : y ∈ box v δ
    · rw [ite_eq_left ⟨⟨d.1, m⟩, d.2⟩, Set.indicator_of_mem m, ← simple_unipotentInv, mul_comm (f _), ← w, upper_unipotentInv, _root_.mul_inv_rev, ← mul_assoc, ← tt_sub]
      congr 1
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
      rw [tt, Whittaker.torus_upper]
    · simp [m]
  simp only [e]
  rw [integral_const_mul, integral_box s, ite_eq_left d, strip_iff (sub_le_self _ d.1)]
  simp only [Pi.sub_apply, add_sub_cancel]
  split_ifs
  · rw [prod_Q, wt, mul_assoc, ← zpow_add₀ Q_ne, twoRho_sub, d.2, zpow_add₀ Q_ne]; ring
  · simp

def refl (n : ℕ) : Above n ≃ Above n := Function.Involutive.toPerm (fun p => ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩) fun p => by simp

lemma integral_row (s : SelfDual ψ) (δ μ : Fin n → ℤ) :
    ∫ y : Above n → Loc v, (if ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1 then ψ (simple fun p : Above n =>
      ((fin v (primeIdele v) ^ μ p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ μ p.1.2 : (Loc v)ˣ) : Loc v) * y p) else 0) =
    if ∀ j l : Fin n, j.1 + 1 = l.1 → δ j + μ l ≤ μ j then ∏ j : Fin n, ((pnorm v : ℂ) ^ j.1) ^ δ j.rev else 0 := by
  have s' : SelfDual ψ⁻¹ := fun x => by simpa [AddChar.inv_apply] using s (-x)
  have := integral_box s' (fun i => δ i.rev) fun i => -μ i.rev
  rw [← (volume_preserving_arrowCongr' (refl n).symm (MeasurableEquiv.refl (Loc v)) (MeasurePreserving.id _)).integral_comp'] at this
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (this.trans ?_)
  · have hm : (fun p => y (refl n p)) ∈ box v (fun i => δ i.rev) ↔ ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1 :=
      (refl n).forall_congr_right (q := fun p => ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1)
    change (if _ then _ else _) = Set.indicator (box v fun i => δ i.rev) _ (fun p => y (refl n p))
    split_ifs with h
    swap
    · rw [Set.indicator_of_notMem (hm.not.2 h)]
    rw [Set.indicator_of_mem (hm.2 h), AddChar.inv_apply, neg_neg, simple, simple]
    refine congrArg ψ (Finset.sum_equiv (refl n) (fun p => ?_) fun p _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change _ ↔ p.1.2.rev.1 + 1 = p.1.1.rev.1
      have := p.1.1.2; have := p.1.2.2
      simp only [Fin.val_rev]; omega
    · simp only [_root_.zpow_neg, Units.val_inv_eq_inv_val, inv_div_inv]
      rfl
  · have c : (∀ j l : Fin n, j.1 + 1 = l.1 → δ l.rev + -μ l.rev ≤ -μ j.rev) ↔ ∀ j l : Fin n, j.1 + 1 = l.1 → δ j + μ l ≤ μ j := by
      refine ⟨fun h j l e => ?_, fun h j l e => ?_⟩
      · have := h l.rev j.rev (by have := l.2; simp only [Fin.val_rev]; omega)
        simp only [Fin.rev_rev] at this
        omega
      · have := h l.rev j.rev (by have := l.2; simp only [Fin.val_rev]; omega)
        omega
    by_cases h : ∀ j l : Fin n, j.1 + 1 = l.1 → δ j + μ l ≤ μ j
    · rw [ite_eq_left h, ite_eq_left (c.2 h)]
    · rw [ite_eq_right h, ite_eq_right (c.not.2 h)]

lemma int_tt_upper (y : Above n → Loc v) (δ : Fin n → ℤ) :
    (∀ i j, ‖(tt v δ * upper y).1 i j‖ ≤ 1) ↔ 0 ≤ δ ∧ ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1 := by
  have h0 := pnorm_pos v
  rw [tt, Whittaker.torus_upper, ← tt, int_upper_tt]
  refine and_congr_right fun _ => forall_congr' fun p => ?_
  rw [norm_mul, norm_div, norm_primeIdele_zpow, norm_primeIdele_zpow, _root_.zpow_neg, _root_.zpow_neg, inv_div_inv, div_mul_eq_mul_div, div_le_iff₀ (zpow_pos h0 _),
    mul_le_mul_iff_right₀ (zpow_pos h0 _)]

theorem wt_up (s : SelfDual ψ) (w : IsLocalWhittakerEquivariant ψ f) (k : IsRightMaximalCompactInvariant f) (j : ℕ) : wt (op (ij n v j) f) = Q v ^ ((j : ℤ) * (n - 1)) • hUp j (wt f) := by
  funext ν
  rw [Pi.smul_apply, smul_eq_mul, hUp]
  refine (((Equiv.neg _).hasSum_iff.2 ((isBoundedDoubleCosetUnion_integral j).herm k (tt v ν))).mul_right (Q v ^ twoRhoPairing ν)).unique ?_
  convert (hasSum_tuple j fun δ => if Strip ν (ν + δ) then wt f (ν + δ) else 0).mul_left _ using 2 with δ
  have e0 : ∀ y : Above n → Loc v, (upper (uinv y) * tt v (-δ))⁻¹ = tt v δ * upper y := fun y => by
    rw [← zero_sub, tt_sub, tt_zero, upper_unipotentInv]; group
  have o : ∀ y : Above n → Loc v, ordAt (tt v δ * upper y).1.det = ∑ i, δ i := fun y =>
    ord_of_norm (by rw [Units.val_mul, det_mul, det_coe_upper, mul_one, norm_det_tt])
  rw [Function.comp_apply, ← integral_unipotentInv]
  simp only [Equiv.neg_apply, e0, ij, Set.mem_ofPred_eq, int_tt_upper, o]
  by_cases d : 0 ≤ δ ∧ ∑ i, δ i = j
  swap
  · simp only [and_right_comm (c := _ = _), d, false_and, ite_false, integral_zero, zero_mul, mul_zero]
  have e : ∀ y : Above n → Loc v, (if (0 ≤ δ ∧ ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1) ∧ ∑ i, δ i = j then f (tt v ν * (tt v δ * upper y)) else 0) =
      f (tt v (ν + δ)) * if ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.1 then ψ (simple fun p : Above n =>
      ((fin v (primeIdele v) ^ (ν + δ) p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ (ν + δ) p.1.2 : (Loc v)ˣ) : Loc v) * y p) else 0 := fun y => by
    simp only [d.1, d.2, true_and, and_true]
    split_ifs
    · rw [mul_comm (f _), ← w, ← mul_assoc, ← tt_add, tt, Whittaker.torus_upper]
    · simp
  simp only [e]
  rw [integral_const_mul, integral_row s, ite_eq_left d, strip_iff (le_add_of_nonneg_right d.1)]
  simp only [Pi.add_apply, add_comm (δ _), add_le_add_iff_right]
  split_ifs
  · rw [prod_Q, wt, mul_assoc, ← zpow_add₀ Q_ne, twoRho_add₂, d.2, zpow_add₀ Q_ne]; ring
  · simp

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Hk

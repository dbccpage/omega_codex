import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam IsNaturalTensorDerivation IsInducedOperator mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O N : Subgroup X.Q} {l l' : X.Q →₀ ℂ_[p]}
def finsuppIntegral (l : X.Q →₀ ℂ_[p]) : X.F →ₗ[ℂ_[p]] ℂ_[p] where
  toFun F := l.sum fun y x => x * F y
  map_add' _ _ := by simp [Finsupp.sum, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finsupp.sum, Finset.mul_sum, mul_left_comm]
theorem finsuppIntegral_congr (s : ↑l.support ⊆ (O : Set X.Q)) {F F' : X.F} (e : ∀ y ∈ O, F y = F' y) : finsuppIntegral l F = finsuppIntegral l F' := Finset.sum_congr rfl fun y m => congrArg (_ * ·) (e y (s m))
theorem finsuppIntegral_sub (F : X.F) : finsuppIntegral (l - l') F = finsuppIntegral l F - finsuppIntegral l' F := Finsupp.sum_sub_index (h := fun y x => x * F y) fun _ _ _ => sub_mul _ _ _
theorem mo_succ_eq_finsupp_integral {k} (m : Fin (k + 1) → X.F) : mo l m = finsuppIntegral l (m 0 * fun y => ∏ i, m (Fin.succ i) y) := congrArg (finsuppIntegral l) (funext fun _ => Fin.prod_univ_succ _)
theorem exists_additive_restriction (o : IsOpen (N : Set X.Q)) (le : N ≤ O) {m : X.F} (h : IsZeroExtendedHom O m) : ∃ m', IsZeroExtendedHom N m' ∧ ∀ y ∈ N, m' y = m y :=
  ⟨_, isZeroExtendedHom_dite o (h := fun u => m u) (h.1.comp continuous_subtype_val) fun u v => h.2.2 _ (le u.2) _ (le v.2), fun _ a => dif_pos a⟩
theorem additive_smul (s : ℂ_[p]) {m : X.F} (h : IsZeroExtendedHom O m) : IsZeroExtendedHom O (s • m) := ⟨h.1.const_smul s, fun x a => by simp [h.2.1 x a], fun x a y b => by simp [h.2.2 x a y b, mul_add]⟩
theorem level_condition_antitone {T : X.F → X.F} {c d} (h : Sk T O d l) (le : c ≤ d) : Sk T O c l := ⟨h.1, fun f a => h.2 f (SurfaceGroupOuterActions.polynomialOnSubgroup_mono a le_rfl le)⟩
theorem moments_eq_of_Sk (sb : MomentMassSizeInvariance) {T : X.F → X.F} {k} (s : IsOpenActionStableSubgroup O) (h : Sk T O (k + 3) l) (h' : Sk T O (k + 3) l') {m : Fin k → X.F} (a : ∀ i, IsZeroExtendedHom O (m i)) (b : ∀ i y, ‖m i y‖ ≤ 1) : mo l m = mo l' m := by
  classical
  refine sub_eq_zero.1 ((finsuppIntegral_sub _).symm.trans (norm_le_zero_iff.1 ((sb p X 0 (fun _ _ _ _ => 0) 0 ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩
    (fun _ _ _ _ _ _ _ => funext fun _ => by simp [SurfaceGroupOuterActions.cb]) O k (l - l') m (fun _ _ _ _ => rfl) s ⟨fun y o => (Finset.mem_union.1 (Finsupp.support_sub o)).elim (h.1 ·) (h'.1 ·),
      fun f a b c v d e => ((finsuppIntegral_sub _).trans (sub_eq_zero.2 ((h.2 f a b c v d e).symm.trans (h'.2 f a b c v d e)))).symm⟩ a).2.2 0 (by simp) b)))
theorem eq_zero_of_le_geometric_polynomial_bound {a C P : ℝ} {c A d : ℕ} (P1 : 1 < P) (a0 : 0 ≤ a) (hd : A + 2 ≤ d) (h : ∀ n : ℕ, P⁻¹ ^ n * a ≤ P⁻¹ ^ (n * d) * (C * (c * P ^ n + 1) ^ A)) : a = 0 := by
  refine le_antisymm (ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 (by linarith)).le (inv_lt_one_of_one_lt₀ P1)).mul_const (|C| * (c + 1) ^ A)) fun n => ?_) a0
  have := h n
  rw [pow_mul, inv_pow] at this
  have q : 1 ≤ P ^ n := one_le_pow₀ P1.le
  generalize P ^ n = Q at *
  refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
  calc _ ≤ Q⁻¹ ^ (A + 2) * (|C| * ((c + 1) * Q) ^ A) := mul_le_mul (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q) hd)
        (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith) A) (by positivity) (abs_nonneg C)) (nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) a0).trans this) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow, inv_pow]; field_simp; ring
theorem boundedCommutingOperatorStatement_of (uv : ProPGrothendieck.IR.UV) (pd : ProPGrothendieck.IR.LayerProjectionFormula) (ly : ProPGrothendieck.IR.AbelianTowerOverLayer) (zd : ProPGrothendieck.IR.CommutingOperatorKillsHomology) (s1 : ProPGrothendieck.IR.S1) (sr : ProPGrothendieck.IR.SR) (sb : ProPGrothendieck.IR.MomentMassSizeInvariance) : ProPGrothendieck.IR.BoundedCommutingOperatorStatement := by
  intro p hp X G g1 g2 g3 gl w ν T V c nt cm op bd oV
  have k1 := zd p X G g1 g2 g3 gl w ν T nt cm op
  have ex : ∀ N O : Subgroup X.Q, IsOpen (N : Set X.Q) → N ≤ O → ∃ l, Sk T N (c + 3) l ∧ Sk T O (c + 3) l := fun N O o le => by
    obtain ⟨M, a, b, d⟩ := exists_irreducible_layer_le gl N o
    obtain ⟨c1, h1⟩ := sr p X w ν T nt op M N k1 b.1 a (c + 3)
    obtain ⟨c2, h2⟩ := sr p X w ν T nt op M O k1 b.1 (a.trans le) (c + 3)
    obtain ⟨l, h⟩ := s1 p X G g1 g2 g3 w ν T M (max c1 c2) nt cm op k1 b d
    exact ⟨l, h1 l (level_condition_antitone h (le_max_left _ _)), h2 l (level_condition_antitone h (le_max_right _ _))⟩
  obtain ⟨C, A, bd⟩ := bd (c + 3)
  obtain ⟨O, le, cr, big⟩ : ∃ O ≤ V, IsOpenCharacteristicSubgroup O ∧ A + 2 ≤ O.index * (2 * X.g - 2) + 2 := by
    obtain ⟨M, a, b, -⟩ := exists_irreducible_layer_le gl V oV
    obtain ⟨O, d, e, -, f⟩ := (ly p X M b).choose_spec A
    have i := Subgroup.relIndex_mul_index (H := O) fun y o => ((d y).1 o).1
    have := M.quotient_finite_of_isOpen b.1
    have := X.sf.1
    refine ⟨O, fun y o => a ((d y).1 o).1, e, Nat.add_le_add_right (le_mul_of_le_of_one_le (i ▸ le_mul_of_le_of_one_le (f ▸ ?_) (Nat.pos_of_ne_zero M.index_ne_zero_of_finite)) (by omega)) 2⟩
    exact (Nat.le_mul_of_pos_right A (by omega)).trans (Nat.lt_pow_self hp.1.one_lt).le
  obtain ⟨l, lO, lV⟩ := ex O V cr.1 le
  refine ⟨l, level_condition_antitone lV (by omega), fun k kc k0 m hm => ?_⟩
  choose m' a e using fun i => exists_additive_restriction cr.1 le (hm i)
  refine (finsuppIntegral_congr lO.1 fun y o => Finset.prod_congr rfl fun i _ => (e i y o).symm).trans (show mo l m' = 0 from ?_)
  clear e hm m
  rcases k with _ | k
  · exact (sb p X w ν T nt op O 0 l m' k1 (St_of_Cr cr) (level_condition_antitone lO (by omega)) a).1 rfl
  obtain ⟨h, x, χ, u⟩ := exists_Uv_of_UV_of_isOpen uv O cr.1
  obtain ⟨_, -, du⟩ := exists_Du_finsum_conj_eq_mul pd u u le_rfl (normal_of_stable (St_of_Cr cr))
  choose! d d1 d2 using fun y o => (du y o).1
  obtain ⟨c₀, ly⟩ := ly p X O cr
  have key : ∀ z ∈ O, ∀ b : Fin k → X.F, (∀ i, IsZeroExtendedHom O (b i)) → (∀ i y, ‖b i y‖ ≤ 1) → finsuppIntegral l (d z * fun y => ∏ i, b i y) = 0 := fun z o b b1 b2 => by
    refine norm_eq_zero.1 (eq_zero_of_le_geometric_polynomial_bound (C := C) (c := c₀) (P := p) (by exact_mod_cast hp.1.one_lt) (norm_nonneg _) big fun n => ?_)
    obtain ⟨N, n1, n2, n3, n4⟩ := ly n
    have le : N ≤ O := fun y o => ((n1 y).1 o).1
    have nm := normal_of_stable (St_of_Cr n2)
    obtain ⟨l', lN, l2⟩ := ex N O n2.1 le
    obtain ⟨_, x', _, u'⟩ := exists_Uv_of_UV_of_isOpen uv N n2.1
    obtain ⟨t, t1, t2⟩ := exists_Du_finsum_conj_eq_mul pd u' u le nm
    obtain ⟨⟨s, s1, s2⟩, s3⟩ := t2 (z ^ p ^ n) ((n1 _).2 ⟨pow_mem o _, fun f a => by rw [isZeroExtendedHom_pow a o, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩)
    replace s3 := s3 s (((p : ℂ_[p]) ^ n) • d z) s1 ⟨additive_smul _ (d1 z o).1, fun f a => by
      rw [isZeroExtendedHom_pow a o, ← (d1 z o).2 f a]
      simp [mu, Finset.mul_sum, mul_sub, mul_assoc]⟩
    choose b' b3 b4 using fun i => exists_additive_restriction n2.1 le (b1 i)
    obtain ⟨-, i1, i2⟩ := sb p X w ν T nt op N (k + 1) l' (Fin.cons s b') k1 (St_of_Cr n2) (level_condition_antitone lN (by omega)) (Fin.cases s1.1 b3)
    replace i2 := i2 _ (fun f a => bd N _ f (St_of_Cr n2) n3 (SurfaceGroupOuterActions.polynomialOnSubgroup_mono a le_rfl (by omega))) (Fin.cases s2 fun i y => by
      by_cases a : y ∈ N
      · exact (congrArg norm (b4 i y a)).trans_le (b2 i y)
      · simp [(b3 i).2.1 y a])
    have : Finite (O ⧸ N.subgroupOf O) := Nat.finite_of_card_ne_zero (n4.trans_ne (pow_ne_zero _ hp.1.ne_zero))
    have := Fintype.ofFinite (O ⧸ N.subgroupOf O)
    have e := moments_eq_of_Sk sb (St_of_Cr cr) (level_condition_antitone lO (by omega)) (level_condition_antitone l2 (by omega)) (m := Fin.cons (d z) b) (Fin.cases (d1 z o).1 b1) (Fin.cases (d2 z o) b2)
    rw [mo_succ_eq_finsupp_integral, mo_succ_eq_finsupp_integral] at e
    have f : (t * p ^ n) • finsuppIntegral l (d z * fun y => ∏ i, b i y) = ∑ _ : O ⧸ N.subgroupOf O, mo l' (Fin.cons s b') := by
      rw [← Finset.sum_congr rfl fun (g : O ⧸ N.subgroupOf O) _ => (mo_succ_eq_finsupp_integral _).symm.trans (i1 (by omega) g.out), ← map_sum]
      refine (congrArg _ e).trans ((map_smul _ _ _).symm.trans (finsuppIntegral_congr lN.1 fun y a => ?_))
      have := s3 y a
      simp only [finsum_eq_sum_of_fintype, Subgroup.coe_inv] at this
      have v : ∀ (g : O) i, b' i (g * y * g.1⁻¹) = b i y := fun g i => (b4 _ _ (nm.conj_mem y a _)).trans (ho_conj_eq_of_mem (b1 i) g.2 y)
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, v, ← Finset.sum_mul, this, smul_eq_mul]
      ring
    have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p
    replace f := congrArg norm f
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, show Nat.card _ = _ from n4, nsmul_eq_mul, Nat.cast_pow, smul_eq_mul, norm_mul, norm_mul, norm_mul, t1, one_mul,
      norm_pow, norm_pow, np] at f
    exact f.trans_le (mul_le_mul_of_nonneg_left (by simpa using i2) (by positivity))
  obtain ⟨R, r⟩ := (isCompact_range (continuous_pi fun i => (a (Fin.succ i)).1)).isBounded.exists_norm_le
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max R 0)
  have t0 := (le_max_right _ _).trans_lt ht
  replace key : ∀ z ∈ O, finsuppIntegral l (d z * fun y => ∏ i, m' (Fin.succ i) y) = 0 := fun z o => by
    have := key z o _ (fun i => additive_smul t⁻¹ (a i.succ)) fun i y => by
      rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ t0]
      exact ((norm_le_pi_norm _ i).trans (r _ ⟨y, rfl⟩)).trans ((le_max_left _ _).trans ht.le)
    refine (smul_eq_zero_iff_right (pow_ne_zero k (inv_ne_zero (norm_pos_iff.1 t0)))).1 (((map_smul _ _ _).symm.trans (congrArg _ (funext fun y => ?_))).trans this)
    simp [Finset.prod_mul_distrib, mul_left_comm]
  have an : ∀ y ∈ O, ∀ z ∈ O, d y z = -d z y := fun y a z b => by
    rw [← (d1 z b).2 _ (d1 y a).1, ← (d1 y a).2 _ (d1 z b).1]
    simp [mu, mul_comm]
  rw [mo_succ_eq_finsupp_integral, finsuppIntegral_congr lO.1 (F' := ∑ i, (m' 0 (x (.inl i)) • (d (x (.inr i)) * fun y => ∏ i, m' (Fin.succ i) y) - m' 0 (x (.inr i)) • (d (x (.inl i)) * fun y => ∏ i, m' (Fin.succ i) y))) fun y o => by
    rw [Pi.mul_apply, ← (d1 y o).2 _ (a 0), mu, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [an y o _ (x _).2, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring]
  simp [key _ (x _).2]
end ProPGrothendieck.IR

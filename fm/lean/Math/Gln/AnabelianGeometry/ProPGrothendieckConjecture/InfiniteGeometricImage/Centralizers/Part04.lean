import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FiniteOrderMultiplier
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FixedFormsEigenvalues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [Module ℤ_[p] V] [NormSMulClass ℤ_[p] V] {r : ℝ} {A B : Module.End ℤ_[p] V}
variable (r A) in
def IsCloseToIdentity : Prop := r ≤ ‖(p : ℤ_[p])‖ ^ 2 ∧ ∀ v, ‖A v - v‖ ≤ r * ‖v‖
theorem k2_p : 0 < ‖(p : ℤ_[p])‖ ∧ ‖(p : ℤ_[p])‖ < 1 := ⟨norm_pos_iff.2 (NeZero.ne _), (PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl⟩
theorem k2_u {a b : V} {ε : ℝ} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
omit [NormSMulClass ℤ_[p] V] in
theorem IsCloseToIdentity.le (a : IsCloseToIdentity r A) (v) : ‖A v‖ ≤ ‖v‖ := sub_add_cancel (A v) v ▸ k2_u ((a.2 v).trans (mul_le_of_le_one_left (norm_nonneg _) (a.1.trans (pow_le_one₀ k2_p.1.le k2_p.2.le)))) le_rfl
variable (r0 : 0 ≤ r)
include r0
theorem IsCloseToIdentity.mul (a : IsCloseToIdentity r A) (b : IsCloseToIdentity r B) : IsCloseToIdentity r (A * B) := ⟨a.1, fun v => sub_add_sub_cancel (A (B v)) (B v) v ▸ k2_u ((a.2 _).trans (mul_le_mul_of_nonneg_left (b.le v) r0)) (b.2 v)⟩
theorem IsCloseToIdentity.pow (a : IsCloseToIdentity r A) (n : ℕ) : IsCloseToIdentity r (A ^ n) := n.rec ⟨a.1, fun v => by simp; positivity⟩ fun _ q => pow_succ A _ ▸ q.mul r0 a
theorem IsCloseToIdentity.lin (n : ℕ) (a : IsCloseToIdentity r A) (v) : ‖(A ^ n) v - v - (n : ℤ_[p]) • (A v - v)‖ ≤ r / ‖(p : ℤ_[p])‖ * (‖(n : ℤ_[p])‖ * ‖A v - v‖) ∧ ‖(A ^ n) v - v‖ = ‖(n : ℤ_[p])‖ * ‖A v - v‖ := by
  have := k2_p (p := p)
  have s : ∀ n : ℕ, ‖(A ^ n) v - v - (n : ℤ_[p]) • (A v - v)‖ ≤ r / ‖(p : ℤ_[p])‖ * (‖(n : ℤ_[p])‖ * ‖A v - v‖) → ‖(A ^ n) v - v‖ = ‖(n : ℤ_[p])‖ * ‖A v - v‖ := fun n h => by
    rw [← norm_smul] at h ⊢
    generalize (n : ℤ_[p]) • (A v - v) = w at h
    rcases eq_or_ne w 0 with rfl | o
    · simpa using h
    have := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 o) ((div_lt_one this.1).2 (a.1.trans_lt (by nlinarith))))
    rw [← sub_add_cancel (_ - v) w, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le]
  refine (fun h => ⟨h, s n h⟩) ?_
  induction n using induction_on_primes with
  | zero => simp
  | one => simp; have := this.1; positivity
  | prime_mul ρ n o h =>
    have b := a.pow r0 n
    have c : ∀ m : ℕ, ‖((A ^ n) ^ m) v - v - (m : ℤ_[p]) • ((A ^ n) v - v)‖ ≤ r * ‖(A ^ n) v - v‖ := fun m => m.rec (by simp; positivity) fun m w => by
      convert k2_u w ((b.pow r0 m).2 ((A ^ n) v - v)) using 2
      simp [pow_succ, add_smul]; abel
    have d : ‖(p : ℤ_[p])‖ ≤ ‖(ρ : ℤ_[p])‖ := (eq_or_ne p ρ).elim (fun e => e ▸ le_rfl) fun e => this.2.le.trans (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 o).2 e)).ge
    convert k2_u ((c ρ).trans ?_) ((norm_smul (ρ : ℤ_[p]) _).trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))) using 1
    · rw [pow_mul']; simp [smul_sub, mul_smul]
    · rw [Nat.cast_mul, norm_mul]; ring
    · rw [s n h, ← mul_assoc _ (r / _)]
      exact mul_le_mul_of_nonneg_right (by rw [mul_div_assoc', le_div_iff₀ this.1, mul_comm]; gcongr) (by positivity)
end
theorem continuous_padicInt_toZMod₄ : Continuous (PadicInt.toZMod (p := p)) := IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨Metric.ball x 1, Metric.isOpen_ball, by simp, fun y m =>
  sub_eq_zero.1 ((map_sub _ y x).symm.trans (PadicInt.ker_toZMod.ge (PadicInt.mem_nonunits.2 (mem_ball_iff_norm.1 m))))⟩)
set_option maxHeartbeats 600000 in
theorem k2_of (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (wl : CuspidalExtension.LF) (s1 : S1) : K2 := by
  intro p hp Y s t q hs hq ht cm ps pt x x1
  classical
  by_contra! H
  have pp := k2_p (p := p)
  have r0 := (pow_pos pp.1 2).le
  have oU : ∀ {O}, IsOpenCharacteristicSubgroup O → IsOpen ((Subgroup.zpowers x ⊔ O : Subgroup Y.Q) : Set Y.Q) := fun c => Subgroup.isOpen_mono le_sup_right c.1
  have xU : ∀ O, x ∈ Subgroup.zpowers x ⊔ O := fun _ => Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  obtain ⟨O₀, c₀, n₀⟩ := exists_Cr_subset_of_isOpen Y isOpen_compl_singleton x1.symm
  obtain ⟨f, hf, u⟩ : ∃ f : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O₀) f ∧ IsUnit (f x) := by
    obtain ⟨h, z, l, sf, B⟩ := exists_surface_generators_dual_basis Y (oU c₀)
    by_contra! w
    have := normal_of_Cr c₀
    have := O₀.quotient_finite_of_isOpen c₀.1
    have := QuotientGroup.discreteTopology c₀.1
    let π := ((QuotientGroup.mk' O₀).comp (Subgroup.zpowers x ⊔ O₀).subtype).rangeRestrict
    obtain ⟨φ, a, -⟩ := exists_surjective_zmod_le_ker_of_isPGroup (IsPGroup.to_subgroup ((proP_surfaceGroup Y O₀ c₀.1 ‹_›).elim fun _ => .of_card) _) (H := ⊥) fun e => n₀ ((QuotientGroup.eq_one_iff x).1 (congrArg Subtype.val (e.ge (Subgroup.mem_top (π ⟨x, xU _⟩)) :))) rfl
    have e := mem_closed_subgroup_of_generators_mem₃ (oU c₀) sf ((φ.comp π).eqLocus (.mk' (fun y => .ofAdd (∑ i, PadicInt.toZMod (l i y) * (φ (π (z i))).toAdd)) fun a b => congrArg Multiplicative.ofAdd (by
      simp only [Subgroup.coe_mul, (B.1 _).1.2.2 _ a.2 _ b.2, map_add, add_mul, Finset.sum_add_distrib]; rfl))) (isClosed_eq (f := fun y => (φ (π y)).toAdd) (g := fun y => ∑ i, PadicInt.toZMod (l i y.1) * (φ (π (z i))).toAdd)
      ((continuous_of_discreteTopology (f := fun y => (φ y).toAdd)).comp ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)) (continuous_finsetSum _ fun i _ =>
        (continuous_padicInt_toZMod₄.comp ((B.1 i).1.1.comp continuous_subtype_val)).mul continuous_const)) (fun j => congrArg Multiplicative.ofAdd (by simp [show ∀ i, l i (z j) = _ from fun i => (B.1 i).2.2 j, apply_ite]; rfl)) ⟨x, xU _⟩
    replace e : φ (π ⟨x, xU _⟩) = 1 := e.trans (congrArg Multiplicative.ofAdd (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (PadicInt.ker_toZMod.ge (w _ (B.1 i).1)) _))
    obtain ⟨⟨_, ⟨y, m⟩, rfl⟩, b⟩ := a (.ofAdd 1)
    obtain ⟨_, ⟨i, rfl⟩, o, d, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    refine one_ne_zero (α := ZMod p) (b.symm.trans ((congrArg φ (Subtype.ext ?_)).trans ((map_zpow φ _ i).trans (by rw [e, one_zpow]; rfl))))
    simp [π, (QuotientGroup.eq_one_iff o).2 d]
  have rs : ∀ {O O'} {l : Y.Q → ℤ_[p]}, IsOpenCharacteristicSubgroup O → O ≤ O' → IsZeroExtendedHom (Subgroup.zpowers x ⊔ O') l → ∃ m : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) m ∧ ∀ y ∈ Subgroup.zpowers x ⊔ O, m y = l y := fun {O O' l} c e h =>
    ⟨Set.indicator _ l, ⟨h.1.indicator (by simp [IsClopen.frontier_eq ⟨Subgroup.isClosed_of_isOpen _ (oU c), oU c⟩]), fun y => (Set.indicator_of_notMem · l), fun y a z b => by
      rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (mul_mem a b), h.2.2 y (sup_le_sup_left e _ a) z (sup_le_sup_left e _ b)]⟩, fun y => (Set.indicator_of_mem · l)⟩
  have lay : ∀ O, IsOpenCharacteristicSubgroup O → O ≤ O₀ → ∃ (N₀ : ℕ) (d : ℕ → ℕ → ℝ), (∀ a b, ∀ N ≥ N₀, (∀ y, y⁻¹ * ((s ^ a * t ^ b) ^ p ^ N) y ∈ O) ∧ IsGreatest {e | ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) l ∧ e = ‖l (((s ^ a * t ^ b) ^ p ^ N) x) - l x‖} (‖(p : ℤ_[p])‖ ^ N * d a b)) ∧
      (∀ a b n, d (a * n) (b * n) = ‖(n : ℤ_[p])‖ * d a b) ∧ (∀ a b c c', d a b ≤ max (d (c + a) (c' + b)) (d c c') ∧ d (c + a) (c' + b) ≤ max (d a b) (d c c')) ∧ (∀ ε > 0, ∃ a b, d a b < ε * max ‖(a : ℤ_[p])‖ ‖(b : ℤ_[p])‖) ∧ (d 0 1 = 0 → d 1 0 = 0) := fun O c le => by
    obtain ⟨h, z, l, sf, B⟩ := exists_surface_generators_dual_basis Y (oU c)
    obtain ⟨f, hf, e⟩ := rs c le hf
    rw [← e x (xU _)] at u
    obtain ⟨O', c', hO⟩ := exists_Cr_subset_of_isOpen Y (c.1.inter (isOpen_iInter_of_finite fun i => isOpen_lt (B.1 i).1.1.norm continuous_const)) ⟨O.one_mem, Set.mem_iInter.2 fun i =>
      (norm_eq_zero.2 (by simpa using (B.1 i).1.2.2 1 (one_mem _) 1 (one_mem _))).trans_lt (pow_pos pp.1 2)⟩
    have := normal_of_Cr c'
    let T : Submonoid (MulAut Y.Q) := ⟨⟨{k | Continuous k ∧ ∀ y, y⁻¹ * k y ∈ O'}, fun {a b} u v => ⟨u.1.comp v.1, fun y => by simpa [mul_assoc] using O'.mul_mem (v.2 y) (u.2 (b y))⟩⟩, continuous_id, by simp⟩
    obtain ⟨_, -, f1, g⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr c' ps.1)
    obtain ⟨i, rfl⟩ := g (proP_surfaceGroup Y) ps
    obtain ⟨_, -, f2, g⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr c' pt.1)
    obtain ⟨j, rfl⟩ := g (proP_surfaceGroup Y) pt
    have sT : s ^ p ^ (i + j) ∈ T := by rw [pow_add, pow_mul]; exact T.pow_mem ⟨continuous_coe_pow ps.1 _, f1⟩ _
    have tT : t ^ p ^ (i + j) ∈ T := by rw [pow_add, pow_mul']; exact T.pow_mem ⟨continuous_coe_pow pt.1 _, f2⟩ _
    generalize i + j = N at sT tT
    have ke : ∀ k ∈ T, IsOpenInvariant k (Subgroup.zpowers x ⊔ O) := fun k m => ⟨oU c, fun y => by rw [← mul_inv_cancel_left y (k y), Subgroup.mul_mem_cancel_right _ (Subgroup.mem_sup_right (hO (m.2 y)).1)]⟩
    let M : T →* Module.End ℤ_[p] (_ → ℤ_[p]) := Matrix.toLinAlgEquiv'.toMonoidHom.comp ⟨⟨fun k => mx l (Subtype.val ∘ z) k, B.one⟩, fun a b => B.mul a.2.1 (ke _ a.2) b⟩
    let v := fun i => l i x
    have mv : ∀ (k : T) i, M k v i = l i (k.1 x) := fun k i => ((B.z (isForm_comp_of_isOpenInvariant (B.1 i).1 k.2.1 (ke _ k.2)) x).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)).symm
    have nr : ∀ k, IsCloseToIdentity (‖(p : ℤ_[p])‖ ^ 2) (M k) := fun k => ⟨le_rfl, fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [show (M k w - w) i = ∑ j, l i ((z j).1⁻¹ * k.1 (z j)) * w j by
        rw [Pi.sub_apply, sub_eq_iff_eq_add', show w i = ∑ j, l i (z j) * w j by simp [show ∀ j, l i (z j) = _ from (B.1 i).2.2], ← Finset.sum_add_distrib]
        change ∑ j, l i (k.1 (z j)) * w j = _
        exact Finset.sum_congr rfl fun j _ => by rw [← add_mul, ← (B.1 i).1.2.2 _ (z j).2 _ (Subgroup.mem_sup_right (hO (k.2.2 _)).1), mul_inv_cancel_left]]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul _ _).trans_le (mul_le_mul (le_of_lt (Set.mem_iInter.1 (hO (k.2.2 _)).2 i)) (norm_le_pi_norm w j) (norm_nonneg _) r0)⟩
    have ub : ∀ m : Y.Q → ℤ_[p], ∀ w : Fin h ⊕ Fin h → ℤ_[p], ‖∑ i, w i * m (z i)‖ ≤ ‖w‖ := fun m w => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
      (norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (norm_le_pi_norm w i))
    have ev : ∀ (k : T) (m : Y.Q → ℤ_[p]), IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) m → m (k.1 x) - m x = ∑ i, (M k v - v) i * m (z i) := fun k m o => by
      rw [B.z o, B.z o x, ← Finset.sum_sub_distrib]; simp only [Pi.sub_apply, mv, sub_mul]; rfl
    have : Nonempty (Fin h) := ⟨⟨0, zero_lt_two.trans_le sf.1⟩⟩
    have gr : ∀ k : T, IsGreatest {e | ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O) l ∧ e = ‖l (k.1 x) - l x‖} ‖M k v - v‖ := fun k =>
      ⟨(IsGreatest.pi_norm (M k v - v)).1.elim fun i e => ⟨l i, (B.1 i).1, by rw [← e, ← mv]; rfl⟩, by rintro _ ⟨m, o, rfl⟩; rw [ev k m o]; exact ub _ _⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : T, σ.1 = s ^ p ^ N := ⟨⟨_, sT⟩, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ σ : T, σ.1 = t ^ p ^ N := ⟨⟨_, tT⟩, rfl⟩
    have c0 : Commute σ τ := Subtype.ext (by simpa [hσ, hτ] using (cm.pow_pow _ _).eq)
    have pN := pow_pos pp.1 N
    have hI := fun C => not_or.1 (not_exists.1 (H _ f N (ke _ sT) (ke _ tT) hf u) C)
    rw [← hσ, ← hτ] at hI
    refine ⟨N, fun a b => ‖M (σ ^ a * τ ^ b) v - v‖ / ‖(p : ℤ_[p])‖ ^ N, fun a b N' o => ?_, fun a b n => ?_, fun a b c c' => ?_, fun ε e => ?_, fun o => ?_⟩ <;> beta_reduce
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le o
      rw [show (s ^ a * t ^ b) ^ p ^ (N + n) = ((σ ^ a * τ ^ b) ^ p ^ n : T) by rw [pow_add, pow_mul, (cm.pow_pow a b).mul_pow, pow_right_comm s, pow_right_comm t, ← hσ, ← hτ]; rfl]
      refine ⟨fun y => (hO ((Subtype.prop _ : _ ∈ T).2 y)).1, ?_⟩
      convert gr _ using 1
      rw [map_pow, (IsCloseToIdentity.lin r0 _ (nr _) v).2, Nat.cast_pow, norm_pow, pow_add]; field_simp
    · rw [pow_mul, pow_mul, ← (c0.pow_pow a b).mul_pow, map_pow, (IsCloseToIdentity.lin r0 _ (nr _) v).2, mul_div_assoc]
    · rw [show σ ^ (c + a) * τ ^ (c' + b) = σ ^ c * τ ^ c' * (σ ^ a * τ ^ b) by rw [pow_add, pow_add, (c0.pow_pow a c').mul_mul_mul_comm]]
      generalize σ ^ c * τ ^ c' = κ
      have g : ∀ w, ‖M κ w‖ = ‖w‖ := fun w => ((nr _).le w).antisymm (le_of_not_gt fun o => by
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := M κ w) (y := -w) (by simpa using o.ne)
        rw [norm_neg, max_eq_right o.le, ← sub_eq_add_neg] at this
        nlinarith [(nr κ).2 w, (norm_nonneg _).trans_lt o, pow_lt_one₀ pp.1.le pp.2 two_ne_zero])
      simp only [max_div_div_right pN.le, div_le_div_iff_of_pos_right pN, map_mul M κ, Module.End.mul_apply]
      rw [← g (M (σ ^ a * τ ^ b) v - v), map_sub]
      generalize M κ (M (σ ^ a * τ ^ b) v) = A, M κ v = C
      exact ⟨by simpa only [sub_add_sub_cancel, norm_sub_rev v C] using IsUltrametricDist.norm_add_le_max (A - v) (v - C), by simpa only [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max (A - C) (C - v)⟩
    · obtain ⟨a, w⟩ := not_forall.1 (hI (ε * ‖(p : ℤ_[p])‖ ^ N)⁻¹).1
      obtain ⟨b, w⟩ := not_forall.1 w
      obtain ⟨m, o, y⟩ := (gr (σ ^ a * τ ^ b)).1
      exact ⟨a, b, by rw [div_lt_iff₀ pN, mul_right_comm, ← inv_mul_lt_iff₀ (by positivity), y]; exact lt_of_not_ge fun g => w ⟨m, o, g⟩⟩
    simp only [pow_zero, pow_one, one_mul, mul_one, div_eq_zero_iff, pN.ne', or_false, norm_eq_zero, sub_eq_zero] at o ⊢
    obtain ⟨P, e, p1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (mx l (Subtype.val ∘ z) τ).charpoly_monic.ne_zero 1
    rw [dvd_iff_isRoot] at p1
    obtain ⟨S, b, g⟩ := exists_separable_annihilator_pb_pow ht.1 (s1 p Y s t q hs hq ht cm ps pt) (pow_ne_zero N hp.1.ne_zero) (ke _ tT)
    have k0 := (Eo_aeval_pb_iff_aeval_matrix B τ.2.1 (ke _ τ.2) _).2 (t2_lin (d := 1) (F := ((X - 1) * P).map (zC p)) (fun _ => (one_mul _).symm) b ((Eo_aeval_pb_iff_aeval_matrix B τ.2.1 (ke _ τ.2) _).1 (hτ ▸ g)) (c := rootMultiplicity 1 (mx l (Subtype.val ∘ z) τ).charpoly + 1)
      (((Matrix.charpoly_map _ (zC p)).trans (congrArg (Polynomial.map (zC p)) e)).dvd.trans (by
        rw [← Polynomial.map_pow, mul_pow]; exact Polynomial.map_dvd _ (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (dvd_pow_self P (Nat.succ_ne_zero _))))) (by simp))
    obtain ⟨m, a, y⟩ := (gr σ).1
    let μ := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • m ∘ ⇑(τ.1 ^ i)
    have m1 : IsZeroExtendedHom _ μ := Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_comp_of_isOpenInvariant a (continuous_coe_pow τ.2.1 i) ((ke _ τ.2).pow i))))
    have m2 : μ ∘ τ.1 = μ := _root_.funext fun w => zC_injective (by simpa [μ, mul_sub, sub_eq_zero, aeval_eq_sum_range (p := P.map _), natDegree_map_eq_of_injective zC_injective, pb_pow₂] using congrFun (k0 _ (isForm_padicComplex_comp a)) w)
    have m3 : ∀ k : T, Commute τ k → μ (k.1 x) = P.eval 1 * m (k.1 x) := fun k w => by
      simp only [μ, eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (sub_left_injective (b := m x) ((ev (τ ^ i * k) m a).trans (Eq.trans ?_ (ev k m a).symm)))
      rw [(w.pow_left i).eq, map_mul, map_pow, Module.End.mul_apply, Module.End.pow_apply, Function.iterate_fixed o]
    by_contra w
    have w0 := norm_pos_iff.2 (sub_ne_zero.2 w)
    refine (hI (‖P.eval 1‖ * ‖M σ v - v‖)⁻¹).2 ⟨μ, m1, m2, fun n => (le_inv_mul_iff₀ (mul_pos (norm_pos_iff.2 p1) w0)).2 ?_⟩
    rw [show μ ((σ.1 ^ n) x) = _ from m3 (σ ^ n) (c0.symm.pow_right n), show μ x = _ from m3 1 (.one_right _), ← mul_sub, norm_mul, mul_assoc, mul_comm ‖_ - v‖]
    refine mul_le_mul_of_nonneg_left (le_of_not_gt fun lt => ?_) (norm_nonneg _)
    have := (ub m _).trans_lt ((IsCloseToIdentity.lin r0 n (nr σ) v).1.trans_lt (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt lt) ((div_lt_one pp.1).2 (by nlinarith))))
    refine (max_lt lt ((norm_neg _).trans_lt this)).not_ge (le_of_eq_of_le ?_ (IsUltrametricDist.norm_add_le_max _ _))
    rw [y, ← norm_mul, ev σ m a, show m _ - m ((1 : T).1 x) = _ from ev (σ ^ n) m a, map_pow]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  choose! N d h1 h2 h3 h4 h5 using lay
  have ci : ∀ {O O' : Subgroup Y.Q}, IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → IsOpenCharacteristicSubgroup (O ⊓ O') := fun a b => ⟨a.1.inter b.1, fun k c y m => ⟨a.2 k c y m.1, b.2 k c y m.2⟩⟩
  have bd : ∀ {O O'}, IsOpenCharacteristicSubgroup O → O ≤ O₀ → O ≤ O' → ∀ a b, ∀ n ≥ N O, ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom (Subgroup.zpowers x ⊔ O') l → ‖l (((s ^ a * t ^ b) ^ p ^ n) x) - l x‖ ≤ ‖(p : ℤ_[p])‖ ^ n * d O a b := fun c e e' a b n o l w => by
    obtain ⟨m, y, z⟩ := rs c e' w
    exact (h1 _ c e a b n o).2.2 ⟨m, y, by rw [z x (xU _), z _ (by simpa using mul_mem (xU _) (Subgroup.mem_sup_right ((h1 _ c e a b n o).1 x)))]⟩
  have mo : ∀ {O O'}, IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O ≤ O' → O' ≤ O₀ → ∀ a b, d O' a b ≤ d O a b := fun {O O'} c c' e e' a b => (h1 _ c' e' a b _ (le_max_right (N O) _)).2.1.elim fun l w =>
    le_of_mul_le_mul_left (w.2.trans_le (bd c (e.trans e') e a b _ (le_max_left _ _) l w.1)) (pow_pos pp.1 _)
  have d0 : ∀ {O}, IsOpenCharacteristicSubgroup O → O ≤ O₀ → ∀ a b, 0 ≤ d O a b := fun c e a b => (h1 _ c e a b _ le_rfl).2.1.elim fun l w => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans_eq w.2.symm) (pow_pos pp.1 _)
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ O, IsOpenCharacteristicSubgroup O → O ≤ O₀ → ∀ ε > 0, ∃ b, d O (p ^ e) b < ε := by
    by_cases w : ∀ O, IsOpenCharacteristicSubgroup O → O ≤ O₀ → d O 0 1 = 0
    · exact ⟨0, fun O c e ε o => ⟨0, by rwa [pow_zero, h5 O c e (w O c e)]⟩⟩
    push Not at w
    obtain ⟨O₁, c₁, e₁, w⟩ := w
    replace w := (d0 c₁ e₁ 0 1).lt_of_ne' w
    have k0 := d0 c₁ e₁ 1 0
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (div_pos w (add_pos_of_nonneg_of_pos k0 w)) pp.2
    rw [lt_div_iff₀ (by positivity)] at he
    refine ⟨e, fun O' c' e' ε o => ?_⟩
    have c := ci c' c₁
    have le := inf_le_left.trans (b := O') (a := O' ⊓ O₁) e'
    obtain ⟨a, b, y⟩ := h4 _ c le _ (lt_min o w)
    have pe := pow_pos pp.1 e
    have a0 := norm_nonneg (a : ℤ_[p])
    have z : ‖(p : ℤ_[p])‖ ^ e * max ‖(a : ℤ_[p])‖ ‖(b : ℤ_[p])‖ ≤ ‖(a : ℤ_[p])‖ := (le_total ‖(b : ℤ_[p])‖ ‖(a : ℤ_[p])‖).elim (fun g => by rw [max_eq_left g]; exact mul_le_of_le_one_left a0 (pow_le_one₀ pp.1.le pp.2.le)) fun g => by
      have := (h3 _ c₁ e₁ 0 b a 0).1
      rw [max_eq_right g] at y ⊢
      rw [show d O₁ 0 b = _ by simpa only [zero_mul, one_mul] using h2 _ c₁ e₁ 0 1 b, show d O₁ a 0 = _ by simpa only [zero_mul, one_mul] using h2 _ c₁ e₁ 1 0 a, add_zero, zero_add] at this
      have := (le_max_iff.1 this).resolve_left (((mo c c₁ inf_le_right e₁ a b).trans_lt (y.trans_le (by rw [mul_comm]; gcongr; exact min_le_right _ _))).not_ge)
      exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left this pe.le, mul_le_mul_of_nonneg_left he.le a0, mul_nonneg a0 (mul_pos pe w).le]) w
    have a1 := (mul_pos pe ((mul_pos_iff_of_pos_left (lt_min o w)).1 ((d0 c le a b).trans_lt y))).trans_le z
    obtain ⟨γ, g⟩ := padicInt_dvd_of_norm_le (a := a) (b := b * p ^ e) (le_trans (by rw [norm_mul, norm_pow, mul_comm]; gcongr; exact le_max_right _ _) z)
    obtain ⟨n, v⟩ := PadicInt.denseRange_natCast.exists_mem_open (s := {v : ℤ_[p] | ‖v - γ‖ * d (O' ⊓ O₁) 0 1 < ε}) (isOpen_lt (by fun_prop) continuous_const) ⟨γ, by simpa⟩
    refine ⟨n, (mo c c' inf_le_left e' _ _).trans_lt (lt_of_mul_lt_mul_left ?_ a0)⟩
    have i1 : d (O' ⊓ O₁) (a * p ^ e) (b * p ^ e) < ‖(a : ℤ_[p])‖ * ε := by
      rw [h2 _ c le, Nat.cast_pow, norm_pow]
      exact (mul_lt_mul_of_pos_left y pe).trans_le (by rw [mul_left_comm, mul_comm]; exact mul_le_mul z (min_le_left _ _) (lt_min o w).le a0)
    have i2 : ∀ j : ℕ, ‖(j : ℤ_[p])‖ = ‖(a * (n - γ) : ℤ_[p])‖ → d (O' ⊓ O₁) 0 j < ‖(a : ℤ_[p])‖ * ε := fun j i => by
      rw [show d _ 0 j = _ by simpa only [zero_mul, one_mul] using h2 _ c le 0 1 j, i, norm_mul, mul_assoc]; exact mul_lt_mul_of_pos_left v a1
    rw [← h2 _ c le, mul_comm _ a]
    rcases le_total (n * a) (b * p ^ e) with i | i <;> obtain ⟨j, i⟩ := Nat.exists_eq_add_of_le' i <;> have i' := congrArg (Nat.cast (R := ℤ_[p])) i <;> push_cast at i'
    · exact (h3 _ c le _ _ 0 j).1.trans_lt (max_lt (by rwa [zero_add, ← i]) (i2 j ((norm_neg _).symm.trans (congrArg _ (by linear_combination i' - g)))))
    · exact (by simpa only [zero_add, ← i] using (h3 _ c le (a * p ^ e) (b * p ^ e) 0 j).2 : _ ≤ _).trans_lt (max_lt i1 (i2 j (congrArg _ (by linear_combination -i' - g))))
  have := iInf_neBot_of_directed (f := fun z : {z : Subgroup Y.Q × ℝ // IsOpenCharacteristicSubgroup z.1 ∧ z.1 ≤ O₀ ∧ 0 < z.2} => 𝓟 {b | d z.1.1 (p ^ e) b < z.1.2}) (fun ⟨a, u⟩ ⟨b, v⟩ => ⟨⟨(a.1 ⊓ b.1, min a.2 b.2), ci u.1 v.1, inf_le_left.trans u.2.1, lt_min u.2.2 v.2.2⟩,
    principal_mono.2 fun _ o => (mo (ci u.1 v.1) u.1 inf_le_left u.2.1 _ _).trans_lt (lt_min_iff.1 o).1, principal_mono.2 fun _ o => (mo (ci u.1 v.1) v.1 inf_le_right v.2.1 _ _).trans_lt (lt_min_iff.1 o).2⟩)
    fun z => principal_neBot_iff.2 (he _ z.2.1 z.2.2.1 _ z.2.2.2)
  obtain ⟨𝒰, w⟩ := Ultrafilter.exists_le _ (h := this)
  obtain ⟨k, hk, lim⟩ := exists_hasMultiplier_limit 𝒰 (fun b => s ^ p ^ e * t ^ b) (q := q ^ p ^ e) fun b => by simpa using multiplier_Hm_mul (hasMultiplier_pow hs (p ^ e)) (hasMultiplier_pow ht b)
  refine hq ((isOfFinOrder_multiplier_of_fixes_class fn wl hk c₀ hf u fun O c => ⟨p ^ N (O ⊓ O₀), pow_ne_zero _ hp.1.ne_zero, fun l o => ⟨fun y => (O.isClosed_of_isOpen c.1).mem_of_tendsto ((lim _ y).const_mul y⁻¹)
    (.of_forall fun b => ((h1 _ (ci c c₀) inf_le_right _ b _ le_rfl).1 y).1), sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε i => le_of_tendsto (((o.1.tendsto _).comp (lim _ x)).sub_const _).norm ?_))⟩⟩).of_pow (pow_ne_zero e hp.1.ne_zero))
  filter_upwards [le_principal_iff.1 (w.trans (iInf_le _ ⟨(O ⊓ O₀, ε), ci c c₀, inf_le_right, i⟩))] with b y
  exact (bd (ci c c₀) inf_le_right inf_le_left _ b _ le_rfl l o).trans ((mul_le_of_le_one_left (d0 (ci c c₀) inf_le_right _ _) (pow_le_one₀ pp.1.le pp.2.le)).trans (y.le.trans_eq (zero_add _).symm))
end ProPGrothendieck.SO.C

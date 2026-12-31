import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.DerivedGroup.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero

noncomputable section
namespace ProPGrothendieck.SO.F
open Module Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P MulAut
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k g : MulAut Y.Q} {f v : Y.Q → ℂ_[p]}
theorem mul_conj_mul_inv_eq_conj_apply (k : MulAut Y.Q) (u) : k * conj u * k⁻¹ = conj (k u) := by ext; simp
theorem fd_fn {K : Subgroup (MulAut Y.Q)} (m : k ∈ K) {j} (h : v ∈ Fn p K j) : ((pb k - 1) ^ j) v = 0 := by
  induction j generalizing v with
  | zero => exact h
  | succ j i => exact i (mem_differenceFiltration_succ.1 h k m)
theorem pullback_fixed_of_unipotent_of_log_eq_zero (j : ℕ) (h : ((pb k - 1) ^ (j + 1)) v = 0) (z : lg k v = 0) : (pb k - 1) v = 0 := by
  induction j with
  | zero => simpa using h
  | succ j i =>
    have := congrArg ⇑((pb k - 1) ^ j) ((fd_log h).symm.trans z)
    rw [Finset.sum_range_succ', LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun i _ => by
      rw [LinearMap.smul_apply, map_smul, ← End.mul_apply, ← pow_add, show j + (i + 1 + 1) = i + (j + 1 + 1) by omega, pow_add (pb k - 1), End.mul_apply, h, map_zero, smul_zero]] at this
    exact i (by simpa [-map_sub, -LinearMap.sub_apply, pow_succ] using this)
theorem fd_rel {W : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {r : End ℂ_[p] (Y.Q → ℂ_[p])} {A B : End ℂ_[p] W} {A' B'} (a : ∀ v f, r f = v.1 → (A v).1 = r (A' f)) (b : ∀ v f, r f = v.1 → (B v).1 = r (B' f)) (v f) (h : r f = v.1) :
    ((A * B - B * A) v).1 = r (br A' B' f) := (congrArg₂ (· - ·) (a _ _ (b v f h).symm) (b _ _ (a v f h).symm)).trans (map_sub r _ _).symm
theorem linearCombination_log_apply {W : Submodule ℂ_[p] (Y.Q → ℂ_[p])} {L : MulAut Y.Q → End ℂ_[p] W} (e : ∀ k ∈ fdM Y, ∀ f, (L k f).1 = lg k f) {d : MulAut Y.Q →₀ ℂ_[p]} (h : ∀ k ∈ d.support, k ∈ fdM Y) (f) : (Finsupp.linearCombination ℂ_[p] L d f).1 = lw d f := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun k m => congrArg (d k • ·) (e k (h k m) f)
variable (U) in
def fdV : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {v | (∃ c f, lgP U c f ∧ fdR U f = f ∧ fdR (⁅U, U⁆ : Subgroup Y.Q) f = v) ∧ (∀ y ∈ ⁅U, U⁆, ∀ z ∈ ⁅U, U⁆, v (y * z) = v y + v z) ∧ ∃ j, v ∈ Fn p (U.map conj) j}
  zero_mem' := ⟨⟨0, 0, ⟨continuous_const, fun l _ _ => (SurfaceGroupOuterActions.iteratedDifferenceLinearMap l).map_zero⟩, map_zero _, map_zero _⟩, by simp, 0, rfl⟩
  add_mem' := fun ⟨⟨c, f, a1, a2, a3⟩, a4, j, a5⟩ ⟨⟨c', f', b1, b2, b3⟩, b4, j', b5⟩ => ⟨⟨c + c', f + f', ⟨a1.1.add b1.1, fun l u v => by
    rw [SurfaceGroupOuterActions.A.a2_add, (logarithmCondition_mono a1 le_rfl le_self_add).2 l u v, (logarithmCondition_mono b1 le_rfl le_add_self).2 l u v, add_zero]⟩, by rw [map_add, a2, b2], by rw [map_add, a3, b3]⟩,
    fun y m z n => by simp only [Pi.add_apply, a4 y m z n, b4 y m z n]; ring, j + j', add_mem (monotone_differenceFiltration le_self_add a5) (monotone_differenceFiltration le_add_self b5)⟩
  smul_mem' := fun t _ ⟨⟨c, f, a1, a2, a3⟩, a4, j, a5⟩ => ⟨⟨c, t • f, ⟨a1.1.const_smul t, fun l u v => ((SurfaceGroupOuterActions.iteratedDifferenceLinearMap l).map_smul t f).trans ((congrArg (t • ·) (a1.2 l u v)).trans (smul_zero t))⟩, by rw [map_smul, a2], by rw [map_smul, a3]⟩,
    fun y m z n => by simp only [Pi.smul_apply, a4 y m z n, smul_add], j, Submodule.smul_mem _ t a5⟩
theorem fd_v0 (h : v ∈ fdV U) {y} (m : y ∉ ⁅U, U⁆) : v y = 0 := let ⟨⟨_, _, _, _, e⟩, _⟩ := h; e ▸ Set.indicator_of_notMem m _
theorem additive_inv_and_one_of_mem_commutator (h : v ∈ fdV U) {y} (m : y ∈ ⁅U, U⁆) : v y⁻¹ = -v y ∧ v 1 = 0 := by
  have a := h.2.1 y m _ (inv_mem m)
  have b := h.2.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_inv_cancel] at a; rw [mul_one] at b
  exact ⟨by linear_combination -a - b, by linear_combination -b⟩
variable (cr : IsOpenCharacteristicSubgroup U)
include cr
theorem apply_mem_iff_mem_subgroup (k) (m : k ∈ fdM Y) (y) : k y ∈ (U : Set Y.Q) ↔ y ∈ (U : Set Y.Q) := (C.Ke_of_Cr cr m.1).2 y
theorem apply_mem_commutator_iff (k) (m : k ∈ fdM Y) (y) : k y ∈ ((⁅U, U⁆ : Subgroup Y.Q) : Set Y.Q) ↔ y ∈ ((⁅U, U⁆ : Subgroup Y.Q) : Set Y.Q) := by
  have {k} (m : k ∈ fdM Y) : ⁅U, U⁆ ≤ ⁅U, U⁆.comap k.toMonoidHom := Subgroup.commutator_le.2 fun a s b t => by
    rw [Subgroup.mem_comap, map_commutatorElement]; exact Subgroup.commutator_mem_commutator (cr.2 k m.1 a s) (cr.2 k m.1 b t)
  exact ⟨fun o => by simpa using this (inv_mem m) o, fun o => this m o⟩
theorem derivedGroup_functions_le : fdV U ≤ fdG Y := fun _ ⟨⟨c, f, a, _, e⟩, _⟩ => (exists_subspace_mem_iff cr c).elim fun _ w => ⟨_, w.1.r (apply_mem_commutator_iff cr), f, (w.2 f).2 a, e⟩
theorem log_mem_additiveFunctions (k) (m : k ∈ fdM Y) (v) (h : v ∈ fdV U) : lg k v ∈ fdV U := by
  have t := fd_t (fd_gc (derivedGroup_functions_le cr h)) m
  have c := fd_gc (derivedGroup_functions_le cr h)
  obtain ⟨⟨c, f, a1, a2, a3⟩, a4, j, a5⟩ := h
  obtain ⟨W, w, e⟩ := exists_subspace_mem_iff cr c
  have n {k} (m : k ∈ fdM Y) (h) (o : h ∈ U.map conj) : k * h * k⁻¹ ∈ U.map conj := o.elim fun u o => ⟨_, cr.2 k m.1 u o.1, o.2 ▸ (mul_conj_mul_inv_eq_conj_apply k u).symm⟩
  refine ⟨⟨c, _, (e _).1 (w.lg k m f ((e f).2 a1)), by rw [← log_restrict_comm (apply_mem_iff_mem_subgroup cr) m, a2], by rw [← log_restrict_comm (apply_mem_commutator_iff cr) m, a3]⟩, fun y s z r => tendsto_nhds_unique (tendsto_pi_nhds.1 t _) (((tendsto_pi_nhds.1 t y).add (tendsto_pi_nhds.1 t z)).congr fun n => ?_),
    j, fd_cl (isClosed_differenceFiltration j) ‹_› m fun i => sub_mem (normality_property (Subgroup.mem_normalizer_iff.2 fun h => ⟨n (pow_mem m i) h, fun o => by simpa [mul_assoc] using n (inv_mem (pow_mem m i)) _ o⟩) a5) a5⟩
  simp [fdQ, LinearMap.funLeft_apply, a4 y s z r, a4 _ ((apply_mem_commutator_iff cr _ (pow_mem m (p ^ n)) y).2 s) _ ((apply_mem_commutator_iff cr _ (pow_mem m (p ^ n)) z).2 r)]; ring
theorem additive_conj_of_mem_commutator (h : v ∈ fdV U) {t} (m : t ∈ ⁅U, U⁆) (y) : v (t * y * t⁻¹) = v y := by
  by_cases o : y ∈ ⁅U, U⁆
  · rw [h.2.1 _ (mul_mem m o) _ (inv_mem m), h.2.1 _ m _ o, (additive_inv_and_one_of_mem_commutator h m).1]; ring
  · exact (fd_v0 h (mt (apply_mem_commutator_iff cr _ (fd_in Y t) y).1 o)).trans (fd_v0 h o).symm
theorem continuous_log_conj_apply (h : v ∈ fdV U) (y) : Continuous fun u : U => lg (conj u.1) v y := by
  classical
  obtain ⟨⟨c, f, a1, a2, rfl⟩, a4, j, a5⟩ := h
  have ct (i : ℕ) : Continuous fun z : Y.Q × Y.Q => ((pb (conj z.1) - 1) ^ i) f z.2 := by
    induction i with
    | zero => exact a1.1.comp continuous_snd
    | succ i ih => exact ((ih.comp (show Continuous fun z : Y.Q × Y.Q => (z.1, z.1 * z.2 * z.1⁻¹) by fun_prop)).sub ih).congr fun z => by rw [pow_succ']; rfl
  refine (continuous_finsetSum (Finset.range j) fun i _ => Continuous.const_smul (Continuous.if_const (y ∈ ⁅U, U⁆) ((ct (i + 1)).comp (continuous_subtype_val.prodMk (continuous_const (y := y)))) (continuous_const (y := 0))) ((-1) ^ i / (i + 1) : ℂ_[p])).congr fun u => ?_
  rw [fd_log (fd_fn (Subgroup.mem_map_of_mem conj u.2) a5), LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, ← map_sub_one_pow_apply_of_semiconj _ fun f => (pullback_restrict_comm (apply_mem_commutator_iff cr) (fd_in Y u) f).symm]
  simp [fdR, Set.indicator_apply]
theorem fd_key (h : v ∈ fdV U) (y) : ∃ l, IsZeroExtendedHom U l ∧ ∀ u ∈ U, lg (conj u) v y = l u ∧ ∀ g ∈ fdM Y, br (lg (conj u)) (lg g) v y = lg g l u := by
  have G := derivedGroup_functions_le cr h
  obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ cr.1 (continuous_log_conj_apply cr h y) fun u w => congrFun (fd_ad G (fd_in Y w) (fd_in Y u) fun N => funext fun y => by
      have : (u * w) ^ N * (u ^ N * w ^ N)⁻¹ ∈ commutator U := Abelianization.ker_of U ▸ (show Abelianization.of _ = 1 by simp [mul_pow])
      refine Eq.trans (congrArg v ?_) (additive_conj_of_mem_commutator cr h (U.map_subtype_commutator.le (Subgroup.mem_map_of_mem U.subtype this)) _)
      rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
      simp [-map_pow, -map_mul, mul_assoc]) y
  refine ⟨l, l1, fun u m => ⟨(l2 ⟨u, m⟩).symm, fun g o => .symm (Tendsto.limUnder_eq ((tendsto_pi_nhds.1 (tendsto_log_conj_sub_bracket G o (fd_in Y u)) y).congr fun n => ?_))⟩⟩
  rw [mul_conj_mul_inv_eq_conj_apply, l2 ⟨u, m⟩, l2 ⟨_, cr.2 _ (pow_mem o (p ^ n)).1 u m⟩]; rfl
theorem fd_bi {I : Type} {z : I → U} (hz : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ i, l (z i) = 0) → l = 0) (h : v ∈ fdV U) (i : ∀ u ∈ U, lg (conj u) v = 0) (o : ∀ a b, v ⁅(z a).1, (z b).1⁆ = 0) : v = 0 := by
  obtain ⟨j, a5⟩ := h.2.2
  have iv (u : U) y : v (conj u.1 y) = v y := sub_eq_zero.1 (congrFun (pullback_fixed_of_unipotent_of_log_eq_zero j (fd_fn (Subgroup.mem_map_of_mem conj u.2) (monotone_differenceFiltration j.le_succ a5)) (i u u.2)) y)
  have cm (u w : U) := Subgroup.commutator_mem_commutator u.2 w.2
  have k (u : U) (e : ∀ b, v ⁅u.1, (z b).1⁆ = 0) (w : U) : v ⁅w.1, u.1⁆ = 0 := by
    obtain ⟨c, f, a1, -, a3⟩ := h.1
    obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ cr.1 (f := fun w => v ⁅u.1, w.1⁆) ((a1.1.comp (show Continuous fun w : U => u.1 * w.1 * u.1⁻¹ * w.1⁻¹ by fun_prop)).congr fun w => a3 ▸ (Set.indicator_of_mem (cm u w) f).symm) fun w w' => by
      rw [← iv w ⁅u.1, w'.1⁆, ← h.2.1 _ (cm u w) _ ((apply_mem_commutator_iff cr _ (fd_in Y w) _).2 (cm u w'))]
      simp [commutatorElement_def, mul_assoc]
    rw [← commutatorElement_inv, (additive_inv_and_one_of_mem_commutator h (cm u w)).1, ← l2, hz l l1 fun b => (l2 _).trans (e b)]; simp
  refine funext fun y => (em (y ∈ ⁅U, U⁆)).elim (fun m => ?_) (fd_v0 h)
  induction m using Subgroup.closure_induction with
  | mem _ m => obtain ⟨a, s, b, t, rfl⟩ := m; exact k ⟨b, t⟩ (fun c => k _ (o c) _) ⟨a, s⟩
  | one => exact (additive_inv_and_one_of_mem_commutator h (one_mem _)).2
  | mul a b s t u w => rw [h.2.1 a s b t, u, w]; simp
  | inv a s u => rw [(additive_inv_and_one_of_mem_commutator h s).1, u]; simp
end ProPGrothendieck.SO.F

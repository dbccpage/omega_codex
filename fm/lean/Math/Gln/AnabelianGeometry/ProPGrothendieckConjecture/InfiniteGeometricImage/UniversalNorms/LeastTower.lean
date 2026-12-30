import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TowerStep
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {V V' : Subgroup Y.Q}
theorem form_indicator_of_le₂ {A : Type} [AddGroup A] [TopologicalSpace A] {m : Y.Q → A} (a : IsZeroExtendedHom V m) (o : IsOpen (V' : Set Y.Q)) (le : V' ≤ V) : IsZeroExtendedHom V' ((V' : Set Y.Q).indicator m) :=
  ⟨a.1.indicator fun y hy => by rw [IsClopen.frontier_eq ⟨V'.isClosed_of_isOpen o, o⟩] at hy; exact hy.elim, fun _ n => Set.indicator_of_notMem n _, fun u hu v hv => by
    rw [Set.indicator_of_mem (show u * v ∈ (V' : Set Y.Q) from mul_mem hu hv), Set.indicator_of_mem (show u ∈ (V' : Set Y.Q) from hu), Set.indicator_of_mem (show v ∈ (V' : Set Y.Q) from hv), a.2.2 _ (le hu) _ (le hv)]⟩
theorem t0_nr (o : IsOpen (V : Set Y.Q)) {m : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V m) (k : ∀ b ∈ X V, m b = 0) {C : ℝ} (B : ∀ v ∈ V, ‖m v‖ ≤ C) {z} (hz : z ∈ FrattiniTowerStep X V 1) : ‖m z‖ ≤ (p : ℝ)⁻¹ * C := by
  classical
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  let Ψ : (Fin h ⊕ Fin h → ℤ_[p]) →+ ℂ_[p] :=
    { toFun := fun c => ∑ i, zC p (c i) * m (x i), map_zero' := by simp, map_add' := fun c d => by simp [add_mul, Finset.sum_add_distrib] }
  let red : (Fin h ⊕ Fin h → ℤ_[p]) →+ (Fin h ⊕ Fin h → ZMod p) :=
    { toFun := fun c i => PadicInt.toZMod (c i), map_zero' := by ext; simp, map_add' := fun c d => by ext; simp }
  let W : Submodule (ZMod p) (Fin h ⊕ Fin h → ZMod p) := AddSubgroup.toZModSubmodule p (Ψ.ker.map red)
  have hm : ∀ y, m y = Ψ fun i => l i y := fun y => b.2 m a y
  have C0 : 0 ≤ C := (norm_nonneg _).trans (B 1 (one_mem _))
  have bd : ∀ c, ‖Ψ c‖ ≤ C := fun c => by
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg C0 fun i _ => ?_ : ‖∑ i, zC p (c i) * m (x i)‖ ≤ C)
    rw [norm_mul, norm_zC]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (B _ (x i).2)
  by_cases w : red (fun i => l i z) ∈ W
  · obtain ⟨κ, hκ, e⟩ := w
    have dv : ∀ i, ∃ d, l i z - κ i = p * d := fun i => by
      have : l i z - κ i ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
    choose d hd using dv
    have q : m z = zC p p * Ψ d := by
      have r : (fun i => l i z) = κ + fun i => p * d i := funext fun i => by simp [← hd]
      rw [hm, r, map_add, show Ψ κ = 0 from hκ, zero_add]
      simp [Ψ, Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type]
    rw [q, norm_mul, norm_zC, PadicInt.norm_p]
    exact mul_le_mul_of_nonneg_left (bd d) (by positivity)
  · obtain ⟨g, g1, g2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem w inferInstance
    refine absurd ((t0_mem.1 hz).2 (fun y => g (red fun i => l i y)) ⟨?_, fun y n => ?_, fun u hu v hv => ?_⟩ fun b' hb => ?_) g1
    · exact (continuous_of_discreteTopology (f := g)).comp (continuous_pi fun i => continuous_padicInt_toZMod₄.comp (b.1 i).1.1)
    · show g (red fun i => l i y) = 0
      rw [show (fun i => l i y) = 0 from funext fun i => (b.1 i).1.2.1 y n, map_zero, map_zero]
    · show g (red fun i => l i (u * v)) = g (red fun i => l i u) + g (red fun i => l i v)
      rw [show (fun i => l i (u * v)) = (fun i => l i u) + fun i => l i v from funext fun i => (b.1 i).1.2.2 u hu v hv, map_add, map_add]
    · exact (Submodule.eq_bot_iff _).1 g2 _ ⟨_, ⟨_, (hm b').symm.trans (k b' hb), rfl⟩, rfl⟩
theorem norm_le_of_mem_frattiniTowerStep (T : IsSubgroupTower X) (o : IsOpen (V : Set Y.Q)) {m : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V m) (k : ∀ b ∈ X V, m b = 0) {C : ℝ} (B : ∀ v ∈ V, ‖m v‖ ≤ C) (j : ℕ) : ∀ z ∈ FrattiniTowerStep X V j, ‖m z‖ ≤ (p : ℝ)⁻¹ ^ j * C := by
  induction j with
  | zero => exact fun z hz => by simpa using B z hz
  | succ j q =>
    intro z hz
    rw [t0_s] at hz
    have oj := t0_op (X := X) o j
    have i : ∀ {v}, v ∈ FrattiniTowerStep X V j → (FrattiniTowerStep X V j : Set Y.Q).indicator m v = m v := fun {v} hv => Set.indicator_of_mem hv _
    have xj := fun b (hb : b ∈ X (FrattiniTowerStep X V j)) => (((T.1 _ oj).1 b).1 hb).1
    have := t0_nr oj (form_indicator_of_le₂ a oj (t0_le j)) (fun b hb => (i (xj b hb)).trans (k b ((T.1 V o).2 _ (t0_le j) oj hb))) (fun v hv => (i hv).symm ▸ q v hv) hz
    rwa [i (t0_le1 hz), ← mul_assoc, ← pow_succ'] at this
theorem t0_in (T : IsSubgroupTower X) (o : IsOpen (V : Set Y.Q)) {y} (h : ∀ j, y ∈ FrattiniTowerStep X V j) : y ∈ X V := ((T.1 V o).1 y).2 ⟨h 0, fun m a k => by
  obtain ⟨C, B⟩ := isCompact_univ.exists_bound_of_continuousOn a.1.continuousOn
  have t : Filter.Tendsto (fun j : ℕ => (p : ℝ)⁻¹ ^ j * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt))).mul_const C
  exact norm_le_zero_iff.1 (ge_of_tendsto' t fun j => norm_le_of_mem_frattiniTowerStep T o a k (fun v _ => B v trivial) j y (h j))⟩
theorem le_tower_of_le_open (T : IsSubgroupTower X) (o : IsOpen (V : Set Y.Q)) {U : Subgroup Y.Q} (u : IsOpen (U : Set Y.Q)) (le : FrattiniTowerIntersection X V ≤ U) : FrattiniTowerIntersection X V ≤ X U := by
  obtain ⟨i, hi⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' (V := fun i => (FrattiniTowerStep X V i : Set Y.Q)) (antitone_nat_of_succ_le fun i => frattiniTowerStep_succ_le i).directed_ge
    (fun i => ((FrattiniTowerStep X V i).isClosed_of_isOpen (t0_op o i)).isCompact) (fun i => (FrattiniTowerStep X V i).isClosed_of_isOpen (t0_op o i)) (U := U)
    fun y m => u.mem_nhds (le (Subgroup.mem_iInf.2 (Set.mem_iInter.1 m)))
  exact fun y m => (T.1 U u).2 _ hi (t0_op o i) (t0_in T (t0_op o i) fun j => t0_ad V i j ▸ Subgroup.mem_iInf.1 m (j + i))
theorem t0_of : T0 := fun p _ Y X O T o => ⟨fun i => ⟨t0_op o i, t0_s O i ▸ t0_x1 fun b hb => (((T.1 _ (t0_op o i)).1 b).1 hb).1, frattiniTowerStep_succ_le i, fun k c ks e => t0_mp o c ks e i⟩, fun U u le => le_tower_of_le_open T o u le,
  fun y m n n0 h => Subgroup.mem_iInf.2 fun i => i.rec m fun i q => t0_s O i ▸ t0_x1 (fun b hb => (((T.1 _ (t0_op o i)).1 b).1 hb).1) (((T.1 _ (t0_op o i)).1 y).2 ⟨q, fun l a k => by
    have := (u_n a q n).symm.trans (k _ (le_tower_of_le_open T o (t0_op o i) (iInf_le _ i) h))
    exact (smul_eq_zero.1 this).resolve_left n0⟩)⟩
def t0_X (U : Subgroup Y.Q) : Subgroup Y.Q where
  carrier := {y ∈ U | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l y = 0}
  mul_mem' := fun {a b} u v => ⟨mul_mem u.1 v.1, fun l h => by rw [h.2.2 _ u.1 _ v.1, u.2 l h, v.2 l h, add_zero]⟩
  one_mem' := ⟨one_mem _, fun l h => t0_one h⟩
  inv_mem' := fun {a} u => ⟨inv_mem u.1, fun l h => by simpa [t0_one h, u.2 l h] using (h.2.2 a u.1 a⁻¹ (inv_mem u.1)).symm⟩
theorem isSubgroupTower_leastTower : IsSubgroupTower (t0_X (Y := Y)) := ⟨fun U _ => ⟨fun y => ⟨fun m => ⟨m.1, fun l a _ => m.2 l a⟩, fun m => ⟨m.1, fun l a => m.2 l a fun b hb => hb.2 l a⟩⟩,
    fun U' le o' y m => ⟨le m.1, fun l a => (Set.indicator_of_mem (show y ∈ (U' : Set Y.Q) from m.1) l).symm.trans (m.2 _ (form_indicator_of_le₂ a o' le))⟩⟩, by
  rintro _ ⟨q, rfl⟩ U _ y m
  exact ⟨Subgroup.mem_map_of_mem _ m.1, fun l a => m.2 (l ∘ MulAut.conj q) ⟨a.1.comp (show Continuous fun z => q * z * q⁻¹ by fun_prop), fun w n => a.2.1 _ fun ⟨w', hw, e⟩ => n ((MulAut.conj q).injective e ▸ hw),
    fun u hu v hv => (congrArg l (map_mul (MulAut.conj q) u v)).trans (a.2.2 _ (Subgroup.mem_map_of_mem _ hu) _ (Subgroup.mem_map_of_mem _ hv))⟩⟩⟩
end ProPGrothendieck.SO.U

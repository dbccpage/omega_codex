import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Filter Topology
open AbsoluteGrothendieck.L0 (Qb)
theorem abv_apply_le_of_maps_unit_ball {F : Type} [Field F] (v : AbsoluteValue F ℝ) (σ : RingAut F) {q : F} (hq : σ q = q) (q0 : 0 < v q) (q1 : v q < 1) (H : ∀ a, v a ≤ 1 → v (σ a) ≤ 1) (a : F) : v (σ a) ≤ v a := by
  by_contra lt
  push Not at lt
  have a0 : a ≠ 0 := fun e => by simp [e] at lt
  have va : 0 < v a := v.pos a0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v q)⁻¹ ((one_lt_div va).2 lt)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (pow_pos va n) ((one_lt_inv₀ q0).2 q1)
  rw [inv_zpow] at hk1 hk2
  have c0 : 0 < v q ^ (k + 1) := zpow_pos q0 _
  have hb : v (a ^ n * q ^ (k + 1)) ≤ 1 := by
    rw [map_mul, map_pow, map_zpow₀]
    have := mul_le_mul_of_nonneg_right hk2 c0.le
    rwa [inv_mul_cancel₀ c0.ne'] at this
  have := H _ hb
  rw [map_mul, map_pow, map_zpow₀, hq, map_mul, map_pow, map_zpow₀] at this
  rw [div_pow, lt_div_iff₀ (pow_pos va n)] at hn
  have l1 : (v q ^ (k + 1))⁻¹ < v (σ a) ^ n := by
    rw [zpow_add_one₀ q0.ne', mul_inv, mul_comm]
    exact (mul_lt_mul_of_pos_left hk1 (inv_pos.2 q0)).trans hn
  have l2 := mul_lt_mul_of_pos_right l1 c0
  rw [inv_mul_cancel₀ c0.ne'] at l2
  exact absurd this (not_le.2 l2)
namespace Fr
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem isLocallyConstant_tower_action (a : X.T.KK) : IsLocallyConstant fun d : X.P => X.T.af d a :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨{d | X.T.af (x⁻¹ * d) a = a}, (X.T.lin.2 a).preimage (continuous_const.mul continuous_id), by simp, fun d hd => by
    have : X.T.af d a = X.T.af x (X.T.af (x⁻¹ * d) a) := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [this, show _ = a from hd]⟩
theorem af_apply_af_inv (u : X.P) (a : X.T.KK) : X.T.af u (X.T.af u⁻¹ a) = a := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
theorem mem_decompositionSet_of_mem_inertia {d : X.P} (m : d ∈ X.TowerInertiaSet X.v) : d ∈ X.DecompositionSet₂ X.v := by
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt_one (Qb p)
  have H : ∀ a, X.v a ≤ 1 → X.v (X.T.af d a) ≤ 1 := fun a ha => by
    have := X.gd.1 (X.T.af d a - a) a
    rw [sub_add_cancel] at this
    exact this.trans (max_le (m a ha).le ha)
  have S := abv_apply_le_of_maps_unit_ball X.v (X.T.af d) (q := algebraMap _ _ c) (X.T.lin.1 d c) (by rw [X.gd.2.1]; exact c0) (by rw [X.gd.2.1]; exact c1) H
  intro a
  refine le_antisymm (S a) ?_
  by_cases a0 : a = 0
  · simp [a0]
  have := S a⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀] at this
  exact (inv_le_inv₀ (X.v.pos ((map_ne_zero _).2 a0)) (X.v.pos a0)).1 this
def towerDecompositionSubgroup : Subgroup X.P where
  carrier := X.DecompositionSet₂ X.v
  mul_mem' {d e} hd he := fun a => by rw [map_mul, RingAut.mul_apply, hd, he]
  one_mem' := fun a => by rw [map_one, RingAut.one_apply]
  inv_mem' {d} hd := fun a => by rw [← hd (X.T.af d⁻¹ a), X.af_apply_af_inv]
def towerInertiaSubgroup : Subgroup X.P where
  carrier := X.TowerInertiaSet X.v
  mul_mem' {d e} hd he := fun a ha => by
    have e1 : X.T.af (d * e) a - a = (X.T.af d (X.T.af e a) - X.T.af e a) + (X.T.af e a - a) := by rw [map_mul, RingAut.mul_apply]; ring
    rw [e1]
    exact (X.gd.1 _ _).trans_lt (max_lt (hd _ ((X.mem_decompositionSet_of_mem_inertia he a).le.trans ha)) (he a ha))
  one_mem' := fun a _ => by rw [map_one, RingAut.one_apply, sub_self, map_zero]; exact one_pos
  inv_mem' {d} hd := fun a ha => by
    rw [← X.mem_decompositionSet_of_mem_inertia hd (X.T.af d⁻¹ a - a), map_sub (X.T.af d), X.af_apply_af_inv, X.v.map_sub]
    exact hd a ha
theorem ramifiedLayerSetting_of_isRamifiedLayerDegreeP (tg : (∀ d ∈ X.TowerInertiaSet X.v, Tendsto (fun k => d ^ p ^ k) atTop (𝓝 1)) ∧ ∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → CurveTowers.G.Gd X.v X.D (fx _ X.T.af V.toSubgroup) X.x ∧ ∀ y, ∃ d ∈ X.DecompositionSet₂ X.v, y * d⁻¹ ∈ V)
    {U : OpenNormalSubgroup X.P} {l : ℕ} (w : X.IsRamifiedLayerDegreeP U) (hl : l.Prime) (ne : l ≠ p) : ramifiedLayerSetting p l X.towerDecompositionSubgroup X.towerInertiaSubgroup U where
  hp := Fact.out
  hl := hl
  ne := ne
  cD := by
    have : (X.towerDecompositionSubgroup : Set X.P) = ⋂ a, {d | X.v (X.T.af d a) = X.v a} := by
      ext d
      rw [Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun a => ((X.isLocallyConstant_tower_action a).comp X.v).isClosed_fiber _
  ID := fun _ => X.mem_decompositionSet_of_mem_inertia
  nI := fun u hu t ht a ha => by
    have e : X.T.af (u * t * u⁻¹) a - a = X.T.af u (X.T.af t (X.T.af u⁻¹ a) - X.T.af u⁻¹ a) := by
      rw [map_sub, X.af_apply_af_inv, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]
    rw [e, hu]
    exact ht _ ((X.towerDecompositionSubgroup.inv_mem hu a).le.trans ha)
  pI := tg.1
  on := fun V i y => (tg.2 V i).2 y
  iU := w.1
  rU := w.2
end Fr
theorem vanishingCycleExists_of_tameLayersGood (tg : InertiaProPTameLayersGood) : VanishingCycleExists := by
  intro p _ X U l w hl ne
  obtain ⟨a, b, sP⟩ := X.sq.2 ⊤ l hl
  obtain ⟨a', b', sU⟩ := X.sq.2 U.toOpenSubgroup l hl
  have i1 : ((⊤ : OpenSubgroup X.P) : Subgroup X.P).index = 1 := Subgroup.index_top
  refine (X.ramifiedLayerSetting_of_isRamifiedLayerDegreeP (tg p X) w hl ne).fin (isProPSurfaceGroup_val_of_eq_top rfl sP) sU ?_
  have g1 := sP.1
  rw [i1] at g1 ⊢
  rw [w.1]
  have := Nat.mul_le_mul_right (X.g - 1) (Fact.out : p.Prime).two_le
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1

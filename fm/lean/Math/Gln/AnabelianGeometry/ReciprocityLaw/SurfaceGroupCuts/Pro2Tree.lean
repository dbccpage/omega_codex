import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ Function Filter Topology

theorem exists_descent {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [CompactSpace A] [T2Space B] {q : A → B} (hq : Continuous q) (hs : Surjective q) {f : A → C}
    (hf : Continuous f) (h : ∀ x y, q x = q y → f x = f y) : ∃ g : C(B, C), ∀ x, g (q x) = f x := by
  have key (x) : f (surjInv hs (q x)) = f x := h _ _ (surjInv_eq hs _)
  exact ⟨⟨f ∘ surjInv hs, (hq.isClosedMap.isQuotientMap hq hs).continuous_iff.2
    (hf.congr fun x => (key x).symm)⟩, key⟩

private theorem zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

structure Tree (F E V : Type) [Group F] [TopologicalSpace E] [TopologicalSpace V] [MulAction F E]
    [MulAction F V] where
  tip : ZMod 2 → E → V
  continuous : ∀ b, Continuous (tip b)
  smul : ∀ b (g : F) e, tip b (g • e) = g • tip b e
  surjective : ∀ v, ∃ b e, tip b e = v
  connected : ∀ f : locallyConstantModP 2 V, (∀ e, f (tip 1 e) = f (tip 0 e)) → ∃ s, ∀ v, f v = s
  acyclic : ∀ h : locallyConstantModP 2 E, ∃ f : locallyConstantModP 2 V, ∀ e, f (tip 1 e) - f (tip 0 e) = h e

namespace Tree
variable {F E V : Type} [Group F] [TopologicalSpace E] [TopologicalSpace V] [MulAction F E]
  [MulAction F V] (T : Tree F E V)

theorem eq_of_forall_edge {A : Type} [TopologicalSpace A] [TotallySeparatedSpace A] {f : V → A}
    (hf : Continuous f) (h : ∀ e, f (T.tip 1 e) = f (T.tip 0 e)) (v w : V) : f v = f w := by
  by_contra hne
  obtain ⟨U, hU, hv, hw⟩ := exists_isClopen_of_totally_separated hne
  obtain ⟨s, hs⟩ := T.connected ((LocallyConstant.charFn (ZMod 2) hU).comap ⟨f, hf⟩)
    fun e => by simp [h]
  exact hw ((LocallyConstant.charFn_eq_one (ZMod 2) _ hU).1
    (((hs w).trans (hs v).symm).trans ((LocallyConstant.charFn_eq_one (ZMod 2) _ hU).2 hv)))

theorem exists_potential (h : LocallyConstant E ℤ) :
    ∃ f : V → ℤ_[2], Continuous f ∧ ∀ e, f (T.tip 1 e) - f (T.tip 0 e) = h e := by
  have step (h : LocallyConstant E ℤ) : ∃ (f : LocallyConstant V ℤ) (h' : LocallyConstant E ℤ),
      ∀ e, 2 * h' e = h e - (f (T.tip 1 e) - f (T.tip 0 e)) := by
    obtain ⟨f, hf⟩ := T.acyclic (h.map Int.cast)
    let f' : LocallyConstant V ℤ := f.map fun x => x.val
    refine ⟨f', (h - (f'.comap ⟨_, T.continuous 1⟩ - f'.comap ⟨_, T.continuous 0⟩)).map (· / 2),
      fun e => Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_)⟩
    simp [f', hf, LocallyConstant.sub_apply]
  choose f r hr using step
  have h2 : ‖(2 : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 (by simp)
  have bound (n : ℕ) (x : ℤ_[2]) : ‖2 ^ n * x‖ ≤ ‖(2 : ℤ_[2])‖ ^ n := by
    simpa using mul_le_of_le_one_right (norm_nonneg ((2 : ℤ_[2]) ^ n)) x.norm_le_one
  have geometric := summable_geometric_of_lt_one (norm_nonneg _) h2
  have sum (x : ℕ → ℤ_[2]) : Summable fun n => 2 ^ n * x n :=
    geometric.of_norm_bounded fun n => bound n _
  refine ⟨fun v => ∑' n, 2 ^ n * (f (r^[n] h) v : ℤ_[2]), continuous_tsum (fun n =>
    ((f _).isLocallyConstant.comp fun x : ℤ => 2 ^ n * (x : ℤ_[2])).continuous) geometric
      fun n _ => bound n _, fun e => ?_⟩
  have s := sum fun n => r^[n] h e
  have shift := s.tsum_eq_zero_add
  rw [← sub_eq_iff_eq_add, ← s.tsum_sub ((summable_nat_add_iff 1).2 s)] at shift
  refine ((sum _).tsum_sub (sum _)).symm.trans ((tsum_congr fun n => ?_).trans (shift.trans (by simp)))
  have := congrArg (Int.cast : ℤ → ℤ_[2]) (hr (r^[n] h) e)
  push_cast at this
  rw [iterate_succ_apply']
  linear_combination 2 ^ n * this

theorem exists_path (v₀ v : V) : ∃ μ : measureModP 2 E, ∀ (f : locallyConstantModP 2 V) (h : locallyConstantModP 2 E),
    (∀ e, f (T.tip 1 e) - f (T.tip 0 e) = h e) → μ h = f v - f v₀ := by
  choose s hs using T.acyclic
  have key (f : locallyConstantModP 2 V) (h : locallyConstantModP 2 E) (hf : ∀ e, f (T.tip 1 e) - f (T.tip 0 e) = h e) :
      s h v - s h v₀ = f v - f v₀ := by
    have := T.eq_of_forall_edge (f := fun v => s h v - f v) ((s h).continuous.sub f.continuous)
      (fun e => by linear_combination hs h e - hf e) v v₀
    linear_combination this
  refine ⟨⟨⟨fun h => s h v - s h v₀, fun h h' => ?_⟩, fun c h => ?_⟩, key⟩
  · rw [key (s h + s h') _ fun e => by simp [← hs h e, ← hs h' e]; ring]
    simp only [LocallyConstant.add_apply]
    ring
  · exact (key (c • s h) _ fun e => by simp [← hs h e, mul_sub]).trans (by simp [mul_sub])

def path (v₀ v : V) : measureModP 2 E := (T.exists_path v₀ v).choose

theorem path_apply {f : locallyConstantModP 2 V} {h : locallyConstantModP 2 E} (hf : ∀ e, f (T.tip 1 e) - f (T.tip 0 e) = h e)
    (v₀ v : V) : T.path v₀ v h = f v - f v₀ := (T.exists_path v₀ v).choose_spec f h hf

@[simp] theorem path_self (v : V) (h) : T.path v v h = 0 := by
  obtain ⟨f, hf⟩ := T.acyclic h
  rw [T.path_apply hf, sub_self]

theorem path_tip_eq_add_mul (v₀ : V) (b e h) : T.path v₀ (T.tip b e) h = T.path v₀ (T.tip 0 e) h + b * h e := by
  obtain ⟨f, hf⟩ := T.acyclic h
  obtain rfl | rfl := zero_or_one b <;> simp [T.path_apply hf, ← hf]

theorem eq_of_path [TotallySeparatedSpace V] (v₀ : V) {v w : V}
    (h : ∀ h, T.path v₀ v h = T.path v₀ w h) : v = w := by
  by_contra hne
  obtain ⟨U, hU, hv, hw⟩ := exists_isClopen_of_totally_separated hne
  let f := LocallyConstant.charFn (ZMod 2) hU
  have := h (f.comap ⟨_, T.continuous 1⟩ - f.comap ⟨_, T.continuous 0⟩)
  rw [T.path_apply (f := f) fun _ => rfl, T.path_apply (f := f) fun _ => rfl, sub_left_inj] at this
  exact hw ((LocallyConstant.charFn_eq_one (ZMod 2) _ hU).1
    (this.symm.trans ((LocallyConstant.charFn_eq_one (ZMod 2) _ hU).2 hv)))

variable [TopologicalSpace F] [ContinuousConstSMul F E] [ContinuousSMul F V]

theorem cocycle (v₀ : V) : isCrossedMeasureMap 2 fun g : F => T.path v₀ (g • v₀) := by
  refine ⟨fun g g' => LinearMap.ext fun h => ?_, fun h => ?_⟩ <;> obtain ⟨f, hf⟩ := T.acyclic h
  · change _ = T.path _ _ h + T.path _ _ (h.comap (smulContinuousMap g))
    rw [T.path_apply hf, T.path_apply hf,
      T.path_apply (f := f.comap (smulContinuousMap g)) fun e => by simp [smulContinuousMap, ← T.smul, hf]]
    simp [smulContinuousMap, mul_smul]
  · simp only [T.path_apply hf]
    exact (f.isLocallyConstant.comp_continuous (by fun_prop)).comp (· - f v₀)

structure IsBaseEdge (e₀ : E) : Prop where
  continuous : Continuous fun g : F => g • e₀
  transitive : ∀ e, ∃ g : F, g • e₀ = e
  moves : ∀ v : V, ∃ g : F, g • v ≠ v
  reduced : ∀ b, ∃ g : F, g • e₀ ≠ e₀ ∧ g • T.tip b e₀ = T.tip b e₀
  invariant : ∀ m : measureModP 2 E, (∀ g : F, g • e₀ = e₀ → measureCoboundary 2 m g = 0) → ∃ κ, ∀ h, m h = κ * h e₀
  cohomology : ∃ d : F → measureModP 2 E, ∀ u : F → measureModP 2 E, isCrossedMeasureMap 2 u →
    ∃ (l : ZMod 2) (m : measureModP 2 E), ∀ g, u g = l • d g + measureCoboundary 2 m g

variable {T} {e₀ : E} (H : T.IsBaseEdge e₀)
include H

section uniqueness
variable [TotallySeparatedSpace V]

omit [ContinuousSMul F V] in
theorem IsBaseEdge.not_coboundary (κ : ZMod 2) :
    ¬ ∀ (g : F) h, T.path (T.tip 0 e₀) (g • T.tip 0 e₀) h = κ * (h e₀ - h (g • e₀)) := fun hd => by
  obtain ⟨g, hg⟩ := H.moves (T.tip κ e₀)
  refine hg (T.eq_of_path (T.tip 0 e₀) fun h => ?_)
  rw [← T.smul, T.path_tip_eq_add_mul _ κ, T.path_tip_eq_add_mul _ κ, T.smul, hd, path_self]
  ring

theorem IsBaseEdge.cocycle_eq {u : F → measureModP 2 E} (hu : isCrossedMeasureMap 2 u) (h0 : ∀ g, g • e₀ = e₀ → u g = 0) :
    ∃ l κ : ZMod 2, ∀ g h,
      u g h = l * T.path (T.tip 0 e₀) (g • T.tip 0 e₀) h + κ * (h e₀ - h (g • e₀)) := by
  have dirac (m : measureModP 2 E) (hm : ∀ g : F, g • e₀ = e₀ → measureCoboundary 2 m g = 0) :
      ∃ κ, ∀ (g : F) h, measureCoboundary 2 m g h = κ * (h e₀ - h (g • e₀)) :=
    (H.invariant m hm).imp fun κ hκ g h => by simp [measureCoboundary, measureSmul, smulContinuousMap, hκ, mul_sub]
  have fixed (g : F) (hg : g • e₀ = e₀) : T.path (T.tip 0 e₀) (g • T.tip 0 e₀) = 0 :=
    LinearMap.ext fun h => by simp [← T.smul, hg]
  obtain ⟨d, hd⟩ := H.cohomology
  obtain ⟨l₀, m₀, h₀⟩ := hd _ (T.cocycle (T.tip 0 e₀))
  obtain rfl | rfl := zero_or_one l₀
  · simp only [zero_smul, zero_add] at h₀
    obtain ⟨κ, hκ⟩ := dirac m₀ fun g hg => h₀ g ▸ fixed g hg
    exact (H.not_coboundary κ fun g h => by rw [h₀, hκ]).elim
  obtain ⟨l, m, hm⟩ := hd u hu
  have key (g : F) : u g = l • T.path (T.tip 0 e₀) (g • T.tip 0 e₀) + measureCoboundary 2 (m - l • m₀) g := by
    ext h
    simp [hm, h₀, measureCoboundary, measureSmul]
    ring
  obtain ⟨κ, hκ⟩ := dirac (m - l • m₀) fun g hg => by simpa [h0 g hg, fixed g hg] using (key g).symm
  exact ⟨l, κ, fun g h => by simp [key, hκ]⟩

variable [CompactSpace F] [T2Space E]

theorem IsBaseEdge.exists_action (φ : MulAut F) (hφ : Continuous φ)
    (hC : ∀ g, φ g • e₀ = e₀ ↔ g • e₀ = e₀) :
    ∃ (κ : ZMod 2) (θ : C(V, V)), ∀ b (g : F), θ (T.tip b (g • e₀)) = T.tip (b + κ) (φ g • e₀) := by
  have same (g g' : F) : φ g • e₀ = φ g' • e₀ ↔ g • e₀ = g' • e₀ := by
    simpa [mul_smul, inv_smul_eq_iff] using hC (g'⁻¹ * g)
  obtain ⟨Φ, hΦ⟩ := exists_descent H.continuous H.transitive (f := fun g => φ g • e₀)
    (H.continuous.comp hφ) fun g g' => (same g g').2
  obtain ⟨Ψ, hΨ⟩ := exists_descent (q := fun g => φ g • e₀) (H.continuous.comp hφ)
    (Surjective.comp H.transitive φ.surjective) H.continuous fun g g' => (same g g').1
  have onto (e : E) : ∃ g, φ g • e₀ = e := Surjective.comp H.transitive φ.surjective e
  have hd := T.cocycle (T.tip 0 e₀)
  obtain ⟨l, κ, h⟩ := H.cocycle_eq
    (u := fun g => T.path (T.tip 0 e₀) (φ g • T.tip 0 e₀) ∘ₗ LocallyConstant.comapₗ _ Ψ)
    ⟨fun g g' => LinearMap.ext fun h => by
      have : (h.comap Ψ).comap (smulContinuousMap (φ g)) = (h.comap (smulContinuousMap g)).comap Ψ := by
        ext e
        obtain ⟨x, rfl⟩ := onto e
        simp only [LocallyConstant.coe_comap_apply, smulContinuousMap, ContinuousMap.coe_mk, ← mul_smul,
          ← map_mul, hΨ]
      simp only [map_mul, hd.1]
      exact congrArg (_ + T.path _ _ ·) this,
    fun h => (hd.2 (h.comap Ψ)).comp_continuous hφ⟩
    fun g hg => LinearMap.ext fun h => by simp [← T.smul, (hC g).2 hg]
  have key (g : F) (f : locallyConstantModP 2 E) : T.path (T.tip 0 e₀) (φ g • T.tip 0 e₀) f =
      l * T.path (T.tip 0 e₀) (g • T.tip 0 e₀) (f.comap Φ) + κ * (f e₀ - f (φ g • e₀)) := by
    have hf : LocallyConstant.comapₗ (ZMod 2) Ψ (f.comap Φ) = f := by
      ext e
      obtain ⟨x, rfl⟩ := onto e
      simp [hΨ, hΦ]
    simpa [hf, hΦ, show Φ e₀ = e₀ by simpa using hΦ 1] using h g (f.comap Φ)
  obtain rfl | rfl := zero_or_one l
  · exact (H.not_coboundary κ (φ.surjective.forall.2 fun g f => by simp [key])).elim
  have image (b) (g : F) (f : locallyConstantModP 2 E) : T.path (T.tip 0 e₀) (T.tip (b + κ) (φ g • e₀)) f =
      T.path (T.tip 0 e₀) (T.tip b (g • e₀)) (f.comap Φ) + κ * f e₀ := by
    rw [T.path_tip_eq_add_mul _ (b + κ), T.path_tip_eq_add_mul _ b, T.smul, T.smul, key, LocallyConstant.coe_comap_apply, hΦ]
    ring
  obtain ⟨θ, hθ⟩ := exists_descent (q := fun x : ZMod 2 × F => T.tip x.1 (x.2 • e₀))
    (f := fun x => T.tip (x.1 + κ) (φ x.2 • e₀))
    (continuous_prod_of_discrete_left.2 fun b => (T.continuous b).comp H.continuous)
    (fun v => by
      obtain ⟨b, e, rfl⟩ := T.surjective v
      obtain ⟨g, rfl⟩ := H.transitive e
      exact ⟨(b, g), rfl⟩)
    (continuous_prod_of_discrete_left.2 fun b => (T.continuous (b + κ)).comp (H.continuous.comp hφ))
    fun x y hxy => T.eq_of_path (T.tip 0 e₀) fun f => by simp only [image, hxy]
  exact ⟨κ, θ, fun b g => hθ (b, g)⟩

end uniqueness

variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] [T2Space E]

omit [ContinuousSMul F V] in
theorem IsBaseEdge.exists_cycle : ∃ (W : OpenNormalSubgroup F) (f : V → ℤ_[2]), Continuous f ∧
    (∀ w ∈ W, ∀ e, f (T.tip 1 (w • e)) - f (T.tip 0 (w • e)) = f (T.tip 1 e) - f (T.tip 0 e)) ∧
    ∃ w ∈ W, ∃ v, f (w • v) ≠ f v := by
  classical
  choose x hx hfix using H.reduced
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Set.finite_range fun b => x b • e₀).isClosed.isOpen_compl.preimage H.continuous)
    (by simpa using hx)
  refine ⟨W, ?_⟩
  by_contra! hall
  let E' := MulAction.orbitRel.Quotient W.toSubgroup E
  let V' := MulAction.orbitRel.Quotient W.toSubgroup V
  have hE (w) (hw : w ∈ W) (e : E) : (⟦w • e⟧ : E') = ⟦e⟧ := Quotient.sound ⟨⟨w, hw⟩, rfl⟩
  have hlc : IsLocallyConstant fun g : F => (⟦g • e₀⟧ : E') :=
    (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨{y | y * g⁻¹ ∈ W},
      W.isOpen.preimage (by fun_prop), by simp, fun y hy => by
        simpa [mul_smul] using hE _ hy (g • e₀)⟩
  have onto : Surjective fun g : F => (⟦g • e₀⟧ : E') := Quotient.mk_surjective.comp H.transitive
  have : Finite E' := Set.finite_univ_iff.1 (onto.range_eq ▸ hlc.range_finite)
  let tip (z : ZMod 2 × E') : V' :=
    Quotient.map (T.tip z.1) (by rintro _ e ⟨w, rfl⟩; exact ⟨w, (T.smul _ w.1 e).symm⟩) z.2
  have two (v : V') : ∃ z z', z ≠ z' ∧ tip z = v ∧ tip z' = v := by
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective v
    obtain ⟨b, e, rfl⟩ := T.surjective v
    obtain ⟨g, rfl⟩ := H.transitive e
    refine ⟨(b, ⟦g • x b • e₀⟧), (b, ⟦g • e₀⟧), fun h => ?_, ?_, rfl⟩
    · obtain ⟨w, hw : w.1 • g • e₀ = _⟩ := Quotient.exact (congrArg Prod.snd h)
      exact hW (W.isNormal'.conj_mem' _ w.2 g) ⟨b, by simp [mul_smul, hw]⟩
    · exact congrArg (Quotient.mk _) (by simp only [T.smul, hfix])
  choose z z' hne hz hz' using two
  have : Finite V' := .of_surjective tip fun v => ⟨_, hz v⟩
  have hcard := Nat.card_le_card_of_injective _
    ((LeftInverse.injective hz).sumElim (LeftInverse.injective hz') fun v w h => by
      obtain rfl : v = w := by rw [← hz v, h, hz']
      exact hne v h)
  rw [Nat.card_sum, Nat.card_prod, Nat.card_zmod] at hcard
  let δ (f : V' → ZMod 2) (e : E') := f (tip (1, e)) - f (tip (0, e))
  have hδ : Surjective δ := fun h => by
    obtain ⟨f, hf, hjump⟩ := T.exists_potential ⟨fun e => (h ⟦e⟧).val,
      (IsLocallyConstant.iff_continuous _).2 <|
        (H.continuous.isClosedMap.isQuotientMap H.continuous H.transitive).continuous_iff.2
          (hlc.comp fun e => ((h e).val : ℤ)).continuous⟩
    have inv := hall f hf fun w hw e => by simp only [hjump, LocallyConstant.coe_mk, hE w hw]
    refine ⟨Quotient.lift (fun v => PadicInt.toZMod (f v))
      (by rintro _ v ⟨w, rfl⟩; exact congrArg _ (inv w w.2 v)), funext (Quotient.ind fun e => ?_)⟩
    change PadicInt.toZMod (f (T.tip 1 e)) - PadicInt.toZMod (f (T.tip 0 e)) = _
    rw [← map_sub, hjump, map_intCast]
    simp
  have bij := hδ.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod]
    exact Nat.pow_le_pow_right two_pos (by omega))
  exact zero_ne_one (congrFun (@bij.1 0 1 (by simp [δ])) ⟦T.tip 0 e₀⟧)

theorem IsBaseEdge.exists_class [TotallySeparatedSpace V] :
    ∃ (W : OpenNormalSubgroup F) (l : F → ℤ_[2]), Continuous l ∧
      (∀ x ∈ W, ∀ y, l (x * y) = l x + l y) ∧ (∃ x ∈ W, l x ≠ 0) ∧
      ∀ φ : MulAut F, Continuous φ → (∀ g, φ g • e₀ = e₀ ↔ g • e₀ = e₀) → (∀ g, φ g * g⁻¹ ∈ W) →
        ∃ s : ℤ_[2], (s = 1 ∨ s = -1) ∧ ∀ x ∈ W, l (φ x) = s * l x := by
  obtain ⟨W, f, hf, hjump, w, hw, v, hv⟩ := H.exists_cycle
  have const (w) (hw : w ∈ W) (v v' : V) : f (w • v) - f v = f (w • v') - f v' :=
    T.eq_of_forall_edge (f := fun v => f (w • v) - f v) (by fun_prop) (fun e => by
      simp only [← T.smul]
      linear_combination hjump w hw e) v v'
  refine ⟨W, fun g => f (g • T.tip 0 e₀) - f (T.tip 0 e₀), by fun_prop, fun x hx y => ?_,
    ⟨w, hw, (const w hw _ v).trans_ne (sub_ne_zero.2 hv)⟩, fun φ hφ hC hW => ?_⟩
  · simp only [mul_smul]
    linear_combination const x hx (y • T.tip 0 e₀) (T.tip 0 e₀)
  obtain ⟨κ, θ, hθ⟩ := H.exists_action φ hφ hC
  obtain ⟨s, hs, hsign⟩ : ∃ s : ℤ_[2], (s = 1 ∨ s = -1) ∧
      ∀ e, f (T.tip (1 + κ) e) - f (T.tip (0 + κ) e) = s * (f (T.tip 1 e) - f (T.tip 0 e)) := by
    obtain rfl | rfl := zero_or_one κ
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp [show (1 + 1 : ZMod 2) = 0 from rfl]⟩
  refine ⟨s, hs, fun x hx => ?_⟩
  have := T.eq_of_forall_edge (f := fun v => f (θ v) - s * f v) (by fun_prop) (fun e => by
    obtain ⟨g, rfl⟩ := H.transitive e
    have := hjump _ (hW g) (g • e₀)
    simp only [mul_smul, inv_smul_smul, hθ] at this ⊢
    linear_combination hsign (φ g • e₀) + s * this) (T.tip 0 (x • e₀)) (T.tip 0 ((1 : F) • e₀))
  simp only [hθ] at this
  simp only [T.smul, map_one, one_smul] at this
  linear_combination this +
    const (φ x) (by simpa using mul_mem (hW x) hx) (T.tip 0 e₀) (T.tip (0 + κ) e₀)

end Tree
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.ProTwo

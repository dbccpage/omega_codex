import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.FiniteOrbitLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology MulAut ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (IsStableUnderAction)
open ProPGrothendieck.IR (exists_action_on_level₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p} {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {κ : E →* MulAut M.Q} (cκ : Continuous fun z : E × M.Q => κ z.1 z.2)
include cκ
theorem cm_inf (lv : SO.M.ExistsDeepLevels₂) (a1 : A1) (a3 : A3) (bY : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) 1 τ) (nc : ¬ IsLocallyInnerOn κ ⊤) (N : OpenNormalSubgroup M.Q) :
    ∃ l : SO.M.MarkedLevel M, l.O ≤ N ∧ IsOpenCharacteristicSubgroup l.O.toSubgroup ∧ ¬ ∀ᶠ e in 𝓝 1, ∃ d, l.In (κ e) (conj d) := by
  by_contra! H
  have : MeasureValuedCocycles.Pf M.Q := {}
  obtain ⟨E', _, _, _, j, κ', π, l, cj, ij, cπ, kπ, hκ, cl, l1, le', h2⟩ := cm_sd cκ
  have := V.profinite_t2Space (B := E')
  have := V.profinite_t2Space (B := E)
  obtain ⟨-, N₀, lv⟩ := lv p M
  obtain ⟨N₁, a1⟩ := a1 p M
  obtain ⟨K, k1, k2⟩ := k_C cκ ⊤
  refine nc (k1.2 fun z => a3 p M E' E j κ' π cj ij cπ kπ hκ (fun e => (bY (π e)).elim fun w o => ⟨fun i => l e * w i, h2 e ▸ ⟨(continuous_const.mul o.1).mul continuous_const,
    fun i => (congrArg (conj (l e)) (o.2 i)).trans (by simp [mul_assoc])⟩⟩) (fun N' => ?_) (Subgroup.relIndex_eq_zero_of_le_right le' ?_))
  · obtain ⟨O, le, cr⟩ := exists_characteristic_level_le M.mk' M.pro (N ⊓ N₀ ⊓ (N₁ ⊓ N'))
    obtain ⟨L, rfl⟩ := lv O fun y m => (le m).1.2
    refine ⟨L.O, fun y a => (le a).2.2, ?_⟩
    filter_upwards [(cl.tendsto' 1 1 l1).eventually_mem (cr.1.mem_nhds (one_mem _)), (cπ.tendsto' 1 1 π.map_one).eventually ((H L (fun y m => (le m).1.1) cr).and
      (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * κ e y ∈ L.O) fun y _ => (L.O.isOpen.preimage (continuous_snd.inv.mul cκ)).mem_nhds (by simp)))] with e a ⟨⟨d, w⟩, c⟩ f o
    have i (y) : f (l e * y * (l e)⁻¹) = f y := by
      by_cases v : y ∈ L.O.toSubgroup
      · rw [← add_left_inj (f (l e)), ← o.2.2 _ (mul_mem (mul_mem a v) (inv_mem a)) _ a, inv_mul_cancel_right, o.2.2 _ a _ v, add_comm]
      · rw [o.2.1 y v, o.2.1 _ (mt (Subgroup.le_normalizer a y).2 v)]
    exact funext fun y => h2 e ▸ (i _).trans (congrFun (a1 L (fun y m => (le m).2.1) _ _ d (bY _).choose_spec (c · trivial) w f o) y)
  rw [MonoidHom.range_eq_map κ, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
  exact Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun e ⟨q, w⟩ => (k2 e).2 ⟨q, fun d _ => (DFunLike.congr_fun w d).symm⟩)
theorem finiteOrbit_levelQuotient {l : SO.M.MarkedLevel M} (ko : IsStableUnderAction κ l.O) {α : E →* MulAut l.Y.Q} (a : ∀ e, l.In (κ e) (α e)) {z} (f : HasFiniteCyclicOrbit κ z) (u : l.O.toSubgroup) (n : ℕ) (h : u.1 = z ^ n) : HasFiniteCyclicOrbit α (l.q u) := by
  obtain ⟨V, w⟩ := mk_op cκ z l.O.isOpen ko f
  refine mem_of_superset (V.isOpen.mem_nhds V.one_mem) fun e v => ?_
  obtain ⟨q, q1, q2⟩ := w e v
  replace q2 := pow_mem_cyc_pow q2 n
  rw [← map_pow, conj_pow, ← h] at q2
  refine ⟨l.q ⟨q, q1⟩, ?_⟩
  rw [← a e u ⟨_, ko e _ u.2⟩ rfl, ← map_inv, ← map_mul, ← map_mul]
  refine mk_mp l.q l.con (self_mem_cyc₆ _) (IsInducing.subtypeVal.closure_eq_preimage_closure_image _ |>.ge (closure_mono ?_ q2))
  rintro _ ⟨k, rfl⟩
  exact ⟨_, ⟨k, rfl⟩, rfl⟩
theorem cm_fin {y : M.Q} {T : Finset M.Q} (hT : ∀ e, ∃ t ∈ T, ∃ q, q * κ e y * q⁻¹ ∈ Cyc t) : HasFiniteCyclicOrbit κ y := by
  obtain ⟨H, c, h⟩ := k_H cκ y
  choose f f1 q f2 using hT
  have k : ∀ e e', q e' * κ e' y * (q e')⁻¹ ∈ Cyc (q e * κ e y * (q e)⁻¹) → (e : E ⧸ H) = e' := fun e e' w => QuotientGroup.eq.2 ((h _).2 ⟨κ e⁻¹ ((q e')⁻¹ * q e), by
    simpa [mul_assoc] using b0_map (κ e⁻¹ * conj (q e')⁻¹).toMonoidHom ((cκ.comp (.prodMk_right e⁻¹)).comp (show Continuous fun y => (q e')⁻¹ * y * (q e')⁻¹⁻¹ by fun_prop)) w⟩)
  have : Finite (E ⧸ H) := .of_injective (fun s => (⟨_, f1 s.out⟩ : T)) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := f2 s'.out
    rw [← show f s.out = f s'.out from congrArg Subtype.val w] at this
    exact (mem_cyc_or_mem_cyc this (f2 s.out)).elim (k _ _) fun o => (k _ _ o).symm
  exact c.2 H.index_ne_zero_of_finite
omit cκ in
theorem cm_if (lv : SO.M.ExistsDeepLevels₂) (tb : TreeOfFamily) (ew : EdgeGroupNotDeep) (pj : LevelProjectionFormula) (kc : OrthogonalLinesFiniteClasses) (hx : MarkExponentIsMultiplier) (tq : InfiniteOrderOffCusps) (a1 : A1) (a3 : A3) (cc : CentralClassStatement) : FiniteOrbits₃.CentralClassOffMarks := by
  intro p _ M E _ _ _ κ cκ inn bY nc x nx fx
  have := V.profinite_t2Space (B := E)
  have ck : ∀ e, Continuous (κ e) := fun e => (bY e).choose_spec.1
  have kq : IsStableUnderAction κ (⋃₀ MarkedSurfaceGroups.In M.x) := fun e => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M (bY e).choose_spec
  obtain ⟨N₀, tq⟩ := tq p M x nx
  obtain ⟨y, ny, o1, o2⟩ := cm_b lv tb ew pj inn (by rintro _ ⟨e, rfl⟩; exact ⟨_, bY e⟩) (Z := {z | HasFiniteCyclicOrbit κ z}) (fun g z h => (finiteOrbit_conj_iff cκ inn g).2 h) fun N => by
    obtain ⟨l, le, cr, inf⟩ := cm_inf cκ lv a1 a3 bY nc (N ⊓ N₀)
    have ko : IsStableUnderAction κ l.O := fun e => cr.2 _ (ck e)
    obtain ⟨α, ha⟩ := exists_action_on_level₂ l ck kq ko
    have a : ∀ e, l.In (κ e) (α e) := fun e => ((ha e).2 _).2 rfl
    have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
    have := l.O.toSubgroup.quotient_finite_of_isOpen cr.1
    have c : Continuous fun z : E × l.Y.Q => α z.1 z.2 := ((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
      ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk fun z => ko z.1 _ z.2.2)).congr fun z => a z.1 z.2 _ rfl)
    have i : conj.range ≤ α.range := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨q, rfl⟩ := l.sur q
      obtain ⟨e, w⟩ := inn ⟨q.1, rfl⟩
      exact ⟨e, MulEquiv.ext (l.sur.forall.2 fun s => by
        rw [← a e s ⟨_, ko _ _ s.2⟩ rfl, conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (DFunLike.congr_fun w s.1)))⟩
    have m := l.O.toSubgroup.pow_index_mem x
    have n := fun e => Subgroup.le_normalizer (H := α.range) ⟨e, rfl⟩
    refine ⟨l, fun y m => (le m).1, cr, {b | b ≠ 1 ∧ HasFiniteCyclicOrbit α b ∧ ∀ y, HasFiniteCyclicOrbit α y → Og b y}, ⟨cc p l.Y E α c i (.of_forall fun e => ⟨(ha e).1, hx p M l _ _ _ _ (bY e).choose_spec (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) (a e)⟩)
      (fun o => inf (o.mono fun e ⟨d, w⟩ => ⟨d, ((ha e).2 _).2 (funext fun y => (w y trivial).symm)⟩)) _ (tq l (fun y m => (le m).2) ⟨_, m⟩ _ Subgroup.index_ne_zero_of_finite rfl) (finiteOrbit_levelQuotient cκ ko a fx _ _ rfl),
      fun h => h.1 rfl, fun b u d v => u.2.2 d v.2.1, ?_⟩, fun b u z h s k w => u.2.2 _ (finiteOrbit_levelQuotient cκ ko a h s k w)⟩
    rintro _ ⟨e, rfl⟩ s t w u
    rw [a e s t w]
    exact ⟨(α e).map_ne_one_iff.2 u.1, finiteOrbit_apply_of_mem_normalizer c (n e) (ha e).1 u.2.1, fun y o => by simpa using orthogonal_map_mulAut (ha e).1 (u.2.2 _ (finiteOrbit_apply_of_mem_normalizer c (inv_mem (n e)) (C.continuous_inv_mulAut_of_t2 (ha e).1) o))⟩
  obtain ⟨T, hT⟩ := kc p M {z | ∃ e, z = κ e y} (by rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩; exact o1 _ ⟨e, rfl⟩ _ ⟨e', rfl⟩)
  exact ⟨y, ny, cm_fin cκ fun e => hT _ ⟨e, rfl⟩, o2⟩
end ProPGrothendieck.SO.FiniteOrbits₃

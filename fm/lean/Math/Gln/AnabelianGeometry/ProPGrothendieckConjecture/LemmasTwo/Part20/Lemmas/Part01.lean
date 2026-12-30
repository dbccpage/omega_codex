import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Function
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise
section
variable {Q Q' : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
theorem map_mem_procyclic_closure_map (k : Q →* Q') (h : Continuous k) {x z : Q} (hz : z ∈ Cyc x) : k z ∈ Cyc (k x) :=
  map_mem_closure h hz fun a ha => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    exact Subgroup.mem_zpowers_iff.2 ⟨m, (map_zpow k x m).symm⟩
theorem mem_procyclic_closure_of_conj_eq {c y : Q} (m : y ∈ Cyc c) (g : Q) {c' y' : Q} (e : g * c * g⁻¹ = c') (e' : g * y * g⁻¹ = y') : y' ∈ Cyc c' :=
  e ▸ e' ▸ map_mem_procyclic_closure_map (MulAut.conj g).toMonoidHom (show Continuous fun y => g * y * g⁻¹ by fun_prop) m
theorem procyclic_closure_inv (c : Q) : Cyc c⁻¹ = Cyc c := by
  unfold Cyc
  rw [Subgroup.zpowers_inv]
variable {p : ℕ} {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) {x : Fin 0 → Q}
theorem mem_edge_classes_iff_flag_conj (st : G.Str p x) (rg : G.Rig) (k0 : 0 < k) (v : Fin (G.r + 1)) {y : Q} (hy : y ∈ G.D v) :
    (∃ i g, g * y * g⁻¹ ∈ Cyc (G.c i)) ↔ y = 1 ∨ ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, y ∈ Cyc (d * G.y b * d⁻¹) := by
  have ce : ∀ e, Cyc (G.c e) = Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) := fun e => by
    rw [← procyclic_closure_inv (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹), show (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ = G.c e from inv_eq_of_mul_eq_one_right (st.2.1 e)]
  constructor
  · rintro ⟨i, g, m⟩
    by_cases y1 : y = 1
    · exact .inl y1
    refine .inr ?_
    rcases rg.2.1 i v g (g * y * g⁻¹) (fun o => y1 (by simpa using o)) m (by simpa [mul_assoc] using hy) with ⟨rfl, a⟩ | ⟨rfl, a⟩
    · exact ⟨.inl (i, true), rfl, g⁻¹, inv_mem a, mem_procyclic_closure_of_conj_eq m g⁻¹ rfl (by group)⟩
    · exact ⟨.inl (i, false), rfl, ((G.t i)⁻¹ * g)⁻¹, inv_mem a, mem_procyclic_closure_of_conj_eq (ce i ▸ m) g⁻¹ (by group) (by group)⟩
  · rintro (rfl | ⟨(⟨e, s⟩ | j), rfl, d, -, m⟩)
    · exact ⟨⟨0, k0⟩, 1, by simp⟩
    · cases s
      · exact ⟨e, G.t e * d⁻¹, ce e ▸ mem_procyclic_closure_of_conj_eq m (G.t e * d⁻¹) (by group) rfl⟩
      · exact ⟨e, d⁻¹, mem_procyclic_closure_of_conj_eq m d⁻¹ (by show _ = G.y _; group) rfl⟩
    · exact j.elim0
theorem exists_flag_at_vertex (st : G.Str p x) (cl : G.Cls x) (v : Fin (G.r + 1)) : ∃ b, G.vx b = v ∧ G.y b ≠ 1 := by
  obtain ⟨b, e⟩ := G.ev v ⟨0, (st.1 v).2.1.1⟩
  refine ⟨b, e, ?_⟩
  rcases b with ⟨i, s⟩ | j
  · cases s
    · intro o
      refine (cl.1 i).1.1 (show G.y _ = 1 from ?_)
      have := st.2.1 i
      rw [o] at this
      simpa using this
    · exact (cl.1 i).1.1
  · exact j.elim0
theorem mem_sUnion_ml_iff (v : Fin (G.r + 1)) (y : G.D v) : y ∈ ⋃₀ MarkedSurfaceGroups.VertexEdgeMarkGroups G v ↔ y.1 = 1 ∨ ∃ b, G.vx b = v ∧ ∃ d ∈ G.D v, y.1 ∈ Cyc (d * G.y b * d⁻¹) := by
  constructor
  · rintro ⟨H, rfl | ⟨b, e, d, m, rfl⟩, hx⟩
    exacts [.inl (congrArg Subtype.val hx), .inr ⟨b, e, d, m, hx⟩]
  · rintro (o | ⟨b, e, d, m, hx⟩)
    exacts [⟨{1}, .inl rfl, Subtype.ext o⟩, ⟨_, .inr ⟨b, e, d, m, rfl⟩, hx⟩]
end
theorem curvesOfLayer_holds : CurvesOfLayer := by
  intro p _ Y k G k0 gd rg K₀ Ω E _ _ _ _ _ _ _ _ X ι α _ _ hα lc O A ⟨v, g, hA⟩
  have : Pf Y.Q := {}
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (gd.1.1 v).1.isCompact
  have : Pf (G.D v) := {}
  have h2 : 2 < 2 * Y.g + 0 := by have := Y.sf.1; omega
  let φ : G.D v →* Y.Q := (MulAut.conj g).toMonoidHom.comp (G.D v).subtype
  have φc : Continuous φ := show Continuous fun d : G.D v => g * d.1 * g⁻¹ by fun_prop
  let D' : Subgroup (G.D v) := O.toSubgroup.comap φ
  have oD : IsOpen (D' : Set (G.D v)) := O.isOpen.preimage φc
  have : CompactSpace D' := isCompact_iff_compactSpace.1 (D'.isClosed_of_isOpen oD).isCompact
  have : Pf D' := {}
  have na : ∃ x y : D', x * y ≠ y * x := by
    obtain ⟨N, κ, _, _, _, _, _, k₁, fd, cm⟩ := lc v
    obtain ⟨x, hx, y, hy, u⟩ := open_subgroup_not_commutative cm oD
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun e => u (congrArg Subtype.val e)⟩
  obtain ⟨N, κ, n1, n2, n3, n4, n5, k₁, fd, cm⟩ := isLocalCurveAction_open_covering X h2 (G.D v).subtype D'.subtype (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) ι continuous_subtype_val Subtype.val_injective oD.isOpenEmbedding_subtypeVal na (lc v)
  let i : D' →* Y.Q := (G.D v).subtype.comp D'.subtype
  have ii : Injective i := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨F, W, h, hy, c2, c3, c4, c5, c6, c7⟩ := exists_curve_of_local_action (k := k₁) (J := X.j.toMonoidHom.comp i) n1 n3 n4 n5 (X.j.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) (X.inj.comp ii)
    (eq_one_of_central_of_noncommutative_embedding X.S h2 i ii na) cm
  let ψ : D' →* Y.Q := φ.comp D'.subtype
  have ψi : Injective ψ := fun a b e => ii (mul_left_cancel (mul_right_cancel e))
  have ψA : ∀ y, y ∈ A ↔ ∃ d, ψ d = y := fun y => by
    rw [hA]
    exact ⟨fun ⟨a, d, b, e⟩ => ⟨⟨⟨d, b⟩, show g * d * g⁻¹ ∈ O from (show g * d * g⁻¹ = y from e) ▸ a⟩, e⟩, by rintro ⟨d, rfl⟩; exact ⟨d.2, d.1.1, d.1.2, rfl⟩⟩
  have ed : ∀ d : D', (∃ i g, g * ψ d * g⁻¹ ∈ Cyc (G.c i)) ↔ d ∈ ⋃₀ ((D'.subtype ⁻¹' ·) '' MarkedSurfaceGroups.VertexEdgeMarkGroups G v) := fun d => by
    rw [show d ∈ ⋃₀ ((D'.subtype ⁻¹' ·) '' MarkedSurfaceGroups.VertexEdgeMarkGroups G v) ↔ d.1 ∈ ⋃₀ MarkedSurfaceGroups.VertexEdgeMarkGroups G v from ⟨by rintro ⟨_, ⟨H, a, rfl⟩, b⟩; exact ⟨H, a, b⟩, fun ⟨H, a, b⟩ => ⟨_, ⟨H, a, rfl⟩, b⟩⟩, mem_sUnion_ml_iff, ← mem_edge_classes_iff_flag_conj G gd.1 rg k0 v d.1.2]
    exact ⟨fun ⟨i, a, m⟩ => ⟨i, a * g, by simpa [ψ, φ, mul_assoc] using m⟩, fun ⟨i, a, m⟩ => ⟨i, a * g⁻¹, by simpa [ψ, φ, mul_assoc] using m⟩⟩
  obtain ⟨V₀, v₀⟩ : ∃ V₀, V₀ ∈ W.C := by
    obtain ⟨b, e, b1⟩ := exists_flag_at_vertex G gd.1 gd.2.1 v
    obtain ⟨e', he⟩ := Y.pro O
    obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O.toSubgroup) (he ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (g * G.y b * g⁻¹)
    let d : D' := ⟨⟨G.y b ^ n, pow_mem (e ▸ G.hy b) n⟩, show g * G.y b ^ n * g⁻¹ ∈ O by rwa [← conj_pow]⟩
    have d1 : d ≠ 1 := fun o => b1 ((SurfaceGroupCocycleLayers.auxiliary_group_statement_of p Y.Q Y.odd (.inl ⟨_, _, _, Y.sf⟩) Y.pro).1 _ (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, congrArg (fun a : D' => a.1.1) o⟩))
    obtain ⟨V, pv, s, ms, sv, hs⟩ := (c5 d).1 ⟨_, ⟨_, .inr ⟨b, e, 1, one_mem _, rfl⟩, rfl⟩, show G.y b ^ n ∈ Cyc (1 * G.y b * 1⁻¹) by
      rw [one_mul, inv_one, mul_one]
      exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (G.y b))) n⟩
    exact ⟨V, by_contra fun c => d1 (hs ▸ c6 V pv c s ms sv)⟩
  refine ⟨F, W, fun s => ψ (h s), hy, fun s m => ⟨(map_eq_one_iff ψ ψi).trans (c2 s m).1, fun t n => by
    show ψ (h (s * t)) = ψ (h s) * ψ (h t)
    rw [(c2 s m).2 t n, map_mul]⟩, Set.ext fun y => ?_, fun U => c4 (U.toSubgroup.comap ψ) (U.isOpen.preimage (φc.comp continuous_subtype_val)), fun y my => ?_, fun U hU => ?_⟩
  · rw [SetLike.mem_coe, ψA]
    exact ⟨fun ⟨s, _, e⟩ => ⟨_, e⟩, fun ⟨d, e⟩ => let ⟨s, m, o⟩ := c3 d; ⟨s, m, (congrArg ψ o).trans e⟩⟩
  · obtain ⟨d, rfl⟩ := (ψA y).1 my
    rw [ed, c5]
    constructor
    · rintro ⟨V, pv, s, ms, sv, rfl⟩
      by_cases c : V ∈ W.C
      · exact ⟨V, c, s, ms, sv, rfl⟩
      · exact ⟨V₀, v₀, 1, one_mem _, one_smul _ _, by
          show ψ (h 1) = ψ (h s)
          rw [c6 V pv c s ms sv, ((c2 1 (one_mem _)).1).2 (one_mem _)]⟩
    · rintro ⟨V, c, s, ms, sv, e⟩
      exact ⟨V, (W.st V c).1, s, ms, sv, ψi e⟩
  · obtain ⟨T, fT, a⟩ := c7 ((fun e => X.j g * e * (X.j g)⁻¹) ⁻¹' U) ((show Continuous fun e : E => X.j g * e * (X.j g)⁻¹ by fun_prop).continuousAt.preimage_mem_nhds (by simpa using hU))
    refine ⟨T, fT, fun γ m => ?_⟩
    obtain ⟨z, u, e, nm, b⟩ := a γ m
    have pg : X.π (X.j g) = 1 := (X.ex _).2 ⟨g, rfl⟩
    refine ⟨_, u, nm, fun y => ?_, fun s ms => X.inj ?_⟩
    · have := n2 z.2 y
      rw [e] at this
      rw [← this]
      show ι (X.π (X.j g * z.1.1 * (X.j g)⁻¹) y) = _
      rw [map_mul, map_mul, map_inv, pg]
      simp
    · show X.j (ψ (h (γ * s * γ⁻¹))) = X.j (1 * α (X.j g * z.1.1 * (X.j g)⁻¹) (ψ (h s)) * 1⁻¹)
      rw [b s ms, one_mul, inv_one, mul_one, hα]
      have := n5 z (h s)
      show X.j (g * (κ z (h s)).1.1 * g⁻¹) = _ * X.j (g * (h s).1.1 * g⁻¹) * _
      rw [map_mul, map_mul, map_inv, show X.j (κ z (h s)).1.1 = _ from this, map_mul, map_mul, map_inv]
      show _ * (_ * X.j (h s).1.1 * _) * _ = _
      group
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.FlowsAndRange

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finrank_flows_add_card_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (o' t' : Fin k → Ω)
    (hcon : ∀ ξ : Ω → ZMod p, (∀ s, ξ (t' s) = ξ (o' s)) → ∀ ω ω', ξ ω = ξ ω')
    (W : Submodule (ZMod p) (Fin k → ZMod p)) (hW : ∀ z ∈ W, Flow p o' t' z) :
    Module.finrank (ZMod p) W + Fintype.card Ω ≤ k + 1 := by
  classical
  let M : Matrix Ω (Fin k) (ZMod p) := Matrix.of fun ω s =>
    (if t' s = ω then 1 else 0) - (if o' s = ω then 1 else 0)
  have hle : W ≤ LinearMap.ker M.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext ω
    have h := hW z hz ω
    rw [Finset.sum_filter, Finset.sum_filter] at h
    show ∑ s, M ω s * z s = 0
    simp only [M, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [h, sub_self]
  have hT : ∀ ξ : Ω → ZMod p, (M.transpose.mulVec ξ) = fun s => ξ (t' s) - ξ (o' s) := by
    intro ξ
    funext s
    show ∑ ω, M ω s * ξ ω = ξ (t' s) - ξ (o' s)
    simp only [M, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let C : ZMod p →ₗ[ZMod p] (Ω → ZMod p) :=
    { toFun := fun a _ => a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hkerT : LinearMap.ker M.transpose.mulVecLin ≤ LinearMap.range C := by
    intro ξ hξ
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hT] at hξ
    have hc := hcon ξ (fun s => sub_eq_zero.mp (congrFun hξ s))
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω0⟩⟩
    · exact ⟨0, funext fun ω => (IsEmpty.false ω).elim⟩
    · exact ⟨ξ ω0, funext fun ω => hc ω0 ω⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have e2 := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
  have e3 : Module.finrank (ZMod p) (LinearMap.ker M.transpose.mulVecLin) ≤ 1 :=
    (Submodule.finrank_mono hkerT).trans ((LinearMap.finrank_range_le C).trans (by simp))
  have e4 := Submodule.finrank_mono hle
  have e5 : Module.finrank (ZMod p) (LinearMap.range M.transpose.mulVecLin) =
      Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := by
    have := Matrix.rank_transpose M
    simpa [Matrix.rank] using this
  simp only [Module.finrank_pi, Fintype.card_fin] at e1 e2
  omega

section tree
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction D V] [ContinuousSMul D V]
  {o t : procyclicCosetSpace c → V}

theorem exists_smul_base_edge_eq (e : procyclicCosetSpace c) : ∃ (x : D), x • baseEdge c e.1 = e := by
  obtain ⟨i, q⟩ := e
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨y, ?_⟩
  show (⟨i, y • (QuotientGroup.mk 1 : D ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk y⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

theorem quotient_graph_connected (hT : isProfiniteTreeModP p c V o t)
    (ξ : MulAction.orbitRel.Quotient D V → ZMod p)
    (hξ : ∀ s, ξ (vertexOrbitClass D (t (baseEdge c s))) = ξ (vertexOrbitClass D (o (baseEdge c s)))) :
    ∀ ω ω', ξ ω = ξ ω' := by
  have : Finite (MulAction.orbitRel.Quotient D V) := finite_vertex_orbits_of_tree p c o t hT
  have hv : ∀ w : V, ∃ ω : MulAction.orbitRel.Quotient D V, ∃ x : D, x • ω.out = w := by
    intro w
    obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out D w
    exact ⟨vertexOrbitClass D w, x⁻¹, by rw [← hx, inv_smul_smul]⟩
  have hlc : IsLocallyConstant (fun v : V => ξ (vertexOrbitClass D v)) :=
    isLocallyConstant_of_locally_invariant p (fun ω : MulAction.orbitRel.Quotient D V => ω.out) hv _
      (fun w => ⟨⊤, by simp, fun u _ => by rw [orbitClass_smul]⟩)
  let f : locallyConstantModP p V := ⟨fun v => ξ (vertexOrbitClass D v), hlc⟩
  obtain ⟨-, -, heo, het, -, hker, -⟩ := hT
  obtain ⟨s0, hs0⟩ := hker f (fun e => by
    obtain ⟨x, hx⟩ := exists_smul_base_edge_eq e
    show ξ (vertexOrbitClass D (t e)) = ξ (vertexOrbitClass D (o e))
    rw [← hx, het, heo, orbitClass_smul, orbitClass_smul]
    exact hξ e.1)
  have hall : ∀ ω : MulAction.orbitRel.Quotient D V, ξ ω = s0 := by
    intro ω
    have h := hs0 ω.out
    have e : vertexOrbitClass D ω.out = ω := Quotient.out_eq ω
    change ξ (vertexOrbitClass D ω.out) = s0 at h
    rwa [e] at h
  intro ω ω'
  rw [hall, hall]

open Classical in
def orbitRepFixing (w : V) (ω : MulAction.orbitRel.Quotient D V) : V :=
  if ω = vertexOrbitClass D w then w else ω.out

theorem orbit_orbitRepFixing (w : V) (ω : MulAction.orbitRel.Quotient D V) :
    vertexOrbitClass D (orbitRepFixing w ω) = ω := by
  unfold orbitRepFixing
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq ω

theorem orbitRepFixing_self (w : V) : orbitRepFixing w (vertexOrbitClass D w) = w := by
  unfold orbitRepFixing; simp

theorem exists_smul_orbitRepFixing_eq (w : V) :
    ∀ v : V, ∃ ω : MulAction.orbitRel.Quotient D V, ∃ x : D, x • orbitRepFixing w ω = v := fun v =>
  ⟨vertexOrbitClass D v, (orbitClass_eq_iff_exists_smul D _ _).mp (orbit_orbitRepFixing w _).symm⟩

theorem eq_of_smul_orbitRepFixing_eq (w : V) : ∀ (ω ω' : MulAction.orbitRel.Quotient D V) (x : D),
    x • orbitRepFixing w ω = orbitRepFixing w ω' → ω = ω' := by
  intro ω ω' x h
  rw [← orbit_orbitRepFixing w ω, ← orbit_orbitRepFixing w ω', ← h, orbitClass_smul]

theorem edge_generator_smul_endpoint (hT : isProfiniteTreeModP p c V o t) (q : Fin k × Bool) :
    c q.1 • baseEdgeEndpoint c o t q = baseEdgeEndpoint c o t q :=
  smul_edge_endpoint_eq_of_mem_cyc p c o t hT q.1 q.2 (c q.1) (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))

theorem contHomZMod_map_conj (χ : D → ZMod p) (hχ : χ ∈ locallyConstantHomsZMod p D) (x y : D) : χ (x⁻¹ * y * x) = χ y := by
  obtain ⟨-, hadd⟩ := hχ
  have h1 : χ 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    linear_combination -this
  have h2 : χ x⁻¹ + χ x = 0 := by rw [← hadd, inv_mul_cancel, h1]
  rw [hadd, hadd]
  linear_combination h2

theorem homOnSubgroup_zero (S : Subgroup D) : isLocallyConstantHomZMod p S (fun _ : D => (0 : ZMod p)) :=
  ⟨IsLocallyConstant.const 0, fun _ _ _ _ => by simp⟩

theorem homOnSubgroup_linear_combination (S : Subgroup D) (l l' : D → ZMod p) (hl : isLocallyConstantHomZMod p S l)
    (hl' : isLocallyConstantHomZMod p S l') (a a' : ZMod p) : isLocallyConstantHomZMod p S (fun y => a * l y + a' * l' y) :=
  ⟨(hl.1.comp (fun z => a * z)).add (hl'.1.comp (fun z => a' * z)), fun x hx y hy => by
    show a * l (x * y) + a' * l' (x * y) = (a * l x + a' * l' x) + (a * l y + a' * l' y)
    rw [hl.2 x hx y hy, hl'.2 x hx y hy]; ring⟩

theorem vertex_hom_eq_zero_of_vanishes_on_flags (hT : isProfiniteTreeModP p c V o t)
    (hH0 : ∀ χ ∈ locallyConstantHomsZMod p D, (∀ s, χ (c s) = 0) → ∀ (v : V) (y : D), y • v = v → χ y = 0)
    (w : V) (h : D → ZMod p) (hh : isLocallyConstantHomZMod p (MulAction.stabilizer D w) h)
    (hfl : ∀ (q : Fin k × Bool) (x : D), x • w = baseEdgeEndpoint c o t q → h (x⁻¹ * c q.1 * x) = 0) :
    ∀ y ∈ MulAction.stabilizer D w, h y = 0 := by
  classical
  let h' : MulAction.orbitRel.Quotient D V → D → ZMod p := fun ω =>
    if ω = vertexOrbitClass D w then h else fun _ => 0
  have hHom : ∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer D (orbitRepFixing w ω)) (h' ω) := by
    intro ω
    by_cases hω : ω = vertexOrbitClass D w
    · subst hω
      simp only [h', if_true, orbitRepFixing_self]
      exact hh
    · simp only [h', hω, if_false]
      exact homOnSubgroup_zero p _
  have hflag : ∀ ω (x : D) (q : Fin k × Bool), x • orbitRepFixing w ω = baseEdgeEndpoint c o t q →
      h' ω (x⁻¹ * c q.1 * x) = 0 := by
    intro ω x q hx
    by_cases hω : ω = vertexOrbitClass D w
    · subst hω
      simp only [h', if_true]
      rw [orbitRepFixing_self] at hx
      exact hfl q x hx
    · simp [h', hω]
  obtain ⟨χ, hχlc, hχadd, hχeq⟩ := vertexHomExtension_holds p D k c V o t hT _ (orbitRepFixing w) (exists_smul_orbitRepFixing_eq w)
    (eq_of_smul_orbitRepFixing_eq w) h' hHom (fun i ω ω' x x' hx hx' => by
      rw [hflag ω x (i, true) hx, hflag ω' x' (i, false) hx'])
  have hχH : χ ∈ locallyConstantHomsZMod p D := ⟨hχlc, hχadd⟩
  have hχc : ∀ s, χ (c s) = 0 := by
    intro s
    obtain ⟨ω, x, hx⟩ := exists_smul_orbitRepFixing_eq (D := D) w (baseEdgeEndpoint c o t (s, false))
    have hmem : x⁻¹ * c s * x ∈ MulAction.stabilizer D (orbitRepFixing w ω) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hx]
      have := edge_generator_smul_endpoint p hT (s, false)
      simp only at this
      rw [this, ← hx, inv_smul_smul]
    rw [← contHomZMod_map_conj p χ hχH x (c s), hχeq ω _ hmem]
    exact hflag ω x (s, false) hx
  intro y hy
  have hy' : y ∈ MulAction.stabilizer D (orbitRepFixing w (vertexOrbitClass D w)) := by
    rw [orbitRepFixing_self]; exact hy
  have := hχeq _ y hy'
  simp only [h', if_true] at this
  rw [← this]
  exact hH0 χ hχH hχc w y hy
end tree
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows

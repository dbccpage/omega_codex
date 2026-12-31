import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Layers

open Filter Topology

variable (p : ℕ) {E E' : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E']
  [TopologicalSpace E']

def proPResidual (P : Subgroup E) : Subgroup E :=
  (Subgroup.closure {y | ∃ x ∈ P, MapClusterPt y atTop fun n : ℕ => x ^ p ^ n}).topologicalClosure

variable {p} {P W : Subgroup E}

theorem isClosed_proPResidual : IsClosed (proPResidual p P : Set E) :=
  Subgroup.isClosed_topologicalClosure _

theorem mem_proPResidual {x y : E} (hx : x ∈ P) (h : MapClusterPt y atTop fun n : ℕ => x ^ p ^ n) :
    y ∈ proPResidual p P :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, hx, h⟩)

theorem proPResidual_le_of_mapClusterPt (hW : IsClosed (W : Set E))
    (h : ∀ x ∈ P, ∀ y, (MapClusterPt y atTop fun n : ℕ => x ^ p ^ n) → y ∈ W) : proPResidual p P ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun y ⟨x, hx, hy⟩ => h x hx y hy) hW

theorem proPResidual_le (hW : IsClosed (W : Set E)) (h : ∀ x ∈ P, ∃ n, x ^ p ^ n ∈ W) :
    proPResidual p P ≤ W := by
  refine proPResidual_le_of_mapClusterPt hW fun x hx y hy => hW.mem_of_mapClusterPt hy ?_
  obtain ⟨n, hn⟩ := h x hx
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact W.pow_mem hn _

instance proPResidual_normal [hP : P.Normal] : (proPResidual p P).Normal := by
  refine ⟨fun y hy e => ?_⟩
  have hc : Continuous fun x : E => e * x * e⁻¹ := by fun_prop
  refine proPResidual_le_of_mapClusterPt (W := (proPResidual p P).comap (MulAut.conj e).toMonoidHom)
    (isClosed_proPResidual.preimage hc) (fun x hx z hz => ?_) hy
  refine mem_proPResidual (hP.conj_mem x hx e) ?_
  simpa [Function.comp_def] using hz.continuousAt_comp hc.continuousAt

theorem proPResidual_le_ker_iff [CompactSpace E] [T2Space E'] (f : E →ₜ* E') :
    proPResidual p P ≤ f.toMonoidHom.ker ↔ ∀ x ∈ P, Tendsto (fun n : ℕ => f x ^ p ^ n) atTop (𝓝 1) := by
  constructor
  · refine fun h x hx => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n : ℕ => x ^ p ^ n) (by simp)
    have h₁ : f y = 1 := h (mem_proPResidual hx (mapClusterPt_iff_ultrafilter.2 ⟨U, hU, hy⟩))
    simpa [Function.comp_def, h₁] using ((map_continuous f).tendsto y).comp hy
  · refine fun h => proPResidual_le_of_mapClusterPt (isClosed_singleton.preimage f.continuous)
      fun x hx y hy => ?_
    obtain ⟨U, hU, hy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    refine tendsto_nhds_unique ?_ ((h x hx).mono_left hU)
    simpa [Function.comp_def] using ((map_continuous f).tendsto y).comp hy

theorem eq_zero_of_mem_proPResidual [Fact p.Prime] [T2Space E] [CompactSpace E'] (i : E' →ₜ* E)
    (hi : Function.Injective i) (hP : ∀ x ∈ P, ∃ n y, i y = x ^ p ^ n) {h : E' → ℚ_[p]}
    (hc : Continuous h) (ha : ∀ x y, h (x * y) = h x + h y) {z : E'} (hz : i z ∈ proPResidual p P) :
    h z = 0 := by
  let φ : E' →* Multiplicative ℚ_[p] := .mk' (fun x => .ofAdd (h x)) ha
  refine eq_of_forall_dist_le fun ε hε => ?_
  let B := (IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] hε).toAddSubgroup.toSubgroup.comap φ
  have hB : IsClosed (B : Set E') := Metric.isClosed_closedBall.preimage hc
  obtain ⟨y, hy, e⟩ : i z ∈ B.map i.toMonoidHom := by
    refine proPResidual_le (hB.isCompact.image i.continuous).isClosed (fun x hx => ?_) hz
    obtain ⟨n, y, hy⟩ := hP x hx
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (h y)
    rw [zero_mul] at this
    obtain ⟨m, hm⟩ := (this.eventually_mem (Metric.closedBall_mem_nhds 0 hε)).exists
    refine ⟨n + m, y ^ p ^ m, ?_, by simp [hy, pow_add, pow_mul]⟩
    have : h (y ^ p ^ m) = p ^ m • h y := φ.map_pow y _
    change h (y ^ p ^ m) ∈ Metric.closedBall 0 ε
    rwa [this, nsmul_eq_mul, Nat.cast_pow]
  exact hi e ▸ hy

end MainClauses.AnabelianReciprocity.Tower.Forms.Layers

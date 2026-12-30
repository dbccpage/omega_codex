import Gln.ForMathlib.ValuedLattice.Basic

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] (S : Sublattice L)

theorem CompleteMetricLattice.exists_minimal_of_isClosed {s : Set L} (closed : IsClosed s)
    (nonempty : s.Nonempty) : ∃ a, Minimal (· ∈ s) a := by
  refine zorn_ge₀ s fun c subset chain => ?_
  obtain rfl | ne := c.eq_empty_or_nonempty
  · simpa using! nonempty
  have := ne.to_subtype
  have := chain.directedOn.isCodirectedOrder
  have limit := InfConvergenceClass.tendsto_coe_atBot_isGLB _ c (isGLB_sInf c)
  exact ⟨sInf c, closed.mem_of_tendsto limit (.of_forall fun a => subset a.2), fun _ => sInf_le⟩

def Sublattice.closure : Sublattice L where
  carrier := _root_.closure S
  supClosed' _ ha _ hb := map_mem_closure₂ continuous_sup ha hb fun _ h _ => S.sup_mem h
  infClosed' _ ha _ hb := map_mem_closure₂ continuous_inf ha hb fun _ h _ => S.inf_mem h

@[reducible] noncomputable def CompleteMetricLattice.ofClosure (bot : ⊥ ∈ S) (top : ⊤ ∈ S) :
    CompleteMetricLattice S.closure :=
  letI : BoundedOrder S.closure := Subtype.boundedOrder (subset_closure bot) (subset_closure top)
  letI : MetricLattice S.closure :=
    { val a := val a.1
      val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
      dist_eq a b := dist_eq a.1 b.1 }
  haveI : CompleteSpace S.closure := isClosed_closure.completeSpace_coe
  .ofBounded _ (val_bot (L := L))

variable {S} in
theorem MetricLatticeHom.exists_extension_of_dense (dense : Dense (S : Set L)) {g : L → L'}
    (mono : Monotone g) (mass_le : mass L' ≤ mass L) (val_eq : ∀ a ∈ S, val (g a) = val a) :
    ∃ f : MetricLatticeHom L L', ∀ a ∈ S, f a = g a := by
  have dist_le (a b : S) : dist (g a) (g b) ≤ dist a.1 b := by
    simp only [dist_eq_val_add_sub, val_eq _ a.2, val_eq _ b.2, ← val_eq _ (S.inf_mem a.2 b.2)]
    linarith [val_mono (mono.map_inf_le a b)]
  replace dense := dense.denseRange_val
  obtain ⟨f, lipschitz, f_apply⟩ :=
    dense.exists_lipschitzWith_extension (C := 1) fun a b => (dist_le a b).trans_eq (one_mul _).symm
  have continuous := lipschitz.continuous
  have map_inf_le : ∀ x y, f (x ⊓ y) ≤ f y :=
    dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) fun a b => by
      simpa only [f_apply ⟨_, S.inf_mem a.2 b.2⟩, f_apply] using mono inf_le_right
  have val_map (x : L) : val (f x) = val x :=
    dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
      rw [f_apply, val_eq _ a.2]
  exact ⟨⟨⟨f, fun x y le => by simpa [le] using map_inf_le x y⟩, val_map,
    eq_top_of_mass_le (mass_le.trans (val_map ⊤).ge)⟩, fun a ha => f_apply ⟨a, ha⟩⟩

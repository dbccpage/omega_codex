import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : X → Prop}

variable (X) in
def generic : Filter X where
  sets := {s | Dense (interior s)}
  univ_sets := by simp
  sets_of_superset h hst := h.mono (interior_mono hst)
  inter_sets hs ht := by simpa using Dense.inter_of_isOpen_left hs ht isOpen_interior

theorem eventually_generic : (∀ᶠ x in generic X, P x) ↔ ∀ x, ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, P z :=
  forall_congr' fun _ => mem_closure_iff_frequently.trans (by simp only [mem_interior_iff_mem_nhds]; rfl)

theorem generic_nhds (h : ∀ᶠ x in generic X, P x) : ∀ᶠ x in generic X, ∀ᶠ y in 𝓝 x, P y := by
  simpa only [eventually_generic, eventually_eventually_nhds] using h

theorem generic_frequently (h : ∀ᶠ x in generic X, P x) (x : X) : ∃ᶠ y in 𝓝 x, P y :=
  (eventually_generic.1 h x).mono fun _ h => h.self_of_nhds

instance instNeBotGenericOfNonempty [h : Nonempty X] : (generic X).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ hs => (generic_frequently hs h.some).exists

theorem generic_frequently_and {Q : X → Prop} (h : ∀ᶠ x in generic X, P x) (hQ : ∀ x, ∃ᶠ y in 𝓝 x, Q y) (x : X) :
    ∃ᶠ y in 𝓝 x, P y ∧ Q y :=
  frequently_frequently_nhds.1 ((eventually_generic.1 h x).mono fun y hy => hy.and_frequently (hQ y))

theorem tendsto_generic {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) : Tendsto f (generic X) (generic Y) :=
  fun _ h => (Dense.preimage h ho).mono (preimage_interior_subset_interior_preimage hc)

theorem generic_homeomorph (f : Y ≃ₜ X) (h : ∀ᶠ x in generic X, P x) : ∀ᶠ y in generic Y, P (f y) :=
  tendsto_generic f.continuous f.isOpenMap h

theorem generic_fst (h : ∀ᶠ x in generic X, P x) : ∀ᶠ q in generic (X × Y), P q.1 :=
  tendsto_generic continuous_fst isOpenMap_fst h

theorem generic_snd (h : ∀ᶠ x in generic X, P x) : ∀ᶠ q in generic (Y × X), P q.2 :=
  tendsto_generic continuous_snd isOpenMap_snd h

theorem generic_exists {P : X × Y → Prop} {Q : Y → Prop} {y : Y} (h : ∀ᶠ q in generic (X × Y), P q)
    (hQ : ∀ᶠ y in 𝓝 y, Q y) : ∀ᶠ x in generic X, ∃ y, Q y ∧ P (x, y) :=
  eventually_generic.2 fun x => (continuous_fst.tendsto (x, y)).frequently <|
    ((eventually_generic.1 h (x, y)).and_eventually (hQ.prod_inr_nhds x)).mono fun q hq =>
      hq.1.curry_nhds.mono fun _ h => ⟨q.2, hq.2, h.self_of_nhds⟩

theorem generic_ne_zero {f : X → ℂ} (hf : ∀ᶠ x in generic X, ContinuousAt f x) (h : ∀ x, ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∀ᶠ x in generic X, f x ≠ 0 :=
  eventually_generic.2 fun x => (generic_frequently_and hf h x).mono fun _ h => h.1.eventually_ne h.2

theorem generic_eventually_eq_zero {f : X → ℂ} (hf : ∀ᶠ x in generic X, ContinuousAt f x) :
    ∀ᶠ x in generic X, f x = 0 → ∀ᶠ y in 𝓝 x, f y = 0 := by
  refine eventually_generic.2 fun x => frequently_frequently_nhds.1 ((eventually_generic.1 hf x).mono fun y hy => ?_)
  by_cases h : ∀ᶠ z in 𝓝 y, f z = 0
  · exact h.eventually_nhds.eventually_nhds.frequently.mono fun _ h => h.mono fun _ h _ => h
  · exact (hy.and_frequently (not_eventually.1 h)).mono fun _ h => (h.1.eventually_ne h.2).mono fun _ h => h.elim

variable [AddCommGroup X] [IsTopologicalAddGroup X]

theorem generic_add_const (h : ∀ᶠ x in generic X, P x) (a : X) : ∀ᶠ x in generic X, P (x + a) :=
  generic_homeomorph (.addRight a) h

theorem generic_add (h : ∀ᶠ x in generic X, P x) : ∀ᶠ q in generic (X × X), P (q.1 + q.2) :=
  generic_homeomorph (P := fun q : X × X => P q.2) (.shearAddRight X) (generic_snd h)

theorem generic_shear {P : X × X → Prop} (h : ∀ᶠ q in generic (X × X), P q) :
    ∀ᶠ q in generic (X × X), P (q.1 - q.2, q.2) :=
  generic_homeomorph ⟨⟨fun q => (q.1 - q.2, q.2), fun q => (q.1 + q.2, q.2), fun _ => by simp, fun _ => by simp⟩,
    by fun_prop, by fun_prop⟩ h

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic

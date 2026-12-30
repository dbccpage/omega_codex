import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Mathlib.Topology.LocallyConstant.Basic
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

private theorem isLocallyConstant_of_isContinuousHomOn {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {π : Subgroup Q} {A : Type} [Group A] {χ : Q → A} (h : IsContinuousHomOn₂ π χ) :
    IsLocallyConstant (fun x : π => χ x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro q
  have hc : Continuous (fun x : π => q⁻¹ * x) := continuous_const.mul continuous_id
  have := h.2.preimage hc
  convert this using 1
  ext x
  have e := h.1 q q.2 (q⁻¹ * x : π) (q⁻¹ * x).2
  have e2 : (q : Q) * ((q⁻¹ * x : π) : Q) = x := by simp
  rw [e2] at e
  show χ x = χ q ↔ χ ((q⁻¹ * x : π) : Q) = 1
  rw [e, mul_eq_left]

private theorem map_one_of_mul_on_subgroup {Q : Type} [Group Q] {π : Subgroup Q} {A : Type} [Group A] {χ : Q → A}
    (h : ∀ a ∈ π, ∀ b ∈ π, χ (a * b) = χ a * χ b) : χ 1 = 1 := by
  have := h 1 π.one_mem 1 π.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

private theorem map_inv_of_map_mul_on_subgroup {Q : Type} [Group Q] {π : Subgroup Q} {A : Type} [Group A] {χ : Q → A}
    (h : ∀ a ∈ π, ∀ b ∈ π, χ (a * b) = χ a * χ b) {x : Q} (hx : x ∈ π) : χ x⁻¹ = (χ x)⁻¹ := by
  have := h _ (π.inv_mem hx) x hx
  rw [inv_mul_cancel, map_one_of_mul_on_subgroup h] at this
  exact eq_inv_of_mul_eq_one_left this.symm

private theorem generator_mem_of_eq_cl_range {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {ι : Type}
    {π : Subgroup Q} {ξ : ι → Q} (hπ : π = cl (Set.range ξ)) (i : ι) : ξ i ∈ π := by
  rw [hπ]
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)

private theorem hom_eqOn_of_eq_on_generators {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {ι : Type}
    {π : Subgroup Q} {ξ : ι → Q} (hπ : π = cl (Set.range ξ)) {A C : Type} [Group A] [Group C]
    {χ : Q → A} {ψ : Q → C} (f : A →* C) (h1 : IsContinuousHomOn₂ π χ) (h2 : IsContinuousHomOn₂ π ψ)
    (h : ∀ i, f (χ (ξ i)) = ψ (ξ i)) : ∀ q ∈ π, f (χ q) = ψ q := by
  let K : Subgroup Q :=
    { carrier := {x | x ∈ π ∧ f (χ x) = ψ x}
      one_mem' := ⟨π.one_mem, by rw [map_one_of_mul_on_subgroup h1.1, map_one_of_mul_on_subgroup h2.1, map_one]⟩
      mul_mem' := fun {a b} ha hb => ⟨π.mul_mem ha.1 hb.1, by
        rw [h1.1 a ha.1 b hb.1, h2.1 a ha.1 b hb.1, map_mul, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha => ⟨π.inv_mem ha.1, by
        rw [map_inv_of_map_mul_on_subgroup h1.1 ha.1, map_inv_of_map_mul_on_subgroup h2.1 ha.1, map_inv, ha.2]⟩ }
  have hcl : IsClosed (π : Set Q) := by
    rw [hπ]; exact Subgroup.isClosed_topologicalClosure _
  have hE : IsClosed {x : π | f (χ x) = ψ x} :=
    ⟨((isLocallyConstant_of_isContinuousHomOn h1).prodMk (isLocallyConstant_of_isContinuousHomOn h2)) {p | ¬ f p.1 = p.2}⟩
  have hK : IsClosed (K : Set Q) := by
    have := hcl.isClosedMap_subtype_val _ hE
    convert this using 1
    ext x
    constructor
    · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  have hle : cl (Set.range ξ) ≤ K := by
    apply Subgroup.topologicalClosure_minimal _ _ hK
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨generator_mem_of_eq_cl_range hπ i, h i⟩
  intro q hq
  exact (hle (hπ ▸ hq)).2

theorem Fr_lift {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {ι : Type}
    {π : Subgroup Q} {ξ : ι → Q} (hF : Fr π ξ)
    {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    (hB : ∀ U ∈ nhds (1 : B), ∃ V : Subgroup B, V.Normal ∧ IsOpen (V : Set B) ∧ (V : Set B) ⊆ U)
    (b : ι → B) :
    ∃ σ : Q → B, (∀ a ∈ π, ∀ c ∈ π, σ (a * c) = σ a * σ c) ∧ ContinuousOn σ π ∧ ∀ i, σ (ξ i) = b i := by
  have hB' : ∀ U ∈ nhds (1 : B), ∃ V : OpenNormalSubgroup B, ∀ x ∈ V.toSubgroup, x ∈ U := by
    intro U hU
    obtain ⟨V, hn, ho, hs⟩ := hB U hU
    exact ⟨⟨⟨V, ho⟩, hn⟩, fun x hx => hs hx⟩
  have hex : ∀ V : OpenNormalSubgroup B, ∃ χ : Q → B ⧸ V.toSubgroup,
      IsContinuousHomOn₂ π χ ∧ ∀ i, χ (ξ i) = (b i : B ⧸ V.toSubgroup) := by
    intro V
    have : Finite (B ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.toOpenSubgroup.isOpen
    exact hF.2 _ _
  choose s hs hsb using hex
  have sep : ∀ x y : B, (∀ V : OpenNormalSubgroup B, (x : B ⧸ V.toSubgroup) = y) → x = y := by
    intro x y h
    by_contra hne
    have h1 : (1 : B) ≠ x⁻¹ * y := fun e => hne (inv_mul_eq_one.1 e.symm)
    obtain ⟨V, hV⟩ := hB' _ (compl_singleton_mem_nhds h1)
    exact hV _ (QuotientGroup.eq.1 (h V)) rfl
  have compat : ∀ V W : OpenNormalSubgroup B, V.toSubgroup ≤ W.toSubgroup → ∀ q ∈ π, ∀ x : B,
      (x : B ⧸ V.toSubgroup) = s V q → (x : B ⧸ W.toSubgroup) = s W q := by
    intro V W hle q hq x hx
    have := hom_eqOn_of_eq_on_generators hF.1 (QuotientGroup.map V.toSubgroup W.toSubgroup (MonoidHom.id B) hle)
      (hs V) (hs W) (fun i => by rw [hsb, hsb]; rfl) q hq
    rw [← this, ← hx]; rfl
  have pt : ∀ q : Q, ∃ x : B, q ∈ π → ∀ V : OpenNormalSubgroup B, (x : B ⧸ V.toSubgroup) = s V q := by
    intro q
    by_cases hq : q ∈ π
    swap
    · exact ⟨1, fun h => absurd h hq⟩
    have : Nonempty (OpenNormalSubgroup B) := ⟨(hB' Set.univ Filter.univ_mem).choose⟩
    have hc : ∀ V : OpenNormalSubgroup B, IsClosed {x : B | (x : B ⧸ V.toSubgroup) = s V q} := by
      intro V
      obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (s V q)
      have := V.toOpenSubgroup.isClosed.preimage
        (show Continuous (fun x : B => x⁻¹ * y) from continuous_inv.mul continuous_const)
      convert this using 1
      ext x
      rw [← hy]
      exact QuotientGroup.eq
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun V : OpenNormalSubgroup B => {x : B | (x : B ⧸ V.toSubgroup) = s V q})
      (fun V W => ⟨V ⊓ W, fun x hx => compat (V ⊓ W) V (fun _ h => h.1) q hq x hx,
        fun x hx => compat (V ⊓ W) W (fun _ h => h.2) q hq x hx⟩)
      (fun V => QuotientGroup.mk_surjective (s V q)) (fun V => (hc V).isCompact) hc
    exact ⟨x, fun _ V => Set.mem_iInter.1 hx V⟩
  choose σ hσ using pt
  refine ⟨σ, fun a ha c hc => sep _ _ fun V => ?_, ?_, fun i => sep _ _ fun V => ?_⟩
  · rw [QuotientGroup.mk_mul, hσ _ (π.mul_mem ha hc), hσ _ ha, hσ _ hc, (hs V).1 a ha c hc]
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro q U hU
    have hU' : (fun x => σ q * x) ⁻¹' U ∈ nhds (1 : B) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨V, hV⟩ := hB' _ hU'
    have hev := (isLocallyConstant_of_isContinuousHomOn (hs V)).eventually_eq q
    refine Filter.mem_map.2 (Filter.mem_of_superset hev fun x hx => ?_)
    have e : (σ q : B ⧸ V.toSubgroup) = σ x := by
      rw [hσ _ q.2, hσ _ x.2]; exact Eq.symm hx
    have := hV _ (QuotientGroup.eq.1 e)
    simpa using this
  · rw [hσ _ (generator_mem_of_eq_cl_range hF.1 i), hsb]
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

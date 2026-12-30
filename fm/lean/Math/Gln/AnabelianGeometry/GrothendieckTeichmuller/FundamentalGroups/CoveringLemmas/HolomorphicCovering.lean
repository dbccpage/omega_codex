import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part01

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set

section
variable {X H : Type} [TopologicalSpace X] [Group H]

private def Cv (_φ : X → X → H) (F : Type) : Type := X × F

private instance cocycleCoverTopology (φ : X → X → H) (F : Type) [MulAction H F] : TopologicalSpace (Cv φ F) :=
  covT φ F

private def HolomorphicCoveringSet (φ : X → X → H) (p : X) : Set X :=
  interior {q | ∀ᶠ r in 𝓝 q, φ p r = φ q r * φ p q}

variable {φ : X → X → H} {F : Type} [MulAction H F]

private theorem self_mem_holomorphicCoveringSet (h : Coc φ) (p : X) : p ∈ HolomorphicCoveringSet φ p := mem_interior_iff_mem_nhds.2 (h p)

private theorem eventually_cocycle_of_mem_Vv {p q : X} (hq : q ∈ HolomorphicCoveringSet φ p) : ∀ᶠ r in 𝓝 q, φ p r = φ q r * φ p q :=
  interior_subset (s := {q | ∀ᶠ r in 𝓝 q, φ p r = φ q r * φ p q}) hq

private theorem diag_one (h : Coc φ) (p : X) : φ p p = 1 := by
  have := (h p).self_of_nhds.self_of_nhds
  simpa using this

private theorem sheet_open (p : X) (c : F) :
    IsOpen {w : Cv φ F | w.1 ∈ HolomorphicCoveringSet φ p ∧ w.2 = φ p w.1 • c} := by
  intro w hw
  filter_upwards [isOpen_interior.mem_nhds hw.1, eventually_cocycle_of_mem_Vv hw.1] with q h1 h2
  refine ⟨h1, ?_⟩
  show φ w.1 q • w.2 = φ p q • c
  rw [h2, hw.2, mul_smul]

private theorem fst_cont : Continuous (fun w : Cv φ F => w.1) :=
  ⟨fun _ hU _ hw => hU.mem_nhds hw⟩

private theorem cont_iff (h : Coc φ) {Z : Type} [TopologicalSpace Z] (f : Z → X) (ψ : Z → F)
    (hf : Continuous f) : @Continuous Z (Cv φ F) _ _ (fun z => (f z, ψ z)) ↔
      ∀ t, ∀ᶠ s in 𝓝 t, ψ s = φ (f t) (f s) • ψ t := by
  constructor
  · intro hc t
    have h1 := (sheet_open (φ := φ) (f t) (ψ t)).preimage hc
    have h2 := h1.mem_nhds (x := t) ⟨self_mem_holomorphicCoveringSet h _, by
      show ψ t = φ (f t) (f t) • ψ t
      rw [diag_one h, one_smul]⟩
    filter_upwards [h2] with s hs using hs.2
  · intro hψ
    refine ⟨fun W hW => isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    have h1 := (hf.tendsto t).eventually (hW (f t, ψ t) ht)
    filter_upwards [h1, hψ t] with s h2 h3
    show W (f s, ψ s)
    rw [h3]
    exact h2

private theorem cov (h : Coc φ) : IsCoveringMap (fun w : Cv φ F => w.1) := by
  intro p
  let _ : TopologicalSpace F := ⊥
  have hd : DiscreteTopology F := ⟨rfl⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
    ⟨hd, HolomorphicCoveringSet φ p, self_mem_holomorphicCoveringSet h p, isOpen_interior, isOpen_interior.preimage fst_cont,
      { toFun := fun w => (⟨w.1.1, w.2⟩, (φ p w.1.1)⁻¹ • w.1.2)
        invFun := fun z => ⟨(z.1.1, φ p z.1.1 • z.2), z.1.2⟩
        left_inv := fun w => Subtype.ext (Prod.ext rfl (smul_inv_smul _ _))
        right_inv := fun z => Prod.ext rfl (inv_smul_smul _ _)
        continuous_toFun := ?_
        continuous_invFun := ?_ }, fun _ => rfl⟩
  · refine Continuous.prodMk ((fst_cont.comp continuous_subtype_val).subtype_mk _) ?_
    refine continuous_discrete_rng.2 fun c => ?_
    refine Eq.subst (motive := IsOpen) (Eq.symm (Set.ext fun w => ?_)) <| (sheet_open (φ := φ) p c).preimage
      (continuous_subtype_val (p := fun w : Cv φ F => w.1 ∈ HolomorphicCoveringSet φ p))
    exact inv_smul_eq_iff.trans ⟨fun e => ⟨w.2, e⟩, fun e => e.2⟩
  · refine Continuous.subtype_mk ?_ _
    have hf : Continuous fun z : HolomorphicCoveringSet φ p × F => z.1.1 := continuous_subtype_val.comp continuous_fst
    refine (cont_iff h _ (fun z : HolomorphicCoveringSet φ p × F => φ p z.1.1 • z.2) hf).2 fun t => ?_
    have h1 : ∀ᶠ s : HolomorphicCoveringSet φ p × F in 𝓝 t, s.2 = t.2 :=
      (continuous_snd.tendsto t).eventually ((isOpen_discrete {t.2}).mem_nhds rfl)
    filter_upwards [h1, (hf.tendsto t).eventually (eventually_cocycle_of_mem_Vv t.1.2)] with s h2 h3
    rw [h3, h2, mul_smul]

end

theorem holonomy_cover_holds  :
    HolCov := by
  intro X H F _ _ _ φ h
  exact ⟨cov h, fun Z _ f ψ hf => cont_iff h f ψ hf⟩

end PadicSections.GrothendieckTeichmullerTheory.T

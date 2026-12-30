import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.TopForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Transfer
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {d p : ℕ} [Fact p.Prime] {C C' : Coordinates F d}
  {W : IntermediateField Qbar F} {t e : Set F} {s f : F} {z : Point F}

variable (C t) in
def wronskians : Set F :=
  Set.image2 (fun s (y : Fin d → F) => s ^ (d + 1) * C.jacobian fun i => y i / s) t {y | ∀ i, y i ∈ t} \ {0}

theorem span_eq_singleton (h : z.InChart e s) (h₀ : s ≠ 0) : Submodule.span z.ring e = z.ring ∙ s :=
  le_antisymm (Submodule.span_le.2 fun _ hf =>
      Submodule.mem_span_singleton.2 ⟨⟨_, h.2 _ hf⟩, div_mul_cancel₀ _ h₀⟩)
    (Submodule.span_mono (Set.singleton_subset_iff.2 h.1))

variable (ht : IsLinearSystem W t) (hx : ∀ i, C.x i ∈ W)
include ht hx

theorem wronskians_subset : wronskians C t ⊆ W := by
  rintro _ ⟨⟨s, hs, y, hy, rfl⟩, -⟩
  exact mul_mem (pow_mem (ht.subset hs) _)
    (C.jacobian_mem hx fun i => div_mem (ht.subset (hy i)) (ht.subset hs))

theorem topForm_div_mem_stalk (hC : C'.IsEtaleAt W t z) (he : IsFree W t e) (hs : z.InChart e s)
    (hf : f ∈ C.topForms e) (hW : f ∈ W) : f / (s * C.jacobian C'.x) ∈ z.stalk W t :=
  hC.div_mem_stalk ht hx (he.1.subset hs.1) (fun _ => he.div_mem_stalk ht hs) hf hW

theorem wronskian_div_mem_stalk (hs : z.InChart t s) (hC : C'.IsEtaleAt W t z) (hf : f ∈ wronskians C t) :
    f / (s ^ (d + 1) * C.jacobian C'.x) ∈ z.stalk W t := by
  refine topForm_div_mem_stalk ht hx hC (ht.isFree.pow ht _) (hs.pow _) ?_ (wronskians_subset ht hx hf)
  obtain ⟨s, hs, y, hy, rfl⟩ := hf.1
  exact C.wronskian_mem_topForms (mem_sections_of_mem hs (ht.subset hs))
    fun i => mem_sections_of_mem (hy i) (ht.subset (hy i))

theorem inChart_wronskians (hs : z.InChart t s) (hC : C'.IsEtaleAt W t z) (h : ∀ i, C'.x i * s ∈ t) :
    z.InChart (wronskians C t) (s ^ (d + 1) * C.jacobian C'.x) :=
  ⟨⟨⟨s, hs.1, _, h, by simp [ht.ne_zero hs.1]⟩,
      mul_ne_zero (pow_ne_zero _ (ht.ne_zero hs.1)) (C.jacobian_ne_zero C')⟩,
    fun _ hf => Point.mem_ring_of_mem_stalk (wronskian_div_mem_stalk ht hx hs hC hf)⟩

omit ht hx in
theorem isFree_wronskians (B : PeriodMap p F) (hx : ∀ i, C.x i ∈ B.X) : IsFree B.X B.t (wronskians C B.t) := by
  have ht := B.isLinearSystem
  have h (z : Point F) : ∃ s ∈ wronskians C B.t, ∀ f ∈ wronskians C B.t, f / s ∈ z.stalk B.X B.t :=
    let ⟨_, hs⟩ := ht.exists_inChart z
    let ⟨_, hC, h⟩ := B.exists_isEtaleAt C hs
    ⟨_, (inChart_wronskians ht hx hs hC h).1, fun _ => wronskian_div_mem_stalk ht hx hs hC⟩
  exact ⟨⟨(ht.finite.image2 _ (.pi' fun _ => ht.finite)).sdiff,
    (h Classical.ofNonempty).imp fun _ => And.left, fun h => h.2 rfl, wronskians_subset ht hx⟩, h⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample

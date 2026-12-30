import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas


noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

section
variable {A : Type} [Field A] {O : ValuationSubring A} {E : Type} [Field E] [Algebra A E]
  {M : Type} [Field M] [Algebra E M] (B : ValuationSubring M) {T : Type} [Field T]
  (r : B →+* T) (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (Gr : GoodRed A O E Fb) (hA : Gr.A = B.comap (algebraMap E M))

include hA in
theorem mem_layer_ring_iff_algebraMap_mem (a : E) : a ∈ Gr.A ↔ algebraMap E M a ∈ B := by
  rw [hA]; rfl

include hA in
theorem layer_valuation_lt_one_iff (x : E) :
    Gr.A.valuation x < 1 ↔ B.valuation (algebraMap E M x) < 1 := by
  rw [hA, valuation_comap_ringHom_lt_one_iff]

include hr hA in
theorem residue_hom_res_eq_algebraMap : ∃ ψ : Fb →+* T, ∀ (a : E) (h : a ∈ Gr.A),
    ψ (Gr.res ⟨a, h⟩) = r ⟨algebraMap E M a, (mem_layer_ring_iff_algebraMap_mem B Gr hA a).1 h⟩ := by
  let g : Gr.A →+* T := r.comp
    { toFun := fun a => ⟨algebraMap E M a, (mem_layer_ring_iff_algebraMap_mem B Gr hA a).1 a.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hk : RingHom.ker Gr.res ≤ RingHom.ker g := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have h1 := (layer_valuation_lt_one_iff B Gr hA (a : E)).1 ((Gr.res_eq_zero a).1 ha)
    exact (hr _).2 h1
  exact ⟨Gr.res.liftOfSurjective Gr.res_surj ⟨g, hk⟩,
    fun a h => RingHom.liftOfSurjective_comp_apply Gr.res Gr.res_surj ⟨g, hk⟩ ⟨a, h⟩⟩

include hA in
theorem redAt_iff_exists_pole_residue_not_mem (ψ : Fb →+* T) (hψ : ∀ (a : E) (h : a ∈ Gr.A),
      ψ (Gr.res ⟨a, h⟩) = r ⟨algebraMap E M a, (mem_layer_ring_iff_algebraMap_mem B Gr hA a).1 h⟩)
    (P : HPlace A E) (Wb : HPlace (IsLocalRing.ResidueField O) Fb) (W' : ValuationSubring T)
    (hW : Wb.1 = W'.comap ψ) :
    Gr.RedAt P Wb ↔ ∃ (e : E) (he : algebraMap E M e ∈ B),
      (∀ V' : HPlace A E, V' ≠ P → e ∈ V'.1) ∧ r ⟨_, he⟩ ∉ W' := by
  unfold GoodRed.RedAt
  constructor
  · rintro ⟨f, hf, hreg, hn⟩
    refine ⟨f, (mem_layer_ring_iff_algebraMap_mem B Gr hA f).1 hf, hreg, fun h => hn ?_⟩
    have hred : Gr.red f = Gr.res ⟨f, hf⟩ := by unfold GoodRed.red; exact dif_pos hf
    rw [hred, hW]
    show ψ _ ∈ W'
    rw [hψ]
    exact h
  · rintro ⟨e, he, hreg, hn⟩
    have hf := (mem_layer_ring_iff_algebraMap_mem B Gr hA e).2 he
    refine ⟨e, hf, hreg, fun h => hn ?_⟩
    have hred : Gr.red e = Gr.res ⟨e, hf⟩ := by unfold GoodRed.red; exact dif_pos hf
    rw [hred, hW] at h
    have h2 : ψ (Gr.res ⟨e, hf⟩) ∈ W' := h
    rwa [hψ] at h2

end

end G
end PadicSections

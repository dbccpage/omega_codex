import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem exists_basis_mem_of_span_inter {W : Submodule Ω C.F} [FiniteDimensional Ω W] {S : Set C.F}
    (hS : W = Submodule.span Ω ((W : Set C.F) ∩ S)) {n : ℕ} (hn : Module.finrank Ω W = n) :
    ∃ f : Module.Basis (Fin n) Ω W, ∀ i, (f i : C.F) ∈ S := by
  let s : Set W := {x | (x : C.F) ∈ S}
  have hmap : Submodule.map W.subtype (Submodule.span Ω s) =
      Submodule.span Ω ((W : Set C.F) ∩ S) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hyW, hyS⟩
      exact ⟨⟨y, hyW⟩, hyS, rfl⟩
  have hspan : Submodule.span Ω s = ⊤ := by
    apply eq_top_iff.2
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span Ω ((W : Set C.F) ∩ S) := hS ▸ hx
    rw [← hmap] at hx'
    obtain ⟨z, hz, hzx⟩ := hx'
    have : z = ⟨x, hx⟩ := Subtype.ext hzx
    rw [← this]
    exact hz
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent Ω s
  rw [hspan] at hbspan
  let bb : Module.Basis b Ω W := Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan])
  haveI : Finite b := Module.Finite.finite_basis bb
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by rw [← hn, Module.finrank_eq_card_basis bb]
  let eq : b ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨bb.reindex eq, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact hbs (eq.symm i).2

theorem det_mem_intermediateField_of_entries_mem (L : IntermediateField K Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) Ω)
    (h : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  rw [Matrix.det_apply]
  refine L.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

end Cv

end PadicSections.G.ThetaVarieties

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseConstantField_closed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  obtain ⟨_, hAC, _, _⟩ := hU
  have e : k ≃ₐ[K] (k0 K k Ω) :=
    AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)
  have : IsAlgClosed k := hAC.isAlgClosed
  refine ⟨IsAlgClosed.of_ringEquiv k _ e.toRingEquiv, ?_⟩
  have : Algebra.IsAlgebraic K k := hAC.isAlgebraic
  rw [← e.trdeg_eq, trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem exists_bf_degree_two (hS0a : S0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) : ∃ (N : ℕ) (ψ : Fin N → T.M → Ω), PadicSections.G.ZarhinThetaJacobians.IsBasePointFreeFamily k T 2 0 ψ := by
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := baseConstantField_closed hU
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  obtain ⟨C, hC⟩ := hT.o13
  have hfin := (hC (k0 K k Ω) 2 0 hL hFx0 le_rfl).1
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent (k0 K k Ω) (T.Sec (k0 K k Ω) 2 0)
  let f : b → Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) 2 0) :=
    fun x => ⟨x, Submodule.subset_span (hbS x.2)⟩
  have hli' : LinearIndependent (k0 K k Ω) f := by
    apply LinearIndependent.of_comp (Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) 2 0)).subtype
    exact hli
  have hbf : Finite b := hli'.finite
  obtain ⟨N, ⟨eqv⟩⟩ := Finite.exists_equiv_fin b
  refine ⟨N, fun j => (eqv.symm j : T.M → Ω), le_rfl, hFx0, fun j => hbS (eqv.symm j).2, fun X => ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨B', hB'f, hB's, hB'n⟩ := (hS0a p K k Ω hp hU h T hT (k0 K k Ω) hL).2.2.2 2 0 {X} le_rfl hFx0
  have hmem : T.ThetaTranslateProduct B' ∈ T.Sec (k0 K k Ω) 2 0 := by
    have := (hS0a p K k Ω hp hU h T hT (k0 K k Ω) hL).1 2 B' le_rfl hB'f
    rwa [hB's] at this
  have hsp : T.ThetaTranslateProduct B' ∈ Submodule.span (k0 K k Ω) b := by
    rw [hspan]; exact Submodule.subset_span hmem
  have hz : ∀ g ∈ Submodule.span (k0 K k Ω) b, g X = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      have := hall (eqv ⟨x, hx⟩)
      simpa using this
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  exact hB'n X (Finset.mem_singleton_self X) (hz _ hsp)

end PadicSections.G.Mv

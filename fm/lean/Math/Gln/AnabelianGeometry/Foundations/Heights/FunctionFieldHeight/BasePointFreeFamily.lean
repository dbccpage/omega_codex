import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem exists_basePointFree_family (hC0 : C0) (hS0a : S0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (n : ℕ) (A : T.M) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) :
    ∃ (N : ℕ) (ψ : Fin N → T.M → Ω), IsBasePointFreeFamily k T n A ψ := by
  set L := k0 K k Ω with hLdef
  have hCl : IsAlgClosedFiniteTrdeg L := (hC0 p K k Ω hp hU).1
  have hS := hS0a p K k Ω hp hU h T hT L hCl
  set S : Set (T.M → Ω) := {f | ∃ B : Fin n → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A ∧ f = T.ThetaTranslateProduct B}
    with hSdef
  have hSsub : S ⊆ T.Sec L n A := by
    rintro f ⟨B, hB, hsum, rfl⟩
    have := hS.1 n B hn hB
    rwa [hsum] at this
  obtain ⟨C, hC13⟩ := hT.o13
  have hfin := (hC13 L n A hCl hA hn).1
  set W := Submodule.span L (T.Sec L n A) with hW
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent L S
  have hbW : ∀ f ∈ b, f ∈ W := fun f hf => Submodule.subset_span (hSsub (hbS hf))
  let v : b → W := fun i => ⟨i.1, hbW i.1 i.2⟩
  have hv : LinearIndependent L v := by
    apply LinearIndependent.of_comp W.subtype
    exact hli
  have hbfin : Finite b := hv.finite_of_isNoetherian
  have : Fintype b := Fintype.ofFinite b
  let eq := Fintype.equivFin b
  refine ⟨Fintype.card b, fun j => (eq.symm j).1, hn, hA, ?_, ?_⟩
  · intro j
    exact hSsub (hbS (eq.symm j).2)
  · intro X
    by_contra hX
    push_neg at hX
    obtain ⟨B, hB, hsum, hne⟩ := hS.2.2.2 n A {X} hn hA
    have hmem : T.ThetaTranslateProduct B ∈ Submodule.span L b := by
      rw [hspan]; exact Submodule.subset_span ⟨B, hB, hsum, rfl⟩
    let ev : (T.M → Ω) →ₗ[L] Ω := LinearMap.proj X
    have hker : Submodule.span L b ≤ LinearMap.ker ev := by
      rw [Submodule.span_le]
      intro f hf
      have := hX (eq ⟨f, hf⟩)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have := hker hmem
    exact hne X (Finset.mem_singleton_self X) this

end PadicSections.G.ZarhinThetaJacobians

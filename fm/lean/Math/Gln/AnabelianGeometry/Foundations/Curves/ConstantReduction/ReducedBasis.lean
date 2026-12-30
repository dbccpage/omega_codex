import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.IntegralBasis

noncomputable section

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem exists_basis_linearIndependent_reduction {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    (hG : C.IsGaussReduction s u rd) {N : ℕ} (v : Fin N → C.F) (hv : ∀ i, v i ∈ C.F₀)
    (hvK : LinearIndependent K v) (hvΩ : LinearIndependent Ω v) (U : Submodule Ω C.F)
    (hU : U ≤ Submodule.span Ω (Set.range v)) :
    ∃ (n : ℕ) (b : Fin n → u), Submodule.span Ω (Set.range fun i => (b i : C.F)) = U ∧
      LinearIndependent Ω (fun i => (b i : C.F)) ∧ LinearIndependent Ω (fun i => rd (b i)) := by
  let Φ : (Fin N → Ω) →ₗ[Ω] C.F := Fintype.linearCombination Ω v
  have hΦ : ∀ c, Φ c = ∑ i, algebraMap Ω C.F (c i) * v i := by
    intro c
    simp only [Φ, Fintype.linearCombination_apply, Algebra.smul_def]
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot', ]
    intro c hc
    funext i
    exact (Fintype.linearIndependent_iff.1 hvΩ) c (by
      simpa [Φ, Fintype.linearCombination_apply] using hc) i
  obtain ⟨d, r, hsp, hli, hw, hlr⟩ := exists_integral_basis_linearIndependent_residue s _ (U.comap Φ) rfl
  have memb : ∀ i, Φ (r i) ∈ u := fun i => by
    rw [hΦ]; exact ((hG N v (r i) hv hvK).1).2 (hw i)
  have rdb : ∀ i, rd ⟨Φ (r i), memb i⟩ = Φ (fun j => ResidueExtendedByZero s (r i j)) := by
    intro i
    have hm : (∑ j, algebraMap Ω C.F (r i j) * v j) ∈ u := ((hG N v (r i) hv hvK).1).2 (hw i)
    have e := (hG N v (r i) hv hvK).2 hm (hw i)
    have e1 : (⟨Φ (r i), memb i⟩ : u) = ⟨_, hm⟩ := Subtype.ext (hΦ _)
    rw [e1, e, hΦ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residueExtendedByZero_of s (hw i j)]
  refine ⟨d, fun i => ⟨Φ (r i), memb i⟩, ?_, ?_, ?_⟩
  · have e : (Set.range fun i => ((⟨Φ (r i), memb i⟩ : u) : C.F)) = Φ '' Set.range r := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, hsp]
    apply Submodule.map_comap_eq_of_le
    rw [Fintype.range_linearCombination]
    exact hU
  · exact hli.map' Φ hker
  · have e : (fun i => rd ⟨Φ (r i), memb i⟩) = Φ ∘ (fun i j => ResidueExtendedByZero s (r i j)) := by
      funext i; exact rdb i
    rw [e]
    exact hlr.map' Φ hker

end Cv

end PadicSections.G.ThetaVarieties

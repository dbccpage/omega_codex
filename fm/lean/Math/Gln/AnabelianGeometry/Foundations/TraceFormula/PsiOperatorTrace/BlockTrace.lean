import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace PsiBlockTrace

open scoped BigOperators

theorem trblk_holds : PadicSections.G.StableImageTrace.TrBlk := by
  classical
  intro R _ A0 A _ _ _ _ _ _ d m F _ _ φ Φ hφF hΦ hF hφ
  let ψ : Fin d → Fin d → Module.End R F := fun k l => (φ k l).restrict (hφF k l)
  let g : Module.End R (Fin d → F) :=
    ∑ k, ∑ l, LinearMap.single R (fun _ : Fin d => F) k ∘ₗ ψ k l ∘ₗ LinearMap.proj l
  have hterm : ∀ k l, LinearMap.trace R (Fin d → F)
      (LinearMap.single R (fun _ : Fin d => F) k ∘ₗ ψ k l ∘ₗ LinearMap.proj l) =
      if l = k then LinearMap.trace R F (ψ k k) else 0 := by
    intro k l
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    split_ifs with h
    · subst h
      rw [LinearMap.proj_comp_single_same, LinearMap.comp_id]
    · rw [LinearMap.proj_comp_single_ne R (fun _ : Fin d => F) l k h, LinearMap.comp_zero,
        map_zero]
  have htr : LinearMap.trace R _ g = ∑ l, LinearMap.trace R F ((φ l l).restrict (hφ l)) := by
    simp only [g, map_sum, hterm, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rfl
  let e0 : (Fin d → F) →ₗ[R] A :=
    ∑ l, ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R) ∘ₗ F.subtype ∘ₗ
      LinearMap.proj l
  have he0 : ∀ f, e0 f = ∑ l, ((f l : F) : A0) • m l := by
    intro f
    simp [e0]
  have hinj : Function.Injective e0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rw [he0] at hf
    have h0 := Fintype.linearIndependent_iff.mp m.linearIndependent (fun l => ((f l : F) : A0)) hf
    funext l
    exact Subtype.ext (h0 l)
  have hrange : LinearMap.range e0 =
      ⨆ l, F.map ((LinearMap.toSpanSingleton A0 A (m l)).restrictScalars R) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      rw [he0]
      refine Submodule.sum_mem _ fun l _ => ?_
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_map_of_mem (f l).2)
    · refine iSup_le fun l => ?_
      rintro _ ⟨c, hc, rfl⟩
      refine ⟨Pi.single l ⟨c, hc⟩, ?_⟩
      rw [he0, Finset.sum_eq_single l]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro h
        exact absurd (Finset.mem_univ l) h
  let e := (LinearEquiv.ofInjective e0 hinj).trans (LinearEquiv.ofEq _ _ hrange)
  have hg : ∀ y k, ((g y k : F) : A0) = ∑ l, φ k l (y l) := by
    intro y k
    simp [g, ψ, Finset.sum_apply, Pi.single_apply]
  have hcomm : ∀ y, Φ.restrict hF (e y) = e (g y) := by
    intro y
    apply Subtype.ext
    change Φ (e0 y) = e0 (g y)
    rw [he0, he0, map_sum]
    simp only [hΦ, hg, Finset.sum_smul]
    exact Finset.sum_comm
  have hconj : e.conj g = Φ.restrict hF := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hcomm]
  rw [← hconj, LinearMap.trace_conj', htr]

end PsiBlockTrace
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerGeneration.FiniteStep

namespace PadicSections
namespace G
namespace FrattiniLayerLeAdjoinRoots

open B FrattiniLayerStability LayerLinearAction

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem sub_dir [Algebra.IsAlgebraic F E] {z : F}
    (hζ : IsPrimitiveRoot (algebraMap F (twT K F E l S) z) l) (hl : 0 < l) (hlF : (l : F) ≠ 0)
    (j : ℕ) : UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S ≤
      IntermediateField.adjoin F {y : twT K F E l S | y ^ l ∈ UltralimitFunctionField.FrattiniLayerField K F E l j S} := by
  classical
  intro x hx
  let Φ := FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j
  let O := Set.range fun σ : Φ => (σ : towerGaloisGroup₂ K F E l S) x
  let p : Submodule (UltralimitFunctionField.FrattiniLayerField K F E l j S) (twT K F E l S) := Submodule.span _ O
  have hpM : ∀ w ∈ p, w ∈ UltralimitFunctionField.FrattiniLayerField K F E l (j + 1) S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨σ, rfl⟩ := hw; exact galois_apply_mem_frattiniLayer _ x hx
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul m w _ hw => rw [Algebra.smul_def]; exact mul_mem (frattiniLayer_le_succ j m.2) hw
  have hst : ∀ σ : Φ, ∀ w ∈ p, lin j σ w ∈ p := by
    intro σ w hw
    have : lin j σ w ∈ p.map (lin j σ) := Submodule.mem_map_of_mem hw
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨σ * τ, by simp [lin_apply, AlgEquiv.mul_apply]⟩
  have hOf := orb_fin (l := l) (S := S) j x
  have : Finite O := hOf.to_subtype
  let φ : Φ → (O → O) := fun σ o => ⟨(σ : towerGaloisGroup₂ K F E l S) o, by
      obtain ⟨τ, hτ⟩ := o.2; exact ⟨σ * τ, by simp [← hτ, AlgEquiv.mul_apply]⟩⟩
  let sec : Set.range φ → Φ := fun h => h.2.choose
  let R1 := (Set.finite_range sec).toFinset
  have hR1 : ∀ σ : Φ, ∃ r ∈ R1, ∀ o ∈ O, (r : towerGaloisGroup₂ K F E l S) o = (σ : towerGaloisGroup₂ K F E l S) o := by
    intro σ
    refine ⟨sec ⟨φ σ, σ, rfl⟩, by simp [R1], fun o ho => ?_⟩
    have hs := (⟨φ σ, σ, rfl⟩ : Set.range φ).2.choose_spec
    have := congrFun hs ⟨o, ho⟩
    exact congrArg Subtype.val this
  refine LayerCommutingAction.fin_step hζ hl hlF j p hpM hst R1 ?_ x (Submodule.subset_span ⟨1, by simp⟩)
  intro σ
  obtain ⟨r, hr, h⟩ := hR1 σ
  exact ⟨r, hr, fun w hw => LinearMap.eqOn_span (f := lin j r) (g := lin j σ) (fun o ho => h o ho) hw⟩

end FrattiniLayerLeAdjoinRoots
end G
end PadicSections

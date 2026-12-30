import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def DifferentialZerosFinite : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k], IsFunField k F →
    ∀ ω : KaehlerDifferential k F, ω ≠ 0 →
      {V : HPlace k F | ∀ t : F, IsUnif V t →
        ∃ h : F, ω = h • dd (k := k) t ∧ V.1.valuation h < 1}.Finite

theorem formIn_of_mem_boundedPoleForms {k F : Type u} [Field k] [Field F] [Algebra k F] {E : HDiv k F}
    {ω : KaehlerDifferential k F} (hω : ω ∈ BoundedPoleForms k F E) : FormIn E ω := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t _; exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    intro V t ht
    obtain ⟨a, ha, hav⟩ := hx V t ht
    obtain ⟨b, hb, hbv⟩ := hy V t ht
    exact ⟨a + b, by rw [ha, hb, add_smul], (V.1.valuation.map_add a b).trans (max_le hav hbv)⟩
  | smul c x _ hx =>
    intro V t ht
    obtain ⟨a, ha, hav⟩ := hx V t ht
    refine ⟨algebraMap k F c * a, ?_, ?_⟩
    · rw [ha, ← smul_assoc, Algebra.smul_def]
    · have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      rw [map_mul]
      exact (mul_le_of_le_one_left' hc).trans hav

theorem TExBase_of (hZ : DifferentialZerosFinite.{u}) : DifferentialBasePointsFinite.{u} := by
  intro k F _ _ _ _ hF D hD
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  refine ((hZ k F hF ω hω0).union D.support.finite_toSet).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hDV : D V = 0
  · left
    intro t ht
    have h1 : ω ∈ BoundedPoleForms k F (D - Finsupp.single V 1) := by rw [hV]; exact hω
    obtain ⟨h, he, hv⟩ := formIn_of_mem_boundedPoleForms h1 V t ht
    refine ⟨h, he, ?_⟩
    have h2 : -((D - Finsupp.single V 1 : HDiv k F) V) = 1 := by simp [hDV]
    rw [h2, zpow_one] at hv
    exact hv.trans_lt ht.1
  · right
    exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hDV)

end O
end PadicSections

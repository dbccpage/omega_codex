import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelsAntitone
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.UniformizerNotPower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def PoleLowersLevelBoundedCharP : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p : ℕ), p.Prime → CharP k p →
    IsFunField k F →
    ∀ (C : Set (HPlace k F)) (S D : HDiv k F), (∀ V, S V = 0 ∨ S V = 1) →
    ∀ r ∈ regularOffSubalgebra S, ∃ m : ℕ, ∀ j : ℕ, ∀ f ∈ riemannRochAddLocalSubmodule k C (-(D + ((j + m : ℕ) : ℤ) • S)),
      r * f ∈ riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S))

theorem pole_lowers_level_bounded_charP : PoleLowersLevelBoundedCharP := by
  intro k F _ _ _ _ p hp hch hFF C S D hS r hr
  have hall := PadicSections.Y.placesDiscrete_holds₂ p k F hp hFF
  have hdisc := PadicSections.Z.valueZPowUniformizerImplication_holds.{0} p (PadicSections.Y.placesDiscrete_holds₂ p) k F hp hFF
  by_cases hr0 : r = 0
  · refine ⟨0, fun j f _ => ?_⟩
    rw [hr0, zero_mul]; exact Submodule.zero_mem _
  have hb : ∀ V : HPlace k F, ∃ mV : ℕ, ∀ t, IsUnif V t → V.1.valuation r ≤ V.1.valuation t ^ (-(mV : ℤ)) := by
    intro V
    obtain ⟨t0, ht0, -⟩ := hall V
    obtain ⟨n, hn⟩ := hdisc V t0 ht0 r hr0
    refine ⟨n.natAbs, fun t ht => ?_⟩
    have he : V.1.valuation t = V.1.valuation t0 := le_antisymm (ht0.2 t ht.1) (ht.2 t0 ht0.1)
    rw [he, hn]
    exact valuation_unif_zpow_le_of_le₃ ht0 (by omega)
  choose mV hmV using hb
  let m : ℕ := S.support.sup mV
  refine ⟨m, fun j => ?_⟩
  have key : ∀ (V : HPlace k F) (t g : F), IsUnif V t →
      V.1.valuation g ≤ V.1.valuation t ^ (-(-(D + ((j + m : ℕ) : ℤ) • S)) V) →
      V.1.valuation (r * g) ≤ V.1.valuation t ^ (-(-(D + (j : ℤ) • S)) V) := by
    intro V t g ht hg
    have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, Finsupp.coe_add, Pi.add_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hg ⊢
    rw [map_mul]
    rcases hS V with h | h
    · rw [h] at hg ⊢
      simp only [mul_zero, add_zero] at hg ⊢
      exact mul_le_of_le_one_left' ((V.1.valuation_le_one_iff r).2 (hr V h)) |>.trans hg
    · rw [h] at hg ⊢
      have hmem : V ∈ S.support := by rw [Finsupp.mem_support_iff, h]; norm_num
      have hle : mV V ≤ m := Finset.le_sup (f := mV) hmem
      have h1 : V.1.valuation r ≤ V.1.valuation t ^ (-(m : ℤ)) :=
        (hmV V t ht).trans (valuation_unif_zpow_le_of_le₃ ht (by omega))
      calc V.1.valuation r * V.1.valuation g
          ≤ V.1.valuation t ^ (-(m : ℤ)) * V.1.valuation t ^ (D V + ((j + m : ℕ) : ℤ) * 1) :=
            mul_le_mul' h1 hg
        _ = V.1.valuation t ^ (D V + (j : ℤ) * 1) := by
            rw [← zpow_add₀ h0]; congr 1; push_cast; ring
  let L : F →ₗ[k] F := LinearMap.mulLeft k r
  have hX : Submodule.span k {g | GrdInOff C (-(D + ((j + m : ℕ) : ℤ) • S)) g} ≤
      (Submodule.span k {g | GrdInOff C (-(D + (j : ℤ) • S)) g}).comap L := by
    refine Submodule.span_le.2 fun g hg => Submodule.subset_span ?_
    intro V t hV ht
    exact key V t g ht (hg V t hV ht)
  have hY : Submodule.span k {g | GrdInOn C (-(D + ((j + m : ℕ) : ℤ) • S)) g} ≤
      (Submodule.span k {g | GrdInOn C (-(D + (j : ℤ) • S)) g}).comap L := by
    refine Submodule.span_le.2 fun g hg => Submodule.subset_span ?_
    intro V t hV ht
    exact key V t g ht (hg V t hV ht)
  intro f hf
  have hle : riemannRochAddLocalSubmodule k C (-(D + ((j + m : ℕ) : ℤ) • S)) ≤
      (riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S))).comap L := by
    unfold riemannRochAddLocalSubmodule
    exact sup_le (hX.trans (Submodule.comap_mono le_sup_left)) (hY.trans (Submodule.comap_mono le_sup_right))
  exact hle hf

end G
end PadicSections

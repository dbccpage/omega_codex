import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionOfConstants

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem constantReductionRing_ne_top {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ]
    [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
    (hL : B.IsFunField k L) (hF : B.IsFunField κ F) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (h : IsConstantReduction (k := k) (L := L) w u rd rp) : w ≠ ⊤ := by
  intro hw
  obtain ⟨hu, -, hLr, -, -, hdiv, -⟩ := h
  have hall : ∀ a : κ, algebraMap κ F a ∈ u := by
    intro a
    have : a ∈ w := by rw [hw]; trivial
    rw [← hu] at this
    exact this
  obtain ⟨a, hta⟩ : ∃ a : κ, Transcendental k a := by
    by_contra hno
    push Not at hno
    have halg : Algebra.IsAlgebraic k κ := ⟨fun a => by simpa [Transcendental] using hno a⟩
    have h0 := trdeg_eq_zero_iff.2 halg
    rw [htr] at h0
    exact one_ne_zero h0
  have hunit : ∀ x : κ, x ≠ 0 → IsUnit (⟨_, hall x⟩ : u) := by
    intro x hx
    refine IsUnit.of_mul_eq_one ⟨_, hall x⁻¹⟩ (Subtype.ext ?_)
    show algebraMap κ F x * algebraMap κ F x⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have ha0 : a ≠ 0 := fun h0 => hta (h0 ▸ isAlgebraic_zero)
  have hrf : rd ⟨_, hall a⟩ ≠ 0 := ((hunit a ha0).map rd).ne_zero
  have h6 := hdiv ⟨_, hall a⟩ hrf
  have h0 : B.IsDivOf κ F (algebraMap κ F a) 0 := by
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]
    exact valuation_eq_one_of_mem_of_inv_mem₂₀ V.1 _ (by simpa using ha0) (V.2.1 a) (by rw [← map_inv₀]; exact V.2.1 _)
  have hz : dvF κ (algebraMap κ F a) = 0 := by
    rw [dvF, dif_pos ⟨0, h0⟩]
    exact PadicSections.G.DivisorAutomorphismAction.isDivOf_unique hF (Exists.choose_spec _) h0
  have h6' : dvF k (rd ⟨_, hall a⟩) = 0 := by
    rw [h6]
    show Finsupp.mapDomain rp (dvF κ (algebraMap κ F a)) = 0
    rw [hz, Finsupp.mapDomain_zero]
  obtain ⟨-, -, hdivL, hL0, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨D, hD⟩ := hdivL _ hrf
  have hc : B.IsDivOf k L (rd ⟨_, hall a⟩) (dvF k (rd ⟨_, hall a⟩)) := by
    rw [dvF, dif_pos ⟨D, hD⟩]
    exact Exists.choose_spec _
  rw [h6'] at hc
  have hmem : rd ⟨_, hall a⟩ ∈ B.LSp (0 : B.HDiv k L) := by
    refine Submodule.subset_span ?_
    intro V t ht
    rw [hc V t ht]
    simp
  have h1mem : (1 : L) ∈ B.LSp (0 : B.HDiv k L) := by
    refine Submodule.subset_span ?_
    intro V t _
    simp
  have hne1 : (⟨1, h1mem⟩ : B.LSp (0 : B.HDiv k L)) ≠ 0 := by
    intro h1
    have := congrArg Subtype.val h1
    exact one_ne_zero this
  obtain ⟨c, hcc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne1).1 hL0 ⟨_, hmem⟩
  have hrfc : rd ⟨_, hall a⟩ = algebraMap k L c := by
    have := congrArg Subtype.val hcc
    simp only [SetLike.val_smul] at this
    rw [← this, Algebra.algebraMap_eq_smul_one]
  have hac : a - algebraMap k κ c ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hta (h0 ▸ isAlgebraic_algebraMap c)
  obtain ⟨hcu, hrc⟩ := hLr (algebraMap k L c)
  have hsplit : (⟨_, hall (a - algebraMap k κ c)⟩ : u) = ⟨_, hall a⟩ - ⟨_, hcu⟩ := by
    apply Subtype.ext
    show algebraMap κ F (a - algebraMap k κ c) = algebraMap κ F a - algebraMap L F (algebraMap k L c)
    rw [map_sub, hcomp]
  have hz2 : rd ⟨_, hall (a - algebraMap k κ c)⟩ = 0 := by
    rw [hsplit, map_sub, hrc, hrfc, sub_self]
  exact ((hunit _ hac).map rd).ne_zero hz2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

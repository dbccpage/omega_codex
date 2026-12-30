import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PolarDivisorUniqueness

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def PDt {ι : Type} (a : ι → F) (D : HDiv k F) : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t →
    (∀ j, V.1.valuation (a j) ≤ V.1.valuation t ^ (-(D V))) ∧
      ∃ j, V.1.valuation (a j) = V.1.valuation t ^ (-(D V))

theorem uniq (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {ι : Type} {a : ι → F}
    {D₁ D₂ : HDiv k F} (h₁ : PDt a D₁) (h₂ : PDt a D₂) : D₁ = D₂ := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  obtain ⟨-, i, hi⟩ := h₁ V t ht
  obtain ⟨-, j, hj⟩ := h₂ V t ht
  have a1 := (h₂ V t ht).1 i
  have a2 := (h₁ V t ht).1 j
  rw [hi] at a1
  rw [hj] at a2
  have b1 := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 a1
  have b2 := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 a2
  omega

theorem mul {ι ι' : Type} {a : ι → F} {b : ι' → F} {D D₂ : HDiv k F} (h₁ : PDt a D)
    (h₂ : PDt b D₂) : PDt (fun x : ι × ι' => a x.1 * b x.2) (D + D₂) := by
  intro V t ht
  have h0 := Voc_unif_ne_zero V ht
  obtain ⟨ha, i, hi⟩ := h₁ V t ht
  obtain ⟨hb, j, hj⟩ := h₂ V t ht
  refine ⟨fun x => ?_, ⟨(i, j), ?_⟩⟩
  · rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
    exact mul_le_mul' (ha _) (hb _)
  · rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0, hi, hj]

theorem scale {ι : Type} {a : ι → F} {D Dc : HDiv k F} {c : F} (h : PDt a D)
    (hc : IsDivOf k F c Dc) : PDt (c • a) (D - Dc) := by
  intro V t ht
  have h0 := Voc_unif_ne_zero V ht
  obtain ⟨ha, i, hi⟩ := h V t ht
  have e : -((D - Dc) V) = Dc V + -(D V) := by simp [Finsupp.sub_apply]; ring
  refine ⟨fun j => ?_, ⟨i, ?_⟩⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, hc V t ht, e, zpow_add₀ h0]
    exact mul_le_mul' le_rfl (ha j)
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, hc V t ht, e, zpow_add₀ h0, hi]

theorem ge_div {ι : Type} {a : ι → F} {D Di : HDiv k F} (h : PDt a D) (i : ι)
    (hi : IsDivOf k F (a i) Di) (V : HPlace k F) (t : F) (ht : IsUnif V t) :
    -(D V) ≤ Di V := by
  have := (h V t ht).1 i
  rw [hi V t ht] at this
  exact (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht _ _).1 this

theorem deg_nonneg_of {E : HDiv k F} (h : ∀ V, 0 ≤ E V) : 0 ≤ E.deg := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _)

theorem eq_zero_of {E : HDiv k F} (hd1 : ∀ V : HPlace k F, V.deg = 1) (h : ∀ V, 0 ≤ E V)
    (h0 : E.deg = 0) : E = 0 := by
  ext V
  by_contra hV
  have hs : V ∈ E.support := Finsupp.mem_support_iff.2 hV
  unfold HDiv.deg Finsupp.sum at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun W _ => mul_nonneg (h W) (Nat.cast_nonneg (W.deg)))).1 h0 V hs
  rw [hd1 V] at this
  simp at this
  exact hV this

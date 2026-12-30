import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne

namespace PadicSections
namespace Z

open B

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem riemannRochSpan_eq_riemannRochSubspace (D : B.HDiv K F) : LSp D = PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D := by
  show Submodule.span K (↑(PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) : Set F) = PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D
  exact Submodule.span_eq _

theorem RTorsInjNS_A_mem (D : B.HDiv K F) (h : F) : h ∈ LSp D ↔ InL D h := by
  rw [riemannRochSpan_eq_riemannRochSubspace]; rfl

theorem RTorsInjNS_A_const (c : K) : InL (0 : B.HDiv K F) (algebraMap K F c) := by
  intro V t _
  simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem RTorsInjNS_A_genus_uniq {g g' : ℤ} (h : IsGenus K F g) (h' : IsGenus K F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

theorem RTorsInjNS_A_L0 (h1 : Module.finrank K (LSp (0 : B.HDiv K F)) = 1) (f : F)
    (hf : InL (0 : B.HDiv K F) f) : ∃ c : K, f = algebraMap K F c := by
  have h1m : (1 : F) ∈ LSp (0 : B.HDiv K F) := by
    rw [RTorsInjNS_A_mem]
    simpa using RTorsInjNS_A_const (K := K) (F := F) 1
  have hfm : f ∈ LSp (0 : B.HDiv K F) := (RTorsInjNS_A_mem _ _).2 hf
  have hne : (⟨1, h1m⟩ : LSp (0 : B.HDiv K F)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨f, hfm⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

end Z
end PadicSections

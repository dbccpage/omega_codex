import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_of_isUnif₉ {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem mem_riemannRochSpace_iff_inL₃ {D : HDiv k F} {f : F} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    unfold LSp at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro V t _; simp
    | add x y _ _ hx hy =>
      intro V t ht
      exact (V.1.valuation.map_add x y).trans (max_le (hx V t ht) (hy V t ht))
    | smul c x _ hx =>
      intro V t ht
      rw [Algebra.smul_def, map_mul]
      have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      exact (mul_le_of_le_one_left' hc).trans (hx V t ht)
  · intro hf; exact Submodule.subset_span hf

theorem dd_ne_of_isUnif [IsAlgClosed k] (hF : IsFunField k F) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) : dd (k := k) t ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V t ht
  have hΩ : Module.finrank F (KaehlerDifferential k F) = 1 := (CBaseT_base k F hF).2.2.2.2.2.2
  have hall : ∀ x : F, KaehlerDifferential.D k F x = 0 := by
    intro x
    obtain ⟨u, hu, -⟩ := laurentExpansion_auxiliary_holds k F hF V t φ hφ x
    have h1 : KaehlerDifferential.D k F x = u • dd (k := k) t := hu
    rw [h1, h0, smul_zero]
  have htop := KaehlerDifferential.span_range_derivation k F
  have hz : ∀ ω : KaehlerDifferential k F, ω = 0 := by
    intro ω
    have hm : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
      rw [htop]; trivial
    have hb : Submodule.span F (Set.range (KaehlerDifferential.D k F)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      exact hall x
    rw [hb] at hm
    exact (Submodule.mem_bot F).1 hm
  have : Subsingleton (KaehlerDifferential k F) := ⟨fun a b => by rw [hz a, hz b]⟩
  rw [Module.finrank_zero_of_subsingleton] at hΩ
  exact zero_ne_one hΩ

theorem valuation_sub_coeff_zero_lt_one {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V t φ) {y : F} (hy : V.1.valuation y ≤ 1) :
    V.1.valuation (y - algebraMap k F ((φ y).coeff 0)) < 1 := by
  have h0 := (valuation_le_zpow_iff_coeff_eq_zero hφ y 0).1 (by simpa using hy)
  have h1 : V.1.valuation (y - algebraMap k F ((φ y).coeff 0)) ≤ V.1.valuation t ^ (1 : ℤ) := by
    rw [valuation_le_zpow_iff_coeff_eq_zero hφ]
    intro n hn
    rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
    · rw [h0 n h]; simp [HahnSeries.algebraMap_apply', h.ne]
    · simp [HahnSeries.algebraMap_apply']
  rw [zpow_one] at h1
  exact lt_of_le_of_lt h1 hφ.1.1

end G
end PadicSections

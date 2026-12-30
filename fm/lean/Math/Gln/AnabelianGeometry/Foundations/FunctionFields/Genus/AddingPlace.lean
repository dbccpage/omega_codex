import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.FiniteZeros

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem finrank_add_place_le_add_deg (hP : PlacesDiscretePosDegree E FE) (D : HDiv E FE) (V : HPlace E FE)
    (hfin : FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D)) :
    FiniteDimensional E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single V 1)) ∧
    Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single V 1)) ≤
      Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D) + V.deg := by
  obtain ⟨⟨t, ht, -⟩, hdeg⟩ := hP V
  set W := PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (D + Finsupp.single V 1) with hW
  set m : ℤ := D V + 1 with hm
  have hv0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hfW : ∀ f : W, V.1.valuation f.1 ≤ V.1.valuation t ^ (-m) := by
    intro f
    have := f.2 V t ht
    simpa [m, Finsupp.add_apply] using this
  have hmem : ∀ f : W, t ^ m * f.1 ∈ V.ring := by
    intro f
    show t ^ m * f.1 ∈ V.1
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀]
    calc V.1.valuation t ^ m * V.1.valuation f.1
        ≤ V.1.valuation t ^ m * V.1.valuation t ^ (-m) := mul_le_mul' le_rfl (hfW f)
      _ = 1 := by rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
  let φ : W →ₗ[E] V.ring :=
    { toFun := fun f => ⟨t ^ m * f.1, hmem f⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (mul_smul_comm c (t ^ m) a.1) }
  let ψ := ((V.max).comap V.ring.subtype).mkQ ∘ₗ φ
  have hker : ∀ f : W, f ∈ LinearMap.ker ψ → PadicSections.B.InL D f.1 := by
    intro f hf
    have h1 : V.1.valuation (t ^ m * f.1) < 1 := by
      have := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hf)
      exact this
    have h2 : V.1.valuation (t ^ m * f.1) ≤ V.1.valuation t := ht.2 _ h1
    rw [map_mul, map_zpow₀] at h2
    have h3 : V.1.valuation f.1 ≤ V.1.valuation t ^ (-(D V)) := by
      have e : V.1.valuation f.1 =
          V.1.valuation t ^ (-m) * (V.1.valuation t ^ m * V.1.valuation f.1) := by
        rw [← mul_assoc, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero, one_mul]
      rw [e]
      calc V.1.valuation t ^ (-m) * (V.1.valuation t ^ m * V.1.valuation f.1)
          ≤ V.1.valuation t ^ (-m) * V.1.valuation t := mul_le_mul' le_rfl h2
        _ = V.1.valuation t ^ (-(D V)) := by
          rw [← zpow_add_one₀ hv0]; congr 1; omega
    intro V' t' ht'
    by_cases hVV : V' = V
    · subst hVV
      rw [← PadicSections.K.RiemannRochSubspace₂.unif_val_eq V' ht ht']
      exact h3
    · have := f.2 V' t' ht'
      simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hVV] using this
  let ι : LinearMap.ker ψ →ₗ[E] PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ D :=
    { toFun := fun f => ⟨f.1.1, hker f.1 f.2⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hι : Function.Injective ι := by
    intro a b h
    have h' : (ι a).1 = (ι b).1 := by rw [h]
    exact Subtype.ext (Subtype.ext h')
  have hκ : FiniteDimensional E (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    Module.finite_of_finrank_pos (by unfold HPlace.deg at hdeg; omega)
  have hK : FiniteDimensional E (LinearMap.ker ψ) := Module.Finite.of_injective ι hι
  have hfW : FiniteDimensional E W := by
    show Module.Finite E W
    rw [← Module.rank_lt_aleph0_iff, ← LinearMap.rank_range_add_rank_ker ψ]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0_iff.2 inferInstance)
      (Module.rank_lt_aleph0_iff.2 hK)
  refine ⟨hfW, ?_⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker ψ
  have e2 : Module.finrank E (LinearMap.range ψ) ≤ V.deg := Submodule.finrank_le _
  have e3 := LinearMap.finrank_le_finrank_of_injective hι
  omega

end H
end PadicSections

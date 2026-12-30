import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PowerIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Places

noncomputable section

open Classical

namespace PadicSections.G.PlaceComapUniformizer

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.UnderlyingPlaceValue PadicSections.G.ValuationComapComparison₂ PadicSections.G.TwistPowerIsomorphism

theorem lt_comap {F E : Type} [Field F] [Field E] (f : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (h : V = W.comap f) (x : F) :
    V.valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [lt_one_iff, lt_one_iff, h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem unif_iso {K K' F E : Type} [Field K] [Field K'] [Field F] [Field E] [Algebra K F]
    [Algebra K' E] (ψ : F ≃+* E) (V : HPlace K F) (W : HPlace K' E)
    (h : V.1 = W.1.comap ψ.toRingHom) {t : F} (ht : IsUnif V t) : IsUnif W (ψ t) := by
  have ht0 := unif_ne V ht
  refine ⟨(lt_comap ψ.toRingHom V.1 W.1 h t).1 ht.1, fun b hb => ?_⟩
  have hb' : V.1.valuation (ψ.symm b) < 1 := by
    rw [lt_comap ψ.toRingHom V.1 W.1 h]
    simpa using hb
  have := (val_le_comap ψ.toRingHom V.1 W.1 h _ _ ht0).1 (ht.2 _ hb')
  simpa using this

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p i : ℕ} {C C₁ : Cv k Ω}
  {J : C.F →ₐ[Ω] C₁.F} [Fact p.Prime] [CharP C₁.F p]

def frobeniusTwistPlaceBelow (hΩ : IsAlgClosed Ω) (hT : IsFrobeniusTwistMap k p i C C₁ J) (W : C₁.CurvePlace₂) : C.CurvePlace₂ :=
  ⟨W.1.comap (Φ hT).symm.toRingHom, fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a
      (pow_pos (Fact.out : p.Prime).pos i)
    rw [ValuationSubring.mem_comap, ← hb, ← Φ_alg hT b]
    simpa using W.2.1 b, fun htop => W.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : Φ hT y ∈ W.1.comap (Φ hT).symm.toRingHom := by
        rw [htop]; exact ValuationSubring.mem_top _
      simpa using h1)⟩

theorem plc_val_eq_comap (hΩ : IsAlgClosed Ω) (hT : IsFrobeniusTwistMap k p i C C₁ J) (W : C₁.CurvePlace₂) :
    (frobeniusTwistPlaceBelow hΩ hT W).1 = W.1.comap (Φ hT).symm.toRingHom := rfl

end PadicSections.G.PlaceComapUniformizer

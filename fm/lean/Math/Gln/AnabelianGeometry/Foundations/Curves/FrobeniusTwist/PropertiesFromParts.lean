import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.PropertyStatements
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldMaps.PointFieldComparison

noncomputable section

open Classical

namespace PadicSections.G.PowerInjectiveTwist

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.PropertyStatements PadicSections.G.UnderlyingPlaceValue

theorem ppow_inj {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (i : ℕ) {x y : F}
    (h : x ^ p ^ i = y ^ p ^ i) : x = y := by
  have : (x - y) ^ p ^ i = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 this)

theorem frobeniusTwistProperties_of_parts (hG : Gen) (hB : Bij) (hPu : PuT) (hX : CurveMapOnPlacesParts.Fix) : TwP := by
  intro p k Ω _ _ _ hp hUm C C₁ hC hC₁ i j hT
  refine ⟨hG p k Ω hp hUm C C₁ hC hC₁ i j hT, hB p k Ω hp hUm C C₁ hC hC₁ i j hT,
    hPu p k Ω hp hUm C C₁ hC hC₁ i j hT, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hUm.1
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  have hinj : Function.Injective j := (j : C.F →+* C₁.F).injective
  obtain ⟨hj, hr⟩ := hT
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, hf⟩ := (AlgHom.mem_range j).1 ((hr (y ^ p ^ i)).2 ⟨y, rfl⟩)
    refine ⟨f, hX p k k Ω hp hUm C hC f (fun σ hσ => hinj ?_), hf.symm⟩
    rw [hj σ hσ f, hf, map_pow, lift_fix hC₁ σ hσ y hy]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨y, hy⟩ := (hr (j f)).1 ((AlgHom.mem_range j).2 ⟨f, rfl⟩)
    refine ⟨y, hX p k k Ω hp hUm C₁ hC₁ y (fun σ hσ => ppow_inj p i ?_), hy⟩
    rw [← map_pow, ← hy, ← hj σ hσ f, lift_fix hC σ hσ f hf]

end PadicSections.G.PowerInjectiveTwist

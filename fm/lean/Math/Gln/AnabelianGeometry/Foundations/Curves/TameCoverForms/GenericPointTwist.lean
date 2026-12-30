import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part01
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem valuation_lt_one_iff_of_comap_eq₂ {F E : Type} [Field F] [Field E] (j : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (hWV : W.comap j = V) (x : F) :
    V.valuation x < 1 ↔ W.valuation (j x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  have h1 := ValuationComparison₂.le_iff j V W hWV 1 x hx
  simp only [map_one] at h1
  rw [← not_le, ← not_le, h1]

theorem genericPlaceOverFrobeniusTwist_of (hTwP : TwP) (hMp0 : FunctionFieldMapProperties) : GenericPlaceOverFrobeniusTwist := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ i j hTw P P₁ hP hP₁
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap Ω C₁.F).injective p
  haveI : Fact p.Prime := ⟨hp⟩
  have hcl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (c0_of p k k Ω hp hU).1
  haveI : IsAlgClosed (k0 k k Ω) := hcl.1
  obtain ⟨-, -, -, hFL⟩ := hTwP p k Ω hp hU C C₁ hC hC₁ i j hTw
  have hund := (hMp0 p k k Ω hp hU C C₁ hC hC₁ j hTw.1).2.1 P₁
  rw [hP₁] at hund
  intro f hf hfc ⟨hfP, a, ha, hlt⟩
  obtain ⟨g, hg, hgf⟩ := (hFL (f ^ p ^ i)).1 ⟨f, hf, rfl⟩
  apply hP g hg
  · rintro ⟨c, hc, rfl⟩
    apply hfc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : k0 k k Ω) (pow_pos hp.pos i)
    refine ⟨r, r.2, ?_⟩
    have e1 : (algebraMap Ω C₁.F (r : Ω)) ^ p ^ i = f ^ p ^ i := by
      rw [hgf, ← map_pow, ← Subalgebra.coe_pow, hr]
      exact (j.commutes c).symm
    have e2 : (algebraMap Ω C₁.F (r : Ω) - f) ^ p ^ i = 0 := by
      rw [sub_pow_char_pow, e1, sub_self]
    exact (sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.mp e2))
  · refine ⟨?_, a ^ p ^ i, pow_mem ha _, ?_⟩
    · have : j g ∈ P₁.1 := by rw [← hgf]; exact pow_mem hfP _
      rw [hund]; exact this
    · have hc := valuation_lt_one_iff_of_comap_eq₂ (j : C.F →+* C₁.F) P.1 P₁.1 hund.symm (g - algebraMap Ω C.F (a ^ p ^ i))
      rw [hc]
      have e3 : (j : C.F →+* C₁.F) (g - algebraMap Ω C.F (a ^ p ^ i)) = (f - algebraMap Ω C₁.F a) ^ p ^ i := by
        rw [sub_pow_char_pow, map_sub, ← map_pow, RingHom.coe_coe, ← hgf, AlgHom.commutes]
      rw [e3, map_pow]
      exact pow_lt_one₀ zero_le' hlt (pow_ne_zero _ hp.ne_zero)

end PadicSections.G.Mv

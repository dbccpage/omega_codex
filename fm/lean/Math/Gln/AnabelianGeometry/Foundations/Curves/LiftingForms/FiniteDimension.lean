import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingForms.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma valuation_zpow_sub_one_le_of_zpow_lt (W : HPlace k F) (t a : F) (ht : IsUnif W t) (m : ℤ)
    (h : W.1.valuation t ^ m < W.1.valuation a) : W.1.valuation t ^ (m - 1) ≤ W.1.valuation a := by
  have hu : W.1.valuation t ≠ 0 := Voc_unif_ne_zero W ht
  have ha : W.1.valuation a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have ha' : a ≠ 0 := by rintro rfl; exact ha (map_zero _)
  have hb : W.1.valuation a * W.1.valuation (a⁻¹ * t ^ m) = W.1.valuation t ^ m := by
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ ha', one_mul, map_zpow₀]
  have hb1 : W.1.valuation (a⁻¹ * t ^ m) < 1 := by
    by_contra h3
    push Not at h3
    have h4 : W.1.valuation a ≤ W.1.valuation a * W.1.valuation (a⁻¹ * t ^ m) :=
      le_mul_of_one_le_right' h3
    rw [hb] at h4
    exact absurd h (not_lt.mpr h4)
  have h5 := ht.2 _ hb1
  have h6 : W.1.valuation t ^ m ≤ W.1.valuation a * W.1.valuation t := by
    rw [← hb]; exact mul_le_mul_right h5 _
  calc W.1.valuation t ^ (m - 1) = W.1.valuation t ^ m * (W.1.valuation t)⁻¹ := zpow_sub_one₀ hu m
    _ ≤ W.1.valuation a * W.1.valuation t * (W.1.valuation t)⁻¹ := mul_le_mul_left h6 _
    _ = W.1.valuation a := by rw [mul_assoc, mul_inv_cancel₀ hu, mul_one]

private lemma valuation_eq_of_isUnif_of_isUnif₂ (W : HPlace k F) (t t' : F) (ht : IsUnif W t) (ht' : IsUnif W t') :
    W.1.valuation t = W.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

private lemma inL_canonical_add_of_formIn_smul (K : HDiv k F) (ω : KaehlerDifferential k F) (hω0 : ω ≠ 0)
    (hFI : ∀ E : HDiv k F, O.FormIn E ω ↔ -K ≤ E) (E : HDiv k F) (f : F)
    (hf0 : O.FormIn E (f • ω)) : InL (K + E) f := by
  have hK : O.FormIn (-K) ω := (hFI _).mpr le_rfl
  intro W t ht
  by_contra hlt
  push Not at hlt
  have hd := valuation_zpow_sub_one_le_of_zpow_lt W t f ht _ hlt
  have hE : O.FormIn (-K - Finsupp.single W 1) ω := by
    intro W' t' ht'
    obtain ⟨h', hω', hv'⟩ := hK W' t' ht'
    refine ⟨h', hω', ?_⟩
    have hdt : O.dd (k := k) t' ≠ 0 := by
      intro h0; apply hω0; rw [hω', h0, smul_zero]
    rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hv'
    by_cases hW : W' = W
    · subst hW
      obtain ⟨h'', hfω, hv''⟩ := hf0 W' t' ht'
      have heq : h'' = f * h' := by
        apply smul_left_injective F hdt
        simp only
        rw [← hfω, hω', smul_smul]
      rw [heq, map_mul] at hv''
      rw [valuation_eq_of_isUnif_of_isUnif₂ W' t t' ht ht', Finsupp.add_apply] at hd
      have hu : W'.1.valuation t' ≠ 0 := Voc_unif_ne_zero W' ht'
      have hexp : -((-K - Finsupp.single W' 1 : HDiv k F) W') = K W' + 1 := by
        rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
          Finsupp.single_eq_same]; ring
      rw [hexp]
      calc W'.1.valuation h'
          = (W'.1.valuation t' ^ (K W' + E W' + 1) *
              W'.1.valuation t' ^ (-(K W' + E W') - 1)) * W'.1.valuation h' := by
            rw [← zpow_add₀ hu, show K W' + E W' + 1 + (-(K W' + E W') - 1) = 0 by ring,
              zpow_zero, one_mul]
        _ ≤ (W'.1.valuation t' ^ (K W' + E W' + 1) * W'.1.valuation f) * W'.1.valuation h' :=
            mul_le_mul_left (mul_le_mul_right hd _) _
        _ = W'.1.valuation t' ^ (K W' + E W' + 1) * (W'.1.valuation f * W'.1.valuation h') :=
            mul_assoc _ _ _
        _ ≤ W'.1.valuation t' ^ (K W' + E W' + 1) * W'.1.valuation t' ^ (-(E W')) :=
            mul_le_mul_right hv'' _
        _ = W'.1.valuation t' ^ (K W' + 1) := by
            rw [← zpow_add₀ hu]; congr 1; ring
    · have hexp : -((-K - Finsupp.single W 1 : HDiv k F) W') = K W' := by
        rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
          Finsupp.single_eq_of_ne hW]; ring
      rw [hexp]; exact hv'
  have hle := (hFI _).mp hE
  have := hle W
  rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
    Finsupp.single_eq_same] at this
  omega

end

theorem formSpaceFiniteDimensional_of_riemannRoch (hR : RiemannRochCanonical₂.{0}) : FormSpaceFiniteDimensional := by
  intro k F _ _ _ _ hF D
  obtain ⟨⟨g, hg⟩, -, -, -, -, -, hΩ⟩ := CBaseT_base k F hF
  obtain ⟨K, ω, hω0, hFI, -, -⟩ := hR k F hF g hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  let L : F →ₗ[k] KaehlerDifferential k F :=
    (LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k
  have hL : ∀ f, L f = f • ω := fun f => rfl
  have hle : O.BoundedPoleForms k F D ≤ (LSp (K + D)).map L := by
    rw [O.BoundedPoleForms, Submodule.span_le]
    intro η hη
    obtain ⟨f, rfl⟩ := hspan η
    rw [← hL]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (inL_canonical_add_of_formIn_smul K ω hω0 hFI D f hη))
  have : FiniteDimensional k (LSp (K + D)) := (hg.1 _).1
  exact Submodule.finiteDimensional_of_le hle

theorem uniformizerDifferentialNeZero_of_riemannRoch (hR : RiemannRochCanonical₂.{0}) : UniformizerDifferentialNeZero := by
  intro k F _ _ _ _ hF W s hs h0
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base k F hF
  obtain ⟨K, ω, hω0, hFI, -, -⟩ := hR k F hF g hg
  obtain ⟨h, hω, -⟩ := ((hFI (-K)).mpr le_rfl) W s hs
  apply hω0
  rw [hω]
  change h • KaehlerDifferential.D k F s = 0
  rw [h0, smul_zero]

end Z
end G
end PadicSections

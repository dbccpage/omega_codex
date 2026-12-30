import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma isUnif_ne_zero₅ (V : HPlace k F) (t : F) (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  exact Voc_unif_ne_zero V ht (by rw [h0, map_zero])

private lemma isUnif_valuation_ne_zero (V : HPlace k F) (t : F) (ht : IsUnif V t) : V.1.valuation t ≠ 0 :=
  Voc_unif_ne_zero V ht

private lemma valuation_zpow_pred_le_of_zpow_lt (V : HPlace k F) (t a : F) (ht : IsUnif V t) (m : ℤ)
    (h : V.1.valuation t ^ m < V.1.valuation a) : V.1.valuation t ^ (m - 1) ≤ V.1.valuation a := by
  have hu : V.1.valuation t ≠ 0 := isUnif_valuation_ne_zero V t ht
  have ha : V.1.valuation a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have ha' : a ≠ 0 := by rintro rfl; exact ha (map_zero _)
  have hb : V.1.valuation a * V.1.valuation (a⁻¹ * t ^ m) = V.1.valuation t ^ m := by
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ ha', one_mul, map_zpow₀]
  have hb1 : V.1.valuation (a⁻¹ * t ^ m) < 1 := by
    by_contra h3
    push Not at h3
    have h4 : V.1.valuation a ≤ V.1.valuation a * V.1.valuation (a⁻¹ * t ^ m) :=
      le_mul_of_one_le_right' h3
    rw [hb] at h4
    exact absurd h (not_lt.mpr h4)
  have h5 := ht.2 _ hb1
  have h6 : V.1.valuation t ^ m ≤ V.1.valuation a * V.1.valuation t := by
    rw [← hb]; exact mul_le_mul_right h5 _
  calc V.1.valuation t ^ (m - 1) = V.1.valuation t ^ m * (V.1.valuation t)⁻¹ := zpow_sub_one₀ hu m
    _ ≤ V.1.valuation a * V.1.valuation t * (V.1.valuation t)⁻¹ := mul_le_mul_left h6 _
    _ = V.1.valuation a := by rw [mul_assoc, mul_inv_cancel₀ hu, mul_one]

private lemma isUnif_valuation_unique (V : HPlace k F) (t t' : F) (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem boundedPoleForms_eq_map_riemannRochSpace (K : HDiv k F) (ω : KaehlerDifferential k F) (hω0 : ω ≠ 0)
    (hFI : ∀ E : HDiv k F, FormIn E ω ↔ -K ≤ E)
    (hspan : ∀ η : KaehlerDifferential k F, ∃ f : F, f • ω = η) (E : HDiv k F) :
    BoundedPoleForms k F E = (LSp (K + E)).map
      ((LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k) := by
  have hK : FormIn (-K) ω := (hFI _).mpr le_rfl
  let L : F →ₗ[k] KaehlerDifferential k F :=
    (LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k
  have hL : ∀ f, L f = f • ω := fun f => rfl
  have hinj : Function.Injective L := by
    intro a b hab
    rw [hL, hL] at hab
    exact smul_left_injective F hω0 hab
  have hset : {η | FormIn E η} = L '' {f | InL (K + E) f} := by
    ext η
    constructor
    · intro hf0
      obtain ⟨f, rfl⟩ := hspan η
      refine ⟨f, ?_, rfl⟩
      intro V t ht
      by_contra hlt
      push Not at hlt
      have hd := valuation_zpow_pred_le_of_zpow_lt V t f ht _ hlt
      have hE : FormIn (-K - Finsupp.single V 1) ω := by
        intro V' t' ht'
        obtain ⟨h', hω', hv'⟩ := hK V' t' ht'
        refine ⟨h', hω', ?_⟩
        have hdt : dd (k := k) t' ≠ 0 := by
          intro h0; apply hω0; rw [hω', h0, smul_zero]
        rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hv'
        by_cases hV : V' = V
        · subst hV
          obtain ⟨h'', hfω, hv''⟩ := hf0 V' t' ht'
          have heq : h'' = f * h' := by
            apply smul_left_injective F hdt
            simp only
            rw [← hfω, hω', smul_smul]
          rw [heq, map_mul] at hv''
          rw [isUnif_valuation_unique V' t t' ht ht', Finsupp.add_apply] at hd
          have hu : V'.1.valuation t' ≠ 0 := isUnif_valuation_ne_zero V' t' ht'
          have hexp : -((-K - Finsupp.single V' 1 : HDiv k F) V') = K V' + 1 := by
            rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
              Finsupp.single_eq_same]; ring
          rw [hexp]
          calc V'.1.valuation h'
              = (V'.1.valuation t' ^ (K V' + E V' + 1) *
                  V'.1.valuation t' ^ (-(K V' + E V') - 1)) * V'.1.valuation h' := by
                rw [← zpow_add₀ hu, show K V' + E V' + 1 + (-(K V' + E V') - 1) = 0 by ring,
                  zpow_zero, one_mul]
            _ ≤ (V'.1.valuation t' ^ (K V' + E V' + 1) * V'.1.valuation f) * V'.1.valuation h' :=
                mul_le_mul_left (mul_le_mul_right hd _) _
            _ = V'.1.valuation t' ^ (K V' + E V' + 1) * (V'.1.valuation f * V'.1.valuation h') :=
                mul_assoc _ _ _
            _ ≤ V'.1.valuation t' ^ (K V' + E V' + 1) * V'.1.valuation t' ^ (-(E V')) :=
                mul_le_mul_right hv'' _
            _ = V'.1.valuation t' ^ (K V' + 1) := by
                rw [← zpow_add₀ hu]; congr 1; ring
        · have hexp : -((-K - Finsupp.single V 1 : HDiv k F) V') = K V' := by
            rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
              Finsupp.single_eq_of_ne hV]; ring
          rw [hexp]; exact hv'
      have hle := (hFI _).mp hE
      have := hle V
      rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
        Finsupp.single_eq_same] at this
      omega
    · rintro ⟨f, hf, rfl⟩
      intro V t ht
      obtain ⟨h', hω', hv'⟩ := hK V t ht
      refine ⟨f * h', by rw [hL, hω', smul_smul], ?_⟩
      rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hv'
      have hu : V.1.valuation t ≠ 0 := isUnif_valuation_ne_zero V t ht
      have hf' := hf V t ht
      rw [Finsupp.add_apply] at hf'
      rw [map_mul]
      calc V.1.valuation f * V.1.valuation h'
          ≤ V.1.valuation t ^ (-(K V + E V)) * V.1.valuation t ^ (K V) := mul_le_mul' hf' hv'
        _ = V.1.valuation t ^ (-(E V)) := by rw [← zpow_add₀ hu]; congr 1; ring
  rw [BoundedPoleForms, hset, Submodule.span_image]; rfl

end

theorem differentialRiemannRoch_of_canonicalDivisor (q : ℕ) (hB : V.CurveBasicProperties.{u}) (hRRK : V.RiemannRochCanonical₂.{u}) : RiemannRochForForms.{u} q := by
  intro k F _ _ _ _ _ _ _ hF g hg hg2 _ _ E
  obtain ⟨-, -, -, -, -, -, hΩ⟩ := hB k F hF
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ g by omega)
  obtain ⟨K, ω, hω0, hFI, hdK, hRR⟩ := hRRK k F hF n hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  have hmap := boundedPoleForms_eq_map_riemannRochSpace K ω hω0 hFI hspan E
  have hinj : Function.Injective
      ((LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k) :=
    fun a b hab => smul_left_injective F hω0 hab
  have := (hg.1 (K + E)).1
  let e := Submodule.equivMapOfInjective _ hinj (LSp (K + E))
  refine ⟨?_, ?_⟩
  · rw [hmap]; infer_instance
  · rw [hmap, ← e.finrank_eq]
    have r := hRR (K + E)
    rw [show K - (K + E) = -E by abel] at r
    have hd : HDiv.deg (K + E) = HDiv.deg K + HDiv.deg E := (degHom k F).map_add K E
    rw [hd, hdK] at r
    omega

end O
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.SerreDualityStatement

namespace PadicSections
namespace V

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma uniformizer_ne_zero₉ (V : HPlace k F) (t : F) (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  apply V.2.2
  refine top_unique (fun x _ => ?_)
  by_contra hx
  have h1 : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have hx0 : x ≠ 0 := by
    rintro rfl; simp at h1
  have h2 : V.1.valuation x⁻¹ < 1 := by
    by_contra h3
    push Not at h3
    have : V.1.valuation x⁻¹ * V.1.valuation x = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have h4 : V.1.valuation x ≤ V.1.valuation x⁻¹ * V.1.valuation x :=
      le_mul_of_one_le_left' h3
    rw [this] at h4
    exact absurd h1 (not_lt.mpr h4)
  have h5 := ht.2 _ h2
  rw [h0, map_zero] at h5
  have h6 : V.1.valuation x⁻¹ = 0 := le_antisymm h5 zero_le
  rw [map_eq_zero, inv_eq_zero] at h6
  exact hx0 h6

private lemma zpow_sub_one_le_valuation_of_zpow_lt (V : HPlace k F) (t a : F) (ht : IsUnif V t) (m : ℤ)
    (h : V.1.valuation t ^ m < V.1.valuation a) : V.1.valuation t ^ (m - 1) ≤ V.1.valuation a := by
  have hu : V.1.valuation t ≠ 0 := by
    rw [map_ne_zero]; exact uniformizer_ne_zero₉ V t ht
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

private lemma valuation_eq_of_uniformizers₃ (V : HPlace k F) (t t' : F) (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

private lemma formIn_smul_iff_mem_riemannRochSpace (Kd : HDiv k F) (ω : KaehlerDifferential k F) (hω0 : ω ≠ 0)
    (hFI : ∀ E : HDiv k F, O.FormIn E ω ↔ -Kd ≤ E) (E : HDiv k F) (f : F) :
    O.FormIn E (f • ω) ↔ InL (Kd + E) f := by
  have hK : O.FormIn (-Kd) ω := (hFI _).mpr le_rfl
  constructor
  · intro hf0 V t ht
    by_contra hlt
    push Not at hlt
    have hd := zpow_sub_one_le_valuation_of_zpow_lt V t f ht _ hlt
    have hE : O.FormIn (-Kd - Finsupp.single V 1) ω := by
      intro V' t' ht'
      obtain ⟨h', hω', hv'⟩ := hK V' t' ht'
      refine ⟨h', hω', ?_⟩
      have hdt : O.dd (k := k) t' ≠ 0 := by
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
        rw [valuation_eq_of_uniformizers₃ V' t t' ht ht'] at hd
        have hu : V'.1.valuation t' ≠ 0 := by
          rw [map_ne_zero]; exact uniformizer_ne_zero₉ V' t' ht'
        have hexp : -((-Kd - Finsupp.single V' 1 : HDiv k F) V') = Kd V' + 1 := by
          rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
            Finsupp.single_eq_same]; ring
        have hKE : -((Kd + E : HDiv k F) V') - 1 = -(Kd V') - E V' - 1 := by
          rw [Finsupp.coe_add, Pi.add_apply]; ring
        rw [hKE] at hd
        rw [hexp]
        calc V'.1.valuation h'
            = (V'.1.valuation t' ^ (Kd V' + 1 + E V') *
                V'.1.valuation t' ^ (-(Kd V') - E V' - 1)) * V'.1.valuation h' := by
              rw [← zpow_add₀ hu, show Kd V' + 1 + E V' + (-(Kd V') - E V' - 1) = 0 by ring,
                zpow_zero, one_mul]
          _ ≤ (V'.1.valuation t' ^ (Kd V' + 1 + E V') * V'.1.valuation f) * V'.1.valuation h' :=
              mul_le_mul_left (mul_le_mul_right hd _) _
          _ = V'.1.valuation t' ^ (Kd V' + 1 + E V') * (V'.1.valuation f * V'.1.valuation h') :=
              mul_assoc _ _ _
          _ ≤ V'.1.valuation t' ^ (Kd V' + 1 + E V') * V'.1.valuation t' ^ (-(E V')) :=
              mul_le_mul_right hv'' _
          _ = V'.1.valuation t' ^ (Kd V' + 1) := by
              rw [← zpow_add₀ hu]; congr 1; ring
      · have hexp : -((-Kd - Finsupp.single V 1 : HDiv k F) V') = Kd V' := by
          rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
            Finsupp.single_eq_of_ne hV]; ring
        rw [hexp]; exact hv'
    have hle := (hFI _).mp hE
    have := hle V
    rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
      Finsupp.single_eq_same] at this
    omega
  · intro hf V t ht
    obtain ⟨h', hω', hv'⟩ := hK V t ht
    refine ⟨f * h', by rw [hω', smul_smul], ?_⟩
    rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hv'
    have hu : V.1.valuation t ≠ 0 := by
      rw [map_ne_zero]; exact uniformizer_ne_zero₉ V t ht
    rw [map_mul]
    calc V.1.valuation f * V.1.valuation h'
        ≤ V.1.valuation t ^ (-((Kd + E : HDiv k F) V)) * V.1.valuation t ^ (Kd V) :=
          mul_le_mul' (hf V t ht) hv'
      _ = V.1.valuation t ^ (-(E V)) := by
          rw [← zpow_add₀ hu]; congr 1; rw [Finsupp.coe_add, Pi.add_apply]; ring

private lemma divisor_deg_add₁₇ (D E : HDiv k F) : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

end

theorem holomorphic_forms_of_riemannRoch : RiemannRochForFormsOfCanonical := by
  intro hBase hRRK k F _ _ _ g hk hF hg E
  have := hk
  obtain ⟨⟨g0, hg0⟩, -, -, -, -, -, hΩ⟩ := hBase k F hF
  have hgg : g = (g0 : ℤ) := by
    obtain ⟨D1, hD1⟩ := hg.2
    obtain ⟨D2, hD2⟩ := hg0.2
    have h1 := (hg0.1 D1).2
    have h2 := (hg.1 D2).2
    omega
  subst hgg
  obtain ⟨Kd, ω, hω0, hFI, hdeg, hRR⟩ := hRRK k F hF g0 hg0
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  let L : F →ₗ[k] KaehlerDifferential k F :=
    (LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k
  have hL : ∀ f, L f = f • ω := fun f => rfl
  have hinj : Function.Injective L := by
    intro a b hab
    rw [hL, hL] at hab
    exact smul_left_injective F hω0 hab
  have hset : {η | O.FormIn E η} = L '' {f | InL (Kd + E) f} := by
    ext η
    constructor
    · intro hη
      obtain ⟨f, rfl⟩ := hspan η
      exact ⟨f, (formIn_smul_iff_mem_riemannRochSpace Kd ω hω0 hFI E f).mp hη, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact (formIn_smul_iff_mem_riemannRochSpace Kd ω hω0 hFI E f).mpr hf
  have hmap : O.BoundedPoleForms k F E = (LSp (Kd + E)).map L := by
    rw [O.BoundedPoleForms, hset, Submodule.span_image]; rfl
  have : FiniteDimensional k (LSp (Kd + E)) := (hg0.1 _).1
  let e := Submodule.equivMapOfInjective L hinj (LSp (Kd + E))
  have hdim : (Module.finrank k (LSp (Kd + E)) : ℤ) =
      E.deg + (g0 : ℤ) - 1 + (Module.finrank k (LSp (-E)) : ℤ) := by
    have h1 := hRR (Kd + E)
    rw [show Kd - (Kd + E) = -E by abel, divisor_deg_add₁₇, hdeg] at h1
    omega
  rw [hmap]
  refine ⟨LinearEquiv.finiteDimensional e, ?_⟩
  rw [← e.finrank_eq]
  exact hdim

end V
end PadicSections

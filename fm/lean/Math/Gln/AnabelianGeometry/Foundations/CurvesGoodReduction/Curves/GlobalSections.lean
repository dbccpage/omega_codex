import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma uniformizer_ne_zero₁₁ (V : HPlace k F) (t : F) (ht : IsUnif V t) : t ≠ 0 := by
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

private lemma uniformizer_zpow_pred_le_of_zpow_lt (V : HPlace k F) (t a : F) (ht : IsUnif V t) (m : ℤ)
    (h : V.1.valuation t ^ m < V.1.valuation a) : V.1.valuation t ^ (m - 1) ≤ V.1.valuation a := by
  have hu : V.1.valuation t ≠ 0 := by
    rw [map_ne_zero]; exact uniformizer_ne_zero₁₁ V t ht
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

private lemma valuation_uniformizers_eq₂ (V : HPlace k F) (t t' : F) (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end

theorem holomorphic_forms_dim_of_base_facts : HolomorphicFormsDimOfBasic.{0} := by
  intro hBase hRRK k F _ _ _ _ hF g hg
  obtain ⟨-, -, -, hL0, -, -, hΩ⟩ := hBase k F hF
  obtain ⟨Kd, ω, hω0, hFI, hdeg, hRR⟩ := hRRK k F hF g hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  have hK : O.FormIn (-Kd) ω := (hFI _).mpr le_rfl
  let L : F →ₗ[k] KaehlerDifferential k F :=
    (LinearMap.toSpanSingleton F (KaehlerDifferential k F) ω).restrictScalars k
  have hL : ∀ f, L f = f • ω := fun f => rfl
  have hinj : Function.Injective L := by
    intro a b hab
    rw [hL, hL] at hab
    exact smul_left_injective F hω0 hab
  have hset : {η | O.FormIn (0 : HDiv k F) η} = L '' {f | InL Kd f} := by
    ext η
    constructor
    · intro hf0
      obtain ⟨f, rfl⟩ := hspan η
      refine ⟨f, ?_, rfl⟩
      intro V t ht
      by_contra hlt
      push Not at hlt
      have hd := uniformizer_zpow_pred_le_of_zpow_lt V t f ht _ hlt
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
          rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv''
          rw [valuation_uniformizers_eq₂ V' t t' ht ht'] at hd
          have hu : V'.1.valuation t' ≠ 0 := by
            rw [map_ne_zero]; exact uniformizer_ne_zero₁₁ V' t' ht'
          have hexp : -((-Kd - Finsupp.single V' 1 : HDiv k F) V') = Kd V' + 1 := by
            rw [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
              Finsupp.single_eq_same]; ring
          rw [hexp]
          calc V'.1.valuation h'
              = (V'.1.valuation t' ^ (Kd V' + 1) * V'.1.valuation t' ^ (-(Kd V') - 1)) *
                  V'.1.valuation h' := by
                rw [← zpow_add₀ hu, show Kd V' + 1 + (-(Kd V') - 1) = 0 by ring, zpow_zero,
                  one_mul]
            _ ≤ (V'.1.valuation t' ^ (Kd V' + 1) * V'.1.valuation f) * V'.1.valuation h' :=
                mul_le_mul_left (mul_le_mul_right hd _) _
            _ = V'.1.valuation t' ^ (Kd V' + 1) * (V'.1.valuation f * V'.1.valuation h') :=
                mul_assoc _ _ _
            _ ≤ V'.1.valuation t' ^ (Kd V' + 1) * 1 := mul_le_mul_right hv'' _
            _ = V'.1.valuation t' ^ (Kd V' + 1) := mul_one _
        · have hexp : -((-Kd - Finsupp.single V 1 : HDiv k F) V') = Kd V' := by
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
      have hu : V.1.valuation t ≠ 0 := by
        rw [map_ne_zero]; exact uniformizer_ne_zero₁₁ V t ht
      rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero, map_mul]
      calc V.1.valuation f * V.1.valuation h'
          ≤ V.1.valuation t ^ (-(Kd V)) * V.1.valuation t ^ (Kd V) := mul_le_mul' (hf V t ht) hv'
        _ = 1 := by rw [← zpow_add₀ hu, neg_add_cancel, zpow_zero]
  have hmap : O.BoundedPoleForms k F 0 = (LSp Kd).map L := by
    rw [O.BoundedPoleForms, hset, Submodule.span_image]; rfl
  have : FiniteDimensional k (LSp Kd) := (hg.1 Kd).1
  let e := Submodule.equivMapOfInjective L hinj (LSp Kd)
  have hdimK : (Module.finrank k (LSp Kd) : ℤ) = g := by
    have := hRR Kd
    rw [sub_self, hL0, hdeg] at this
    push_cast at this
    omega
  rw [hmap]
  refine ⟨LinearEquiv.finiteDimensional e, ?_⟩
  rw [← e.finrank_eq]
  exact_mod_cast hdimK

theorem no_regular_vector_field_of_base_facts : NoVectorFieldOfBaseFacts.{0} := by
  intro hBase hRRK k F _ _ _ _ hF g hg hg2 δ hδ
  obtain ⟨-, -, -, hL0, -, -, hΩ⟩ := hBase k F hF
  obtain ⟨hfd, hdim⟩ := holomorphic_forms_dim_of_base_facts hBase hRRK k F hF g hg
  let φ : KaehlerDifferential k F →ₗ[F] F := δ.liftKaehlerDifferential
  have hφ : ∀ f : F, φ (KaehlerDifferential.D k F f) = δ f := fun f =>
    Derivation.liftKaehlerDifferential_comp_D δ f
  let ψ : O.BoundedPoleForms k F 0 →ₗ[k] F := (φ.restrictScalars k).comp (O.BoundedPoleForms k F 0).subtype
  have hreg : (O.BoundedPoleForms k F 0).map (φ.restrictScalars k) ≤ LSp (0 : HDiv k F) := by
    rw [O.BoundedPoleForms, Submodule.map_span_le]
    intro η hη
    apply Submodule.subset_span
    intro V t ht
    obtain ⟨h, hη', hv⟩ := hη V t ht
    rw [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at hv ⊢
    have ht1 : t ∈ V.1 := (V.1.valuation_le_one_iff t).mp ht.1.le
    have hδt : V.1.valuation (δ t) ≤ 1 := (V.1.valuation_le_one_iff _).mpr (hδ V t ht1)
    rw [hη', LinearMap.restrictScalars_apply, map_smul, smul_eq_mul, hφ, map_mul]
    exact mul_le_one' hv hδt
  have hrange : LinearMap.range ψ ≤ LSp (0 : HDiv k F) := by
    rintro _ ⟨η, rfl⟩
    exact hreg ⟨η.1, η.2, rfl⟩
  have : FiniteDimensional k (LSp (0 : HDiv k F)) := (hg.1 0).1
  have hr1 : Module.finrank k (LinearMap.range ψ) ≤ 1 := by
    rw [← hL0]; exact Submodule.finrank_mono hrange
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hk : LinearMap.ker ψ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hrn
    omega
  obtain ⟨η, hηk, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hη0' : (η : KaehlerDifferential k F) ≠ 0 := fun h => hη0 (Subtype.ext h)
  have hφη : φ η = 0 := hηk
  have hsp := (finrank_eq_one_iff_of_nonzero' (η : KaehlerDifferential k F) hη0').mp hΩ
  ext f
  obtain ⟨c, hc⟩ := hsp (KaehlerDifferential.D k F f)
  rw [← hφ, ← hc, map_smul, hφη, smul_zero, Derivation.zero_apply]

end V
end PadicSections

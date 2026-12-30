import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma uniformizer_ne_zero₁₀ (V : HPlace k F) (t : F) (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  exact Voc_unif_ne_zero V ht (by rw [h0, map_zero])

private lemma valuation_uniformizer_ne_zero₂ (V : HPlace k F) (t : F) (ht : IsUnif V t) : V.1.valuation t ≠ 0 :=
  Voc_unif_ne_zero V ht

private lemma zpow_sub_one_le_valuation_of_zpow_lt₂ (V : HPlace k F) (t a : F) (ht : IsUnif V t) (m : ℤ)
    (h : V.1.valuation t ^ m < V.1.valuation a) : V.1.valuation t ^ (m - 1) ≤ V.1.valuation a := by
  have hu : V.1.valuation t ≠ 0 := valuation_uniformizer_ne_zero₂ V t ht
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

private lemma valuation_eq_of_isUnif₂₂ (V : HPlace k F) (t t' : F) (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem finrank_boundedPoleForms_eq_finrank_riemannRochSpace (K : HDiv k F) (ω : KaehlerDifferential k F) (hω0 : ω ≠ 0)
    (hFI : ∀ E : HDiv k F, FormIn E ω ↔ -K ≤ E)
    (hspan : ∀ η : KaehlerDifferential k F, ∃ f : F, f • ω = η) (E : HDiv k F) :
    Module.finrank k (BoundedPoleForms k F E) = Module.finrank k (LSp (K + E)) := by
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
      have hd := zpow_sub_one_le_valuation_of_zpow_lt₂ V t f ht _ hlt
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
          rw [valuation_eq_of_isUnif₂₂ V' t t' ht ht', Finsupp.add_apply] at hd
          have hu : V'.1.valuation t' ≠ 0 := valuation_uniformizer_ne_zero₂ V' t' ht'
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
      have hu : V.1.valuation t ≠ 0 := valuation_uniformizer_ne_zero₂ V t ht
      have hf' := hf V t ht
      rw [Finsupp.add_apply] at hf'
      rw [map_mul]
      calc V.1.valuation f * V.1.valuation h'
          ≤ V.1.valuation t ^ (-(K V + E V)) * V.1.valuation t ^ (K V) := mul_le_mul' hf' hv'
        _ = V.1.valuation t ^ (-(E V)) := by rw [← zpow_add₀ hu]; congr 1; ring
  have hmap : BoundedPoleForms k F E = (LSp (K + E)).map L := by
    rw [BoundedPoleForms, hset, Submodule.span_image]; rfl
  let e := Submodule.equivMapOfInjective L hinj (LSp (K + E))
  rw [hmap, ← e.finrank_eq]

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma divisor_deg_zero₅ : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]

private lemma deg_single_one_eq_one (V : HPlace k F) (h1 : V.deg = 1) :
    HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1]; simp

theorem exists_canonical_riemannRoch_finrank_forms (hB : V.CurveBasicProperties.{u}) (hRRK : V.RiemannRochCanonical₂.{u})
    (k F : Type u) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (hF : IsFunField k F)
    (g : ℤ) (hg : IsGenus k F g) :
    ∃ K : HDiv k F, (∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g) ∧
      (∀ E : HDiv k F, Module.finrank k (BoundedPoleForms k F E) = Module.finrank k (LSp (K + E))) := by
  obtain ⟨-, -, -, hL0, -, -, hΩ⟩ := hB k F hF
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [divisor_deg_zero₅, hL0] at this
    push_cast at this
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hg0
  obtain ⟨K, ω, hω0, hFI, -, hRR⟩ := hRRK k F hF n hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  exact ⟨K, hRR, finrank_boundedPoleForms_eq_finrank_riemannRochSpace K ω hω0 hFI hspan⟩

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma finrank_riemannRochSpace_le_add_of_inL (E Y : HDiv k F) (f : F) (hf0 : f ≠ 0) (hf : InL E f)
    (hfd : FiniteDimensional k (LSp (Y + E))) :
    Module.finrank k (LSp Y) ≤ Module.finrank k (LSp (Y + E)) := by
  let μ : F →ₗ[k] F := LinearMap.mulRight k f
  have hinj : Function.Injective μ := fun a b hab => mul_right_cancel₀ hf0 hab
  have hle : (LSp Y).map μ ≤ LSp (Y + E) := by
    rw [LSp, Submodule.map_span_le]
    intro x hx
    apply Submodule.subset_span
    intro V t ht
    have hu : V.1.valuation t ≠ 0 := valuation_uniformizer_ne_zero₂ V t ht
    change V.1.valuation (x * f) ≤ _
    rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ hu]
    exact mul_le_mul' (hx V t ht) (hf V t ht)
  let e := Submodule.equivMapOfInjective μ hinj (LSp Y)
  rw [e.finrank_eq]
  exact Submodule.finrank_mono hle

private lemma eq_zero_of_inL_of_deg_neg (g : ℤ) (K : HDiv k F)
    (hRR : ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g)
    (hfd : ∀ D : HDiv k F, FiniteDimensional k (LSp D))
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (E : HDiv k F) (hE : HDiv.deg E < 0) (f : F) (hf : InL E f) : f = 0 := by
  by_contra hf0
  have h1 := finrank_riemannRochSpace_le_add_of_inL E (K - E - E) f hf0 hf (hfd _)
  have h2 := finrank_riemannRochSpace_le_add_of_inL E (K - E) f hf0 hf (hfd _)
  rw [sub_add_cancel] at h1 h2
  have r0 := hRR 0
  have r2 := hRR (E + E)
  rw [sub_zero, divisor_deg_zero₅, hL0] at r0
  rw [show K - (E + E) = K - E - E by abel] at r2
  have hd : HDiv.deg (E + E) = HDiv.deg E + HDiv.deg E := (degHom k F).map_add E E
  rw [hd] at r2
  have h1' : (Module.finrank k (LSp (K - E - E)) : ℤ) ≤ Module.finrank k (LSp (K - E)) := by
    exact_mod_cast h1
  have h2' : (Module.finrank k (LSp (K - E)) : ℤ) ≤ Module.finrank k (LSp K) := by
    exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ Module.finrank k (LSp (E + E)) := by positivity
  push_cast at r0
  omega

end

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private lemma eq_zero_of_inL_of_deg_zero_of_not_prin (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    (hneg : ∀ E : HDiv k F, HDiv.deg E < 0 → ∀ f : F, InL E f → f = 0)
    (D : HDiv k F) (hD0 : HDiv.deg D = 0) (hDp : D ∉ Prin k F) (f : F) (hf : InL D f) :
    f = 0 := by
  by_contra hf0
  have hff : ∀ V : HPlace k F, V.1.valuation f * V.1.valuation f⁻¹ = 1 := fun V => by
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  by_cases hinv : InL (-D) f⁻¹
  · apply hDp
    refine ⟨f⁻¹, inv_ne_zero hf0, fun V t ht => ?_⟩
    have hu : V.1.valuation t ≠ 0 := valuation_uniformizer_ne_zero₂ V t ht
    have h1 := hinv V t ht
    rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h1
    refine le_antisymm h1 ?_
    calc V.1.valuation t ^ D V = V.1.valuation t ^ D V * (V.1.valuation f * V.1.valuation f⁻¹) := by
          rw [hff, mul_one]
      _ ≤ V.1.valuation t ^ D V * (V.1.valuation t ^ (-(D V)) * V.1.valuation f⁻¹) :=
          mul_le_mul_right (mul_le_mul_left (hf V t ht) _) _
      _ = V.1.valuation f⁻¹ := by
          rw [← mul_assoc, ← zpow_add₀ hu, add_neg_cancel, zpow_zero, one_mul]
  · simp only [InL, not_forall, not_le] at hinv
    obtain ⟨V, t, ht, hlt⟩ := hinv
    rw [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hlt
    have hd := zpow_sub_one_le_valuation_of_zpow_lt₂ V t f⁻¹ ht _ hlt
    have hin : InL (D - Finsupp.single V 1) f := by
      intro V' t' ht'
      by_cases hV : V' = V
      · subst hV
        rw [valuation_eq_of_isUnif₂₂ V' t t' ht ht'] at hd
        have hu : V'.1.valuation t' ≠ 0 := valuation_uniformizer_ne_zero₂ V' t' ht'
        have hexp : -((D - Finsupp.single V' 1 : HDiv k F) V') = 1 - D V' := by
          rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]; ring
        rw [hexp]
        calc V'.1.valuation f
            = V'.1.valuation f * (V'.1.valuation t' ^ (D V' - 1) *
                V'.1.valuation t' ^ (1 - D V')) := by
              rw [← zpow_add₀ hu, show D V' - 1 + (1 - D V') = 0 by ring, zpow_zero, mul_one]
          _ ≤ V'.1.valuation f * (V'.1.valuation f⁻¹ * V'.1.valuation t' ^ (1 - D V')) :=
              mul_le_mul_right (mul_le_mul_left hd _) _
          _ = V'.1.valuation t' ^ (1 - D V') := by rw [← mul_assoc, hff, one_mul]
      · have hexp : -((D - Finsupp.single V 1 : HDiv k F) V') = -(D V') := by
          rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne hV, sub_zero]
        rw [hexp]; exact hf V' t' ht'
    have hdeg : HDiv.deg (D - Finsupp.single V 1) < 0 := by
      have : HDiv.deg (D - Finsupp.single V 1) = HDiv.deg D - HDiv.deg (Finsupp.single V (1 : ℤ)) :=
        (degHom k F).map_sub D _
      rw [this, hD0, deg_single_one_eq_one V (hdeg1 V)]; norm_num
    exact hf0 (hneg _ hdeg f hin)

end

theorem nonprincipalSpecialityIndex_of_riemannRoch (hB : V.CurveBasicProperties.{u}) (hRRK : V.RiemannRochCanonical₂.{u}) : NonprincipalSpecialityIndex.{u} := by
  intro k F _ _ _ _ hF g hg D hD0 hDp
  obtain ⟨K, hRR, hiso⟩ := exists_canonical_riemannRoch_finrank_forms hB hRRK k F hF g hg
  obtain ⟨-, -, -, hL0, -, hdeg1, -⟩ := hB k F hF
  have hneg : ∀ E : HDiv k F, HDiv.deg E < 0 → ∀ f : F, InL E f → f = 0 :=
    fun E hE f hf => eq_zero_of_inL_of_deg_neg g K hRR (fun D => (hg.1 D).1) hL0 E hE f hf
  have hLD : LSp D = ⊥ :=
    Submodule.span_eq_bot.mpr (fun f hf => eq_zero_of_inL_of_deg_zero_of_not_prin hdeg1 hneg D hD0 hDp f hf)
  have r := hRR D
  rw [hLD, finrank_bot, hD0] at r
  rw [hiso, ← sub_eq_add_neg]
  push_cast at r
  omega

theorem riemannRochGenusSubOne_of_riemannRoch (hB : V.CurveBasicProperties.{u}) (hRRK : V.RiemannRochCanonical₂.{u}) : RiemannRochGenusSubOne.{u} := by
  intro k F _ _ _ _ hF g hg A hA
  obtain ⟨K, hRR, hiso⟩ := exists_canonical_riemannRoch_finrank_forms hB hRRK k F hF g hg
  have r := hRR A
  rw [hA] at r
  rw [hiso, ← sub_eq_add_neg]
  omega

end O
end PadicSections

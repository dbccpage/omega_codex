import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.StatementsFiniteField
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.DegreeGenusMinusOne
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma ne_zero_of_isUnif₁₅ (V : HPlace k F) (t : F) (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  exact Voc_unif_ne_zero V ht (by rw [h0, map_zero])

private lemma valuation_ne_zero_of_isUnif (V : HPlace k F) (t : F) (ht : IsUnif V t) : V.1.valuation t ≠ 0 :=
  Voc_unif_ne_zero V ht

private lemma uniformizer_zpow_sub_one_le_of_lt (V : HPlace k F) (t a : F) (ht : IsUnif V t) (m : ℤ)
    (h : V.1.valuation t ^ m < V.1.valuation a) : V.1.valuation t ^ (m - 1) ≤ V.1.valuation a := by
  have hu : V.1.valuation t ≠ 0 := valuation_ne_zero_of_isUnif V t ht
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

private lemma valuation_uniformizer_eq₄ (V : HPlace k F) (t t' : F) (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]


end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma deg_zero_divisor : HDiv.deg (0 : HDiv k F) = 0 := by simp [HDiv.deg]

private lemma deg_single_eq_one_of_deg_eq_one (V : HPlace k F) (h1 : V.deg = 1) :
    HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1]; simp

theorem exists_canonical_riemannRoch_finrank_forms_fbar (hB : V.CurveBasicProperties.{0}) (hRRK : V.RiemannRochCanonicalFiniteClosure)
    (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (hk : V.IsAlgebraicOverFiniteField k)
    (hF : IsFunField k F)
    (g : ℤ) (hg : IsGenus k F g) :
    ∃ K : HDiv k F, (∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g) ∧
      (∀ E : HDiv k F, Module.finrank k (BoundedPoleForms k F E) = Module.finrank k (LSp (K + E))) := by
  obtain ⟨-, -, -, hL0, -, -, hΩ⟩ := hB k F hF
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [deg_zero_divisor, hL0] at this
    push_cast at this
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hg0
  obtain ⟨K, ω, hω0, hFI, -, hRR⟩ := hRRK k F hk hF n hg
  have hspan := (finrank_eq_one_iff_of_nonzero' ω hω0).mp hΩ
  exact ⟨K, hRR, finrank_boundedPoleForms_eq_finrank_riemannRochSpace K ω hω0 hFI hspan⟩

end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma finrank_riemannRochSpace_le_finrank_add (E Y : HDiv k F) (f : F) (hf0 : f ≠ 0) (hf : InL E f)
    (hfd : FiniteDimensional k (LSp (Y + E))) :
    Module.finrank k (LSp Y) ≤ Module.finrank k (LSp (Y + E)) := by
  let μ : F →ₗ[k] F := LinearMap.mulRight k f
  have hinj : Function.Injective μ := fun a b hab => mul_right_cancel₀ hf0 hab
  have hle : (LSp Y).map μ ≤ LSp (Y + E) := by
    rw [LSp, Submodule.map_span_le]
    intro x hx
    apply Submodule.subset_span
    intro V t ht
    have hu : V.1.valuation t ≠ 0 := valuation_ne_zero_of_isUnif V t ht
    change V.1.valuation (x * f) ≤ _
    rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ hu]
    exact mul_le_mul' (hx V t ht) (hf V t ht)
  let e := Submodule.equivMapOfInjective μ hinj (LSp Y)
  rw [e.finrank_eq]
  exact Submodule.finrank_mono hle

private lemma inL_eq_zero_of_deg_lt_zero (g : ℤ) (K : HDiv k F)
    (hRR : ∀ D : HDiv k F,
      (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (K - D)) = HDiv.deg D + 1 - g)
    (hfd : ∀ D : HDiv k F, FiniteDimensional k (LSp D))
    (hL0 : Module.finrank k (LSp (0 : HDiv k F)) = 1)
    (E : HDiv k F) (hE : HDiv.deg E < 0) (f : F) (hf : InL E f) : f = 0 := by
  by_contra hf0
  have h1 := finrank_riemannRochSpace_le_finrank_add E (K - E - E) f hf0 hf (hfd _)
  have h2 := finrank_riemannRochSpace_le_finrank_add E (K - E) f hf0 hf (hfd _)
  rw [sub_add_cancel] at h1 h2
  have r0 := hRR 0
  have r2 := hRR (E + E)
  rw [sub_zero, deg_zero_divisor, hL0] at r0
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
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma inL_eq_zero_of_deg_zero_of_not_mem_prin (hdeg1 : ∀ V : HPlace k F, V.deg = 1)
    (hneg : ∀ E : HDiv k F, HDiv.deg E < 0 → ∀ f : F, InL E f → f = 0)
    (D : HDiv k F) (hD0 : HDiv.deg D = 0) (hDp : D ∉ Prin k F) (f : F) (hf : InL D f) :
    f = 0 := by
  by_contra hf0
  have hff : ∀ V : HPlace k F, V.1.valuation f * V.1.valuation f⁻¹ = 1 := fun V => by
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  by_cases hinv : InL (-D) f⁻¹
  · apply hDp
    refine ⟨f⁻¹, inv_ne_zero hf0, fun V t ht => ?_⟩
    have hu : V.1.valuation t ≠ 0 := valuation_ne_zero_of_isUnif V t ht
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
    have hd := uniformizer_zpow_sub_one_le_of_lt V t f⁻¹ ht _ hlt
    have hin : InL (D - Finsupp.single V 1) f := by
      intro V' t' ht'
      by_cases hV : V' = V
      · subst hV
        rw [valuation_uniformizer_eq₄ V' t t' ht ht'] at hd
        have hu : V'.1.valuation t' ≠ 0 := valuation_ne_zero_of_isUnif V' t' ht'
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
      rw [this, hD0, deg_single_eq_one_of_deg_eq_one V (hdeg1 V)]; norm_num
    exact hf0 (hneg _ hdeg f hin)

end

theorem nonprincipalSpecialityIndexFbar_of_riemannRochCanonical (hB : V.CurveBasicProperties.{0}) (hRRK : V.RiemannRochCanonicalFiniteClosure) : NonprincipalSpecialityIndexFbar := by
  intro k F _ _ _ _ hk hF g hg D hD0 hDp
  obtain ⟨K, hRR, hiso⟩ := exists_canonical_riemannRoch_finrank_forms_fbar hB hRRK k F hk hF g hg
  obtain ⟨-, -, -, hL0, -, hdeg1, -⟩ := hB k F hF
  have hneg : ∀ E : HDiv k F, HDiv.deg E < 0 → ∀ f : F, InL E f → f = 0 :=
    fun E hE f hf => inL_eq_zero_of_deg_lt_zero g K hRR (fun D => (hg.1 D).1) hL0 E hE f hf
  have hLD : LSp D = ⊥ :=
    Submodule.span_eq_bot.mpr (fun f hf => inL_eq_zero_of_deg_zero_of_not_mem_prin hdeg1 hneg D hD0 hDp f hf)
  have r := hRR D
  rw [hLD, finrank_bot, hD0] at r
  rw [hiso, ← sub_eq_add_neg]
  push_cast at r
  omega

theorem riemannRochGenusSubOneFbar_of_riemannRochCanonical (hB : V.CurveBasicProperties.{0}) (hRRK : V.RiemannRochCanonicalFiniteClosure) : RiemannRochGenusSubOneFbar := by
  intro k F _ _ _ _ hk hF g hg A hA
  obtain ⟨K, hRR, hiso⟩ := exists_canonical_riemannRoch_finrank_forms_fbar hB hRRK k F hk hF g hg
  have r := hRR A
  rw [hA] at r
  rw [hiso, ← sub_eq_add_neg]
  omega

end O
end PadicSections

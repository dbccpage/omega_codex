import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.LaurentDerivative
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_differential_uniformizer_eq_unit_smul {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hE : IsLaurentExpansionAt V t φ)
    (hder : ∀ h : F, ∃ u : F, KaehlerDifferential.D k F h = u • KaehlerDifferential.D k F t ∧
      ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1))
    {t' : F} (ht' : IsUnif V t') :
    ∃ e : F, KaehlerDifferential.D k F t' = e • KaehlerDifferential.D k F t ∧
      V.1.valuation e = 1 := by
  obtain ⟨e, he, hc⟩ := hder t'
  exact ⟨e, he, valuation_derivative_uniformizer_eq_one₂ hE ht' hc⟩

theorem uniformizer_valuation_eq {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

end

theorem formDivisorOfResidueMaps_holds : FormDivisorOfResidueMaps := by
  intro hB hR k F _ _ _ _ hF ω hω
  classical
  obtain ⟨-, hunif, hdiv, -, hinf, -, hΩ⟩ := hB k F hF
  have hres : ∀ V : HPlace k F, ∃ (t : F) (φ : F →ₐ[k] LaurentSeries k), IsLaurentExpansionAt V t φ ∧
      KaehlerDifferential.D k F t ≠ 0 ∧ ∀ h : F, ∃ u : F,
        KaehlerDifferential.D k F h = u • KaehlerDifferential.D k F t ∧
        ∀ n : ℤ, (φ u).coeff n = ((n + 1 : ℤ) : k) * (φ h).coeff (n + 1) := by
    intro V
    obtain ⟨r, t, φ, hE, hr⟩ := hR k F hF V
    exact ⟨t, φ, hE, differential_eq_smul_laurentDerivative hΩ hE hr⟩
  choose T Φ hE hT0 hder using hres
  obtain ⟨V₀⟩ : Nonempty (HPlace k F) := by
    exact inferInstance
  set x := T V₀ with hxdef
  have hx : KaehlerDifferential.D k F x ≠ 0 := hT0 V₀
  obtain ⟨g, hg⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).1 hΩ ω
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_smul] at hg; exact hω hg.symm
  choose a ha _ using fun V => hder V x
  have ha0 : ∀ V, a V ≠ 0 := fun V h => hx (by rw [ha V, h, zero_smul])
  have hord : ∀ V : HPlace k F, ∃ n : ℤ,
      V.1.valuation (g * a V) = V.1.valuation (T V) ^ n := by
    intro V
    obtain ⟨D, hD⟩ := hdiv (g * a V) (mul_ne_zero hg0 (ha0 V))
    exact ⟨D V, hD V (T V) (hE V).1⟩
  choose κ hκ using hord
  have hfin : (Function.support κ).Finite := by
    refine (((finite_places_valuation_ne_one hunif hdiv hg0).union (finite_not_isUnif_sub_const hB hF hx))).subset fun V hV => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨h1, c, hc⟩ := hnot
    obtain ⟨e, he, hev⟩ := exists_differential_uniformizer_eq_unit_smul (hE V) (hder V) hc
    have h2 : KaehlerDifferential.D k F (x - algebraMap k F c) = KaehlerDifferential.D k F x := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [h2, ha V] at he
    have h3 : a V = e := smul_left_injective F (hT0 V) he
    have h4 : V.1.valuation (g * a V) = V.1.valuation (T V) ^ (0 : ℤ) := by
      rw [map_mul, h1, h3, hev, one_mul, zpow_zero]
    rw [hκ V] at h4
    have hpos : 0 < V.1.valuation (T V) := zero_lt_iff.2 (Voc_unif_ne_zero V (hE V).1)
    exact hV (zpow_right_injective₀ hpos (hE V).1.1.ne h4)
  refine ⟨Finsupp.ofSupportFinite κ hfin, fun E => ?_⟩
  have hK : ∀ V, (Finsupp.ofSupportFinite κ hfin) V = κ V := fun V => rfl
  have hω' : ∀ V, ω = (g * a V) • KaehlerDifferential.D k F (T V) := by
    intro V; rw [← hg, ha V, smul_smul]
  rw [Finsupp.le_def]
  constructor
  · intro hI V
    obtain ⟨h, hh, hv⟩ := hI V (T V) (hE V).1
    rw [hω' V] at hh
    have h1 : g * a V = h := smul_left_injective F (hT0 V) hh
    rw [← h1, hκ V] at hv
    have hpos : 0 < V.1.valuation (T V) := zero_lt_iff.2 (Voc_unif_ne_zero V (hE V).1)
    have := (zpow_le_zpow_iff_right_of_lt_one₀ hpos (hE V).1.1).1 hv
    rw [Finsupp.neg_apply, hK]
    omega
  · intro hle V t' ht'
    obtain ⟨e, he, hev⟩ := exists_differential_uniformizer_eq_unit_smul (hE V) (hder V) ht'
    have he0 : e ≠ 0 := fun h => by rw [h, map_zero] at hev; exact zero_ne_one hev
    refine ⟨g * a V / e, ?_, ?_⟩
    · show ω = (g * a V / e) • KaehlerDifferential.D k F t'
      rw [he, smul_smul, div_mul_cancel₀ _ he0, hω' V]
    · have h1 := hle V
      rw [Finsupp.neg_apply, hK] at h1
      rw [map_div₀, hev, div_one, hκ V, uniformizer_valuation_eq (hE V).1 ht']
      have hpos : 0 < V.1.valuation t' := zero_lt_iff.2 (Voc_unif_ne_zero V ht')
      exact (zpow_le_zpow_iff_right_of_lt_one₀ hpos ht'.1).2 (by omega)

end V
end PadicSections

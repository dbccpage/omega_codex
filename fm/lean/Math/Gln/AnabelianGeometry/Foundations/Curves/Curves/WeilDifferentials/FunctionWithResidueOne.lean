import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.ResidueStatements

universe u

namespace PadicSections
namespace K

open B

theorem valuation_eq_of_isUnif_of_isUnif₄ {k F : Type u} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem residueOne_res (k : Type u) [Field k] :
    PadicSections.V.LaurentResidueMulDeriv (PadicSections.V.LaurentSeriesX (k := k))⁻¹ (PadicSections.V.LaurentSeriesX (k := k)) = 1 := by
  have hinv : (PadicSections.V.LaurentSeriesX (k := k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    simp [PadicSections.V.LaurentSeriesX, HahnSeries.single_mul_single]
  rw [hinv]
  unfold PadicSections.V.LaurentResidueMulDeriv PadicSections.V.LaurentSeriesX
  rw [finsum_eq_single _ 1]
  · simp
  · intro n hn
    simp [hn]

theorem exists_residue_one (h1u : UniformizerDifferentialUnit.{u}) : ExistsResidueOne.{u} := by
  intro k F _ _ _ _ hB hrk V r hr η K hK
  obtain ⟨t, φ, hE, hres⟩ := hr
  have ht : IsUnif V t := hE.1
  have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h0 => htne (by simp [h0])
  obtain ⟨h, hη, hh⟩ := (hK (-K)).2 le_rfl V t ht
  rw [Finsupp.neg_apply, neg_neg] at hh
  have hnot : ¬ V.1.valuation h ≤ V.1.valuation t ^ (K V + 1) := by
    intro hle
    have hF : O.FormIn ((-K - Finsupp.single V (1 : ℤ) : HDiv k F)) η := by
      intro V' t' ht'
      by_cases hV : V' = V
      · rw [hV] at ht' ⊢
        obtain ⟨w, hw, hwv⟩ := h1u k F hB hrk V r t φ hE hres t' ht'
        have hw0 : w ≠ 0 := by rintro rfl; simp at hwv
        refine ⟨h * w⁻¹, ?_, ?_⟩
        · rw [hη]
          show h • KaehlerDifferential.D k F t = (h * w⁻¹) • KaehlerDifferential.D k F t'
          rw [hw, smul_smul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
        · have he : -((-K - Finsupp.single V (1 : ℤ) : HDiv k F) V) = K V + 1 := by
            rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]; ring
          rw [he, map_mul, map_inv₀, hwv, inv_one, mul_one, ← valuation_eq_of_isUnif_of_isUnif₄ V ht ht']
          exact hle
      · obtain ⟨h', hη', hh'⟩ := (hK (-K)).2 le_rfl V' t' ht'
        refine ⟨h', hη', ?_⟩
        have h0 : (Finsupp.single V (1 : ℤ)) V' = 0 :=
          Finsupp.single_apply_eq_zero.2 (fun h => (hV h).elim)
        rw [Finsupp.sub_apply, h0, sub_zero]
        exact hh'
    have := ((hK _).1 hF) V
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hnot (by simp)
  obtain ⟨u, hu⟩ : ∃ u : F, u = h * t ^ (-(K V)) := ⟨_, rfl⟩
  have hhu : h = u * t ^ (K V) := by
    rw [hu, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  have hvu : V.1.valuation u = 1 := by
    have hle : V.1.valuation u ≤ 1 := by
      rw [hu, map_mul, map_zpow₀]
      calc V.1.valuation h * V.1.valuation t ^ (-(K V))
          ≤ V.1.valuation t ^ (K V) * V.1.valuation t ^ (-(K V)) := by gcongr
        _ = 1 := by rw [← zpow_add₀ htne, add_neg_cancel, zpow_zero]
    refine le_antisymm hle (not_lt.1 fun hlt => hnot ?_)
    have h2 := ht.2 u hlt
    rw [hhu, map_mul, map_zpow₀, zpow_add_one₀ htne, mul_comm (V.1.valuation t ^ (K V))]
    gcongr
  have hu0 : u ≠ 0 := by rintro rfl; simp at hvu
  refine ⟨u⁻¹ * t ^ (-(K V) - 1), ?_, ?_⟩
  · intro t' ht'
    rw [map_mul, map_inv₀, hvu, inv_one, one_mul, map_zpow₀, valuation_eq_of_isUnif_of_isUnif₄ V ht ht']
  · have hfh : (u⁻¹ * t ^ (-(K V) - 1)) * h = t⁻¹ := by
      rw [hhu, show u⁻¹ * t ^ (-(K V) - 1) * (u * t ^ (K V)) =
          (u⁻¹ * u) * (t ^ (-(K V) - 1) * t ^ (K V)) by ring, inv_mul_cancel₀ hu0, one_mul,
        ← zpow_add₀ ht0]
      rw [show -(K V) - 1 + K V = -1 by ring, zpow_neg_one]
    have hη' : (u⁻¹ * t ^ (-(K V) - 1)) • η = t⁻¹ • KaehlerDifferential.D k F t := by
      rw [hη, smul_smul, hfh]
    rw [hη', hres, map_inv₀, hE.2.1]
    exact residueOne_res k

end K
end PadicSections

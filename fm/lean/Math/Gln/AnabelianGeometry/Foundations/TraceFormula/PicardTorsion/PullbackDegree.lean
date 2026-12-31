import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Statement
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G
namespace CoverDegreePullback

open B V K UnramifiedGaloisCover

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

private theorem val_one_of_over {P' : HPlace k F'} {P : HPlace k F} (h : PlaceLiesOver₅ P' P) {u : F}
    (hu : P.1.valuation u = 1) : P'.1.valuation (algebraMap F F' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ P.1 := (P.1.valuation_le_one_iff u).1 hu.le
  have h2 : u⁻¹ ∈ P.1 := (P.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
  rw [← h] at h1 h2
  rw [ValuationSubring.mem_comap] at h1 h2
  have a1 := (P'.1.valuation_le_one_iff _).2 h1
  have a2 := (P'.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : P'.1.valuation (algebraMap F F' u) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hu0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem val_map (c : UnramifiedGaloisCover₂ k F F') (P' : HPlace k F') {f t : F} {m : ℤ}
    (ht : IsUnif (c.res P') t) (hf : (c.res P').1.valuation f = (c.res P').1.valuation t ^ m)
    {t' : F'} (ht' : IsUnif P' t') :
    P'.1.valuation (algebraMap F F' f) = P'.1.valuation t' ^ m := by
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hu : (c.res P').1.valuation (f / t ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, hf, div_self (zpow_ne_zero _ ht0)]
  have h1 := val_one_of_over (c.hres P').1 hu
  have h2 := (c.hres P').2 t t' ht ht'
  have hf' : algebraMap F F' f = algebraMap F F' (f / t ^ m) * algebraMap F F' t ^ m := by
    rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ htne)]
  rw [hf', map_mul, h1, one_mul, map_zpow₀, h2, pow_one]

theorem pullback_principal_holds : UnramifiedCoverNorm.DivisorMapEqPullback := by
  intro k F F' _ _ _ _ _ _ _ _ hF _ c f D _ hfD P' t' ht'
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF (c.res P')
  rw [UnramifiedGaloisCover₂.pull_apply]
  exact val_map c P' ht (hfD _ t ht) ht'

open Classical in
theorem push_apply (c : UnramifiedGaloisCover₂ k F F') (E : HDiv k F') (P : HPlace k F) :
    c.push E P = ∑ P' ∈ E.support.filter (fun P' => c.res P' = P), E P' := by
  simp only [UnramifiedGaloisCover₂.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain]
  rw [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P' _ => ?_
  rw [Finsupp.single_apply]

open Classical in
theorem push_pull (c : UnramifiedGaloisCover₂ k F F') (D : HDiv k F) :
    c.push (c.pull D) = Module.finrank F F' • D := by
  have := c.hfin
  have := c.hgal
  ext P
  rw [push_apply, Finsupp.smul_apply]
  obtain ⟨W, hWP, hW⟩ := c.exists_place_above₆ P
  have hsum : ∑ P' ∈ (c.pull D).support.filter (fun P' => c.res P' = P), c.pull D P' =
      ∑ P' ∈ (c.pull D).support.filter (fun P' => c.res P' = P), D P :=
    Finset.sum_congr rfl fun P' hP' => by
      rw [Finset.mem_filter] at hP'
      rw [UnramifiedGaloisCover₂.pull_apply, hP'.2]
  rw [hsum, Finset.sum_const]
  by_cases hD : D P = 0
  · rw [hD, smul_zero, smul_zero]
  · have hS : (c.pull D).support.filter (fun P' => c.res P' = P) =
        Finset.univ.image (fun τ : F' ≃ₐ[F] F' => HPlace.push (ConstantPreservingAut₄ τ) W) := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, UnramifiedGaloisCover₂.pull_apply, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        obtain ⟨τ, rfl⟩ := (hW P').1 h
        exact ⟨τ, rfl⟩
      · rintro ⟨τ, rfl⟩
        have h := (hW (HPlace.push (ConstantPreservingAut₄ τ) W)).2 ⟨τ, rfl⟩
        exact ⟨by rw [h]; exact hD, h⟩
    rw [hS, Finset.card_image_of_injective _ (fun τ τ' h => c.hfree W τ τ' h), Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]

theorem pushPull : PushPullbackDivisor := by
  intro k F F' _ _ _ _ _ _ _ _ _ _ c D
  exact push_pull c D

theorem deg_push [IsAlgClosed k] (hF : IsFunField k F) (hF' : IsFunField k F') (c : UnramifiedGaloisCover₂ k F F')
    (E : HDiv k F') : HDiv.deg (c.push E) = HDiv.deg E := by
  unfold HDiv.deg UnramifiedGaloisCover₂.push
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun P' _ => ?_
  rw [PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF, PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF']

theorem degPull : DegreePullback := by
  intro k F F' _ _ _ _ _ _ _ _ hF hF' c D
  rw [← deg_push hF hF' c, push_pull]
  change degHom k F (Module.finrank F F' • D) = _
  rw [map_nsmul, nsmul_eq_mul]
  rfl

end CoverDegreePullback
end G
end PadicSections

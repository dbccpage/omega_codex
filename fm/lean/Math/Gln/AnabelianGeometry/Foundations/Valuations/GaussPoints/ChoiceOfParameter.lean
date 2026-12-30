import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.BoundStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.NonconstantLift
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.NormalClosurePlaces

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_eq_one_iff_ne_zero_and_mem_and_inv_mem {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (A.valuation_le_one_iff x).1 h.le, (A.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    have a := (A.valuation_le_one_iff x).2 h1
    have b := (A.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at b
    have hpos : A.valuation x ≠ 0 := by simpa using hx
    exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 hpos)).1 b)

theorem valuation_lt_one_iff_mem_and_not_inv_mem {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x ∈ A ∧ ¬ (x ≠ 0 ∧ x⁻¹ ∈ A) := by
  rw [lt_iff_le_and_ne, A.valuation_le_one_iff, Ne, valuation_eq_one_iff_ne_zero_and_mem_and_inv_mem]
  tauto

theorem comap_valuation_eq_one_iff₂ {K K' : Type} [Field K] [Field K'] (f : K →+* K') (W : ValuationSubring K') (x : K) :
    (W.comap f).valuation x = 1 ↔ W.valuation (f x) = 1 := by
  rw [valuation_eq_one_iff_ne_zero_and_mem_and_inv_mem, valuation_eq_one_iff_ne_zero_and_mem_and_inv_mem]
  simp only [ValuationSubring.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem valuation_comap_lt_one_iff₂ {K K' : Type} [Field K] [Field K'] (f : K →+* K') (W : ValuationSubring K') (x : K) :
    (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_not_inv_mem, valuation_lt_one_iff_mem_and_not_inv_mem]
  simp only [ValuationSubring.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem separatingElementExists_of_descent (hND : SeparatingChoiceOnPoints) (hR3 : FiniteFunctionsSeparateConjugates) (hRes : GaussRingAndPointRestriction)
    (hInv : GaussRingAndPointGaloisInvariance) (hDesc : SeparatingElementDescent) : SeparatingElementExists := by
  intro p l hp hl k₁ F F' _ _ _ _ _ _ _ _ _ hfg hF hfin hgal O hfree k w gs hgood
  classical
  have hF' : IsFunField k₁ F' := finiteExtensionIsFunField_holds k₁ F F' hfin hF
  have hcomp : (algebraMap F F').comp (algebraMap k₁ F) = algebraMap k₁ F' :=
    (IsScalarTower.algebraMap_eq k₁ F F').symm
  have hfree' : ∀ σ : F' ≃ₐ[F] F', σ ≠ 1 → ∀ u : ValuationSubring F',
      valuationLiesOverAlong ((algebraMap F F').comp (algebraMap k₁ F)) O u → u.comap σ.toAlgHom.toRingHom ≠ u := by
    rw [hcomp]; exact hfree
  obtain ⟨Y₁, hY₁⟩ := hR3 k₁ F F' O hfin hfree'
  choose y hyc hyw hyv using fun i => grdOne2D2Lift_holds k₁ F O (w i) (gs i) (hgood i)
  obtain ⟨z₀, hz₀t, hz₀s⟩ := exists_separating_transcendental₂ hF'
  have hz₀ : GrdSet (k₁ := k₁) p z₀ := ⟨inferInstance, hp, inferInstance, hfg, hF', hz₀t, hz₀s⟩
  have hσk : ∀ (σ : F' ≃ₐ[F] F') (c : k₁), σ (algebraMap k₁ F' c) = algebraMap k₁ F' c := by
    intro σ c
    rw [IsScalarTower.algebraMap_apply k₁ F F', AlgEquiv.commutes]
  set Y0 : Finset F' := insert z₀ ((Y₁.filter (fun y => y ∉ Set.range (algebraMap k₁ F'))) ∪
    Finset.univ.image (fun i => algebraMap F F' (y i))) with hY0
  set Y : Finset F' := Finset.univ.biUnion (fun σ : F' ≃ₐ[F] F' => Y0.image σ) with hYdef
  have hmemY : ∀ (σ : F' ≃ₐ[F] F') (y0 : F'), y0 ∈ Y0 → σ y0 ∈ Y := fun σ y0 h =>
    Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ _, Finset.mem_image_of_mem _ h⟩
  have hY0nonconst : ∀ y0 ∈ Y0, y0 ∉ Set.range (algebraMap k₁ F') := by
    intro y0 hy0
    rw [hY0, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hy0
    rcases hy0 with rfl | ⟨-, h⟩ | ⟨i, -, rfl⟩
    · rintro ⟨c, hc⟩
      exact hz₀t (hc ▸ isAlgebraic_algebraMap c)
    · exact h
    · rintro ⟨c, hc⟩
      apply hyc i
      refine ⟨c, (algebraMap F F').injective ?_⟩
      rw [← hc, IsScalarTower.algebraMap_apply k₁ F F']
  have hYnc : ∀ y ∈ Y, y ∉ Set.range (algebraMap k₁ F') := by
    intro y hy
    obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hσ
    rintro ⟨c, hc⟩
    apply hY0nonconst y0 hy0
    refine ⟨c, ?_⟩
    have := congrArg σ.symm hc
    rw [AlgEquiv.symm_apply_apply] at this
    rw [← this, hσk σ.symm c]
  have hYkeep : ∀ (τ : F' ≃ₐ[F] F'), ∀ y ∈ Y, τ y ∈ Y := by
    intro τ y hy
    obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hσ
    have := hmemY (τ * σ) y0 hy0
    simpa using this
  obtain ⟨z', hz'S, hz'fix, hone, hgauss⟩ := hND k₁ F' p O z₀ hz₀ Y
    ⟨z₀, hmemY 1 z₀ (Finset.mem_insert_self _ _)⟩ hYnc
  have hfixG : ∀ τ : F' ≃ₐ[F] F', τ z' = z' := fun τ =>
    hz'fix (τ.restrictScalars k₁) (fun y hy => hYkeep τ y hy)
  obtain ⟨z, rfl, hzS⟩ := hDesc k₁ F F' p z' hfin hgal hF hz'S hfixG
  refine ⟨z, hzS, hz'S, fun i => ?_, ?_⟩
  · obtain ⟨W', hW'⟩ := valuationRingExtendsAlongEmbedding_holds.1 F F' (algebraMap F F') (w i)
    have hW'c : W'.comap (algebraMap F F') = w i := by
      ext x; exact hW' x
    obtain ⟨hov, -⟩ := hgood i
    have hW'O : W'.comap (algebraMap k₁ F') = O := by
      ext c
      rw [ValuationSubring.mem_comap, IsScalarTower.algebraMap_apply k₁ F F', hW' _]
      exact hov c
    have hyW' : algebraMap F F' (y i) ∈ W' := (hW' _).2 (hyw i)
    have hyv' : ∀ c ∈ O, W'.valuation (algebraMap F F' (y i) - algebraMap k₁ F' c) = 1 := by
      intro c hc
      rw [IsScalarTower.algebraMap_apply k₁ F F', ← map_sub, ← comap_valuation_eq_one_iff₂, hW'c]
      exact hyv i c hc
    have hG' := hgauss W' hW'O ⟨algebraMap F F' (y i), hmemY 1 _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), hyW', hyv'⟩
    have := (hRes k₁ F F' p O z hfin hzS hz'S).1 W' hG'
    rwa [hW'c] at this
  · intro σ hσ u hu hsame
    have hov : valuationLiesOverAlong ((algebraMap F F').comp (algebraMap k₁ F)) O u := by
      intro c
      rw [hcomp, ← ValuationSubring.mem_comap, hu.1]
    obtain ⟨y1, hy1, hy1a, hy1b⟩ := hY₁ σ hσ u hov
    have hy1nonconst : y1 ∉ Set.range (algebraMap k₁ F') := by
      rintro ⟨c, rfl⟩
      rw [hσk] at hy1b
      have h2 : u.valuation (1 : F') < 1 := by
        have : (1 : F') = algebraMap k₁ F' c - (algebraMap k₁ F' c - 1) := by ring
        rw [this]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hy1a hy1b)
      rw [map_one] at h2
      exact lt_irrefl _ h2
    have hy1Y : y1 ∈ Y := by
      have := hmemY 1 y1 (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hy1, hy1nonconst⟩)))
      simpa using this
    obtain ⟨hu1, W, hW, hlt⟩ := hu
    have hu' : u.comap σ.toAlgHom.toRingHom ∈ pointsBelowGaussRings O (algebraMap F F' z) := by
      refine ⟨?_, W.comap σ.toAlgHom.toRingHom, (hInv k₁ F F' p O z hz'S σ).1 W hW,
        lt_of_le_of_ne (fun x hx => hlt.le hx) (fun heq => hlt.ne ?_)⟩
      · ext c
        rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
        show σ (algebraMap k₁ F' c) ∈ u ↔ c ∈ O
        rw [hσk, ← ValuationSubring.mem_comap, hu1]
      · ext x
        have := SetLike.ext_iff.1 heq (σ.symm x)
        simp only [ValuationSubring.mem_comap] at this
        have e : σ.toAlgHom.toRingHom (σ.symm x) = x := AlgEquiv.apply_symm_apply σ x
        rwa [e] at this
    rcases hone u ⟨hu1, W, hW, hlt⟩ (u.comap σ.toAlgHom.toRingHom) hu' hsame y1 hy1Y with
      ⟨c, -, hA, hB⟩ | ⟨hA, -⟩
    · unfold hasValueAtPoint at hA hB
      rw [valuation_comap_lt_one_iff₂] at hB
      have hB' : u.valuation (σ y1 - algebraMap k₁ F' c) < 1 := by
        have e : σ.toAlgHom.toRingHom (y1 - algebraMap k₁ F' c) = σ y1 - algebraMap k₁ F' c := by
          show σ (y1 - algebraMap k₁ F' c) = _
          rw [map_sub, hσk]
        rwa [e] at hB
      have key : (1 : F') = (y1 - (y1 - algebraMap k₁ F' c)) +
          ((σ y1 - algebraMap k₁ F' c) - (σ y1 - 1)) := by ring
      have h1 : u.valuation (y1 - (y1 - algebraMap k₁ F' c)) < 1 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hy1a hA)
      have h2 : u.valuation ((σ y1 - algebraMap k₁ F' c) - (σ y1 - 1)) < 1 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hB' hy1b)
      have h3 : u.valuation (1 : F') < 1 := by
        rw [key]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
      rw [map_one] at h3
      exact lt_irrefl _ h3
    · unfold hasValueAtPoint at hA
      rw [map_zero, sub_zero] at hA
      have hy0 : y1 ≠ 0 := by
        rintro rfl; exact hy1nonconst ⟨0, map_zero _⟩
      have h3 : u.valuation (1 : F') < 1 := by
        rw [← mul_inv_cancel₀ hy0, map_mul]
        calc u.valuation y1 * u.valuation y1⁻¹ ≤ u.valuation y1 * 1 := by gcongr
          _ = u.valuation y1 := mul_one _
          _ < 1 := hy1a
      rw [map_one] at h3
      exact lt_irrefl _ h3

end G
end PadicSections

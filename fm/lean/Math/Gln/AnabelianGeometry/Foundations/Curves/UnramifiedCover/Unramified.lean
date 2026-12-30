import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.GenericUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.RationalOrGeneric
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.RationalUniformizer

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_base_isUnif_pullback_of_rational (hPv : PlaceDivisorSecondStatement) (hMp0 : FunctionFieldMapProperties) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (ι : F →ₐ[k] E)
    (hunr : ∀ (W : B.HPlace k E) (V : B.HPlace k F) (t : F), W.1.comap ι.toRingHom = V.1 → B.IsUnif V t →
      B.IsUnif W (ι t))
    (M₀ : CurveModelData k Ω F) (M : CurveModelData k Ω E) (hM₀ : M₀.ok) (hM : M.ok) (j : M₀.C.F →ₐ[Ω] M.C.F)
    (hjMp : CommutesWithGaloisLifts k M₀.C M.C j) (hjc : ∀ y : F, j (M₀.j y) = M.j (ι y)) (W : M.C.CurvePlace₂)
    (hW : M.C.IsRationalPointOver (k0 k k Ω) W) : ∃ t : F, B.IsUnif W (j (M₀.j t)) := by
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have hC₀ : M₀.C.IsCurveModel := hM₀.2.1.1
  have hC : M.C.IsCurveModel := hM.2.1.1
  have hund : (und j W).1 = W.1.comap (j : M₀.C.F →+* M.C.F) :=
    (hMp0 p k k Ω hp hU M₀.C M.C hC₀ hC j hjMp).2.1 W
  have hVpt : M₀.C.IsRationalPointOver (k0 k k Ω) (und j W) := by
    rw [hPv p k k Ω hp hU M₀.C hC₀ _ (und j W)]
    intro f hf hfV
    have hfF : f ∈ M₀.C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hf)
    rw [hM₀.2.2.2.2.1] at hfF
    obtain ⟨y, rfl⟩ := hfF
    have hjW : j (M₀.j y) ∈ W.1 := by
      have h := hfV
      rw [hund] at h
      exact h
    have hjF : j (M₀.j y) ∈ M.C.FunctionSubfieldOver (k0 k k Ω) := by
      rw [hjc, hM.2.2.2.2.1]; exact ⟨ι y, rfl⟩
    obtain ⟨a, haL, ha⟩ := hW.2 _ hjF hjW
    have hVa : (und j W).1.valuation (M₀.j y - algebraMap Ω M₀.C.F a) < 1 := by
      rw [valuation_lt_one_iff_of_comap j hund, map_sub, AlgHom.commutes]; exact ha
    have hex : ∃ b : Ω, (und j W).1.valuation (M₀.j y - algebraMap Ω M₀.C.F b) < 1 := ⟨a, hVa⟩
    have hvl : M₀.C.vl (und j W) (M₀.j y) = a := by
      unfold Cv.vl
      rw [dif_pos hex]
      have hs := Classical.choose_spec hex
      set b := Classical.choose hex
      have hd : (und j W).1.valuation (algebraMap Ω M₀.C.F (a - b)) < 1 := by
        have : algebraMap Ω M₀.C.F (a - b) =
            (M₀.j y - algebraMap Ω M₀.C.F b) - (M₀.j y - algebraMap Ω M₀.C.F a) := by
          rw [map_sub]; ring
        rw [this]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs hVa)
      have := PadicSections.G.eq_zero_of_valuation_algebraMap_lt_one₃ M₀.C (und j W) hd
      exact (sub_eq_zero.mp this).symm
    rw [hvl]; exact haL
  obtain ⟨v, hv⟩ := (hM₀.2.2.2.2.2.2.1 (und j W)).mp hVpt
  obtain ⟨w, hw⟩ := (hM.2.2.2.2.2.2.1 W).mp hW
  have hv1 : (und j W).1.comap M₀.j = v.1 := (hM₀.2.2.2.2.2.1 v (und j W)).mp hv.symm
  have hw1 : W.1.comap M.j = w.1 := (hM.2.2.2.2.2.1 w W).mp hw.symm
  have hrh : (j : M₀.C.F →+* M.C.F).comp M₀.j = M.j.comp (ι : F →+* E) := RingHom.ext hjc
  have hcomap : w.1.comap ι.toRingHom = v.1 := by
    rw [← hv1, ← hw1, hund, ValuationSubring.comap_comap, ValuationSubring.comap_comap, hrh]
    rfl
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hM₀.1).2.1 v
  have h1 := hunr w v t hcomap ht
  have h2 := hM.2.2.2.2.2.2.2.1 w (ι t) h1
  rw [hw, ← hjc] at h2
  exact ⟨t, h2⟩

theorem coverPreservesUniformizers_of (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) (hMp0 : FunctionFieldMapProperties) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) : CoverPreservesUniformizers := by
  intro p k Ω _ _ _ hp hU F E _ _ _ _ ι G _ _ σ hσ hfix hunr M₀ M hM₀ hM j hjMp hjc W τ hτ
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have hC₀ : M₀.C.IsCurveModel := hM₀.2.1.1
  have hC : M.C.IsCurveModel := hM.2.1.1
  have hund : (und j W).1 = W.1.comap (j : M₀.C.F →+* M.C.F) :=
    (hMp0 p k k Ω hp hU M₀.C M.C hC₀ hC j hjMp).2.1 W
  suffices hex : ∃ h : M₀.C.F, B.IsUnif W (j h) by
    obtain ⟨h, hh⟩ := hex
    exact isUnif_map_of_isUnif_map j hund hh hτ
  rcases pt_or_gp hPv hGv hp hU M.C hC W with hPt | hGp
  · exact exists_isUnif_pullback_of_rational hPv hMp0 hp hU ι hunr M₀ M hM₀ hM j hjMp hjc W hPt
  · have hinf := (PadicSections.V.CBaseT_base k E hM.1).2.2.2.2.1
    obtain ⟨w⟩ := hinf.nonempty
    have hW₁ : M.C.IsRationalPointOver (k0 k k Ω) (M.e w) := (hM.2.2.2.2.2.2.1 (M.e w)).mpr ⟨w, rfl⟩
    obtain ⟨t₁, hh₁⟩ := exists_base_isUnif_pullback_of_rational hPv hMp0 hp hU ι hunr M₀ M hM₀ hM j hjMp hjc (M.e w) hW₁
    obtain ⟨Δ⟩ := hDe p k k Ω hp hU M.C hC
    have hx0 : Δ.dr (j (M₀.j t₁)) ≠ 0 := derivation_uniformizer_ne_zero₂ Δ hh₁
    have hxF : j (M₀.j t₁) ∈ M.C.FunctionSubfieldOver (k0 k k Ω) := by
      rw [hjc, hM.2.2.2.2.1]; exact ⟨ι t₁, rfl⟩
    have hdrF : Δ.dr (j (M₀.j t₁)) ∈ M.C.FunctionSubfieldOver (k0 k k Ω) :=
      ((hDe2 p k k Ω hp hU M.C hC Δ).2.2.2 (k0 k k Ω)).2 _ hxF
    have hdx : W.1.valuation (Δ.dr (j (M₀.j t₁))) = 1 := valuation_eq_one_at_genericPoint₂ M.C _ W hGp _ hdrF hx0
    have hu := isUnif_sub_value_of_deriv_unit hDe2 hp hU M.C hC Δ W hGp hxF hdx
    refine ⟨M₀.j t₁ - algebraMap Ω M₀.C.F (M.C.vl W (j (M₀.j t₁))), ?_⟩
    rw [map_sub, AlgHom.commutes]
    exact hu

end PadicSections.G.Mv

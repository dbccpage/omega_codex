import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.UniformizerPullback
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_isUnif_pullback_of_rational (hPv : PlaceDivisorSecondStatement) (hMp0 : FunctionFieldMapProperties) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E]
    (ι : F →ₐ[k] E)
    (hunr : ∀ (W : B.HPlace k E) (V : B.HPlace k F) (t : F), W.1.comap ι.toRingHom = V.1 → B.IsUnif V t →
      B.IsUnif W (ι t))
    (M₀ : CurveModelData k Ω F) (M : CurveModelData k Ω E) (hM₀ : M₀.ok) (hM : M.ok) (j : M₀.C.F →ₐ[Ω] M.C.F)
    (hjMp : CommutesWithGaloisLifts k M₀.C M.C j) (hjc : ∀ y : F, j (M₀.j y) = M.j (ι y)) (W : M.C.CurvePlace₂)
    (hW : M.C.IsRationalPointOver (k0 k k Ω) W) : ∃ h : M₀.C.F, B.IsUnif W (j h) := by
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
  exact ⟨M₀.j t, h2⟩

end PadicSections.G.Mv

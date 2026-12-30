import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace MorphismAddition

theorem quadratic_translation_ratio_mul {M Ω : Type} [AddCommGroup M] [Field Ω] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (A z w : M) :
    ((Q (z + w + A) : Ω) / Q (z + w)) * ((Q (0 + A) : Ω) / Q 0) =
      ((Q (z + A) : Ω) / Q z) * ((Q (w + A) : Ω) / Q w) := by
  have h := congrArg (fun x : Ωˣ => (x : Ω)) (hQ 0 A z w)
  simp only [Units.val_mul, zero_add] at h
  have n1 : (Q (z + w) : Ω) ≠ 0 := Units.ne_zero _
  have n2 : (Q 0 : Ω) ≠ 0 := Units.ne_zero _
  have n3 : (Q z : Ω) ≠ 0 := Units.ne_zero _
  have n4 : (Q w : Ω) ≠ 0 := Units.ne_zero _
  rw [zero_add, show z + w + A = A + z + w by abel, show z + A = A + z by abel, show w + A = A + w by abel]
  field_simp
  linear_combination h

theorem six {M Ω : Type} [AddCommGroup M] [Field Ω] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (A Bb E u u' u₀ u₀' : M) :
    (Q (u + u' + A + Bb) : Ω) * Q (u + E) * Q (u' + E) * Q (u₀ + u₀' + Bb) * Q (u₀ + A + E) *
        Q (u₀' + A + E) =
      (Q (u₀ + u₀' + A + Bb) : Ω) * Q (u₀ + E) * Q (u₀' + E) * Q (u + u' + Bb) * Q (u + A + E) *
        Q (u' + A + E) := by
  set f : M → Ω := fun z => (Q (z + A) : Ω) / Q z with hf
  have hq : ∀ z, (Q (z + A) : Ω) = f z * Q z := fun z => by
    simp only [hf]; field_simp [Units.ne_zero (Q z)]
  have hm : ∀ z w, f (z + w) * f 0 = f z * f w := fun z w => by
    have := quadratic_translation_ratio_mul hQ A z w
    simpa [hf] using this
  have f0 : f 0 ≠ 0 := by simp only [hf]; exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hsum : ∀ z w, f (z + w) = f z * f w / f 0 := fun z w => by
    rw [← hm]; field_simp
  rw [show u + u' + A + Bb = (u + u' + Bb) + A by abel, show u₀ + u₀' + A + Bb = (u₀ + u₀' + Bb) + A by abel,
    show u + A + E = (u + E) + A by abel, show u' + A + E = (u' + E) + A by abel,
    show u₀ + A + E = (u₀ + E) + A by abel, show u₀' + A + E = (u₀' + E) + A by abel]
  rw [hq (u + u' + Bb), hq (u₀ + u₀' + Bb), hq (u + E), hq (u' + E), hq (u₀ + E), hq (u₀' + E)]
  rw [hsum (u + u') Bb, hsum u u', hsum (u₀ + u₀') Bb, hsum u₀ u₀', hsum u E, hsum u' E, hsum u₀ E,
    hsum u₀' E]
  field_simp

theorem mor_add {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (hπ' : Mor k C T π') : Mor k C T (π + π') := by
  intro V z hz
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π' V)
  have e1 : π V = ZarhinThetaJacobians.cl T y := hy.symm
  have e2 : π' V = ZarhinThetaJacobians.cl T y' := hy'.symm
  have hl : z - (y + y') ∈ T.Λ := by
    have h1 : ZarhinThetaJacobians.cl T (y + y') = ZarhinThetaJacobians.cl T z := by
      rw [← hz]; show _ = π V + π' V; rw [e1, e2]; rfl
    have h2 := (QuotientAddGroup.eq).1 h1
    rwa [neg_add_eq_sub] at h2
  obtain ⟨m1, g1, r1⟩ := hπ V y e1
  obtain ⟨m2, g2, r2⟩ := hπ' V y' e2
  have ez : z = y + y' + (z - (y + y')) := by abel
  refine ⟨?_, ?_, ?_⟩
  · rw [ez]
    have hf := hT.o5d (y + y') (-(z - (y + y')))
    rw [sub_neg_eq_add] at hf
    refine hf.trans (sup_le ?_ ?_)
    · have hf2 := hT.o5d y (-y')
      rw [sub_neg_eq_add] at hf2
      refine hf2.trans (sup_le m1 ?_)
      have hf3 := hT.o5d 0 y'
      rw [zero_sub, hT.o5c 0 T.Λ.zero_mem] at hf3
      exact hf3.trans (sup_le bot_le m2)
    · have hf3 := hT.o5d 0 (z - (y + y'))
      rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, hT.o5c _ hl] at hf3
      exact hf3.trans (sup_le bot_le bot_le)
  · intro σ hσ
    show π (C.gp σ V) + π' (C.gp σ V) = _
    rw [g1 σ hσ, g2 σ hσ, ← QuotientAddGroup.mk_add]
    refine (QuotientAddGroup.eq).2 ?_
    rw [show -(σ • y + σ • y') + σ • z = σ • (z - (y + y')) by rw [smul_sub, smul_add]; abel]
    exact (hT.o4 σ).1 _ hl
  · intro s u rd rp hs hR
    show π (rp V) + π' (rp V) = _
    rw [r1 s u rd rp hs hR, r2 s u rd rp hs hR, ← QuotientAddGroup.mk_add]
    refine (QuotientAddGroup.eq).2 ?_
    rw [show -(T.red s y + T.red s y') + T.red s z = T.red s (z - (y + y')) by
      rw [map_sub, map_add]; abel]
    exact (hT.o8 s hs).1 _ hl

end MorphismAddition

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.ProEllExponent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateFirst
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.TameRelation
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.RootsOfConstants

noncomputable section

namespace PadicSections
namespace G

section
variable {C : Type} [Field C]

private theorem valuation_lt_one_iff_mem_and_inv_notMem₁₁ {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x ≠ 0 → x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff _).1 h.le, fun _ hi => ?_⟩
    have h1 := (A.valuation_le_one_iff _).2 hi
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).2 (by simpa using h)
    exact absurd h1 (not_le.2 h2)
  · rintro ⟨_, h⟩
    have h1 : ¬ A.valuation x⁻¹ ≤ 1 := fun h' => h hx ((A.valuation_le_one_iff _).1 h')
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).1 (not_le.1 h1)
    simpa using h2

private theorem mem_act_iff₃ (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (a : HE.Cl C) :
    a ∈ HE.act g u ↔ g.symm a ∈ u := by
  simp [HE.act, ValuationSubring.mem_comap]

private theorem act_valuation_lt_one_iff₂ (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (x : HE.Cl C) :
    (HE.act g u).valuation x < 1 ↔ u.valuation (g.symm x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₁₁, valuation_lt_one_iff_mem_and_inv_notMem₁₁, mem_act_iff₃, mem_act_iff₃, map_inv₀]
  simp

private theorem conj_apply_eq_apply_symm (g x : HE.GK C) (a : HE.Cl C) :
    (g * x * g⁻¹) a = g (x (g.symm a)) := rfl

private theorem inertAt_conj_act₃ {g x : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (h : HE.InertAt x u) : HE.InertAt (g * x * g⁻¹) (HE.act g u) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [mem_act_iff₃, conj_apply_eq_apply_symm, AlgEquiv.symm_apply_apply]
    exact h.1 _
  · rw [act_valuation_lt_one_iff₂]
    rw [mem_act_iff₃] at ha
    simpa [map_sub, conj_apply_eq_apply_symm] using h.2 _ ha

end

theorem inertialPairsOverBase_holds : InertialPairsOverBase := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hd hM th hc a hf ha
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hFD : FiniteDimensional K (D.Km m) := (hR.2.1.2.2.2.2.2.2.2.1 m).1
  have hH : IsOpen ((D.Km m).fixingSubgroup : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen _
  obtain ⟨-, ⟨hCC, h01, -, -, -⟩, -, hConj, -, -, hC3, -⟩ := hCo
  have := h01.isProfinite₂.1
  have := h01.isProfinite₂.2.1
  have := h01.isProfinite₂.2.2
  have hinf := hM ⊤ ⟨by simp, inferInstance⟩
  have hrange : (Set.range (HE.psiOf p l D e1 t m)).Infinite := hinf.mono (fun w hw => hw.1)
  refine hrange.mono ?_
  rintro _ ⟨⟨⟨s, ta, W⟩, hSyl, hSv⟩, rfl⟩
  obtain ⟨htaM, htaI, htaL, -⟩ := hSyl
  obtain ⟨x, hx1, hxI, hxC, -⟩ := hSv
  have hs : s ≠ ⊤ := by
    rintro rfl
    have h1 := InertiaFrobeniusRelation.top_one ta htaI
    apply hx1
    apply h01.one
    rw [hCC]
    show ((1 : HE.GK K), x) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m
    rw [← h1]; exact hxC
  have hfix : ∀ c ∈ HE.kSet (K := K) p, ta c = c := by
    intro c hc'
    have hdc := FrobeniusOnConstants.sub_mem_kSet₃ p (FrobeniusOnConstants.map_mem_kSet₂ p ta hc') hc'
    have hv := htaI.2 c (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p s hc')
    rw [FrobeniusOnConstants.val_lt_one_iff] at hv
    rcases hv with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p s (FrobeniusOnConstants.inv_mem_kSet p hdc)) h0
  have hGLa : ta ∈ HE.GLa l D m 0 := RootsOfConstants.mem_levelGroup_of_fix_constants hl hpl htaM hfix
  let g : (D.Km m).fixingSubgroup := ⟨ta, htaM⟩
  obtain ⟨x0, hpow, hx0C⟩ := hf.1 g
  have hx0C' : (ta, x0) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m := by
    have h' := hx0C; rw [hCC] at h'; exact h'
  obtain ⟨c1, y1, hy1, e1'⟩ := (hConj m 0 le_rfl ta hGLa x).1 hxC
  obtain ⟨c2, y2, hy2, e2⟩ := (hConj m 0 le_rfl ta hGLa x0).1 hx0C'
  obtain ⟨c, -, hcc⟩ := hC3 m 0 le_rfl ta hGLa (Or.inl ⟨htaL, ⟨hGLa, hfix⟩⟩) y1 hy1 y2 hy2
  have hconj : x0 = (c2 * c * c1⁻¹) * x * (c2 * c * c1⁻¹)⁻¹ := by
    rw [e2, hcc, e1']; group
  have hpro : ∀ N : Subgroup (HE.RatFuncZModGaloisGroup p), IsOpen (N : Set (HE.RatFuncZModGaloisGroup p)) →
      ∃ e : ℕ, th g ^ (l ^ e) ∈ N := by
    intro N hN
    let N' : Subgroup (HE.GK K) := (N.comap th).map (D.Km m).fixingSubgroup.subtype
    have hN0 : IsOpen ((N.comap th : Subgroup _) : Set (D.Km m).fixingSubgroup) := hN.preimage hc
    have hN' : IsOpen (N' : Set (HE.GK K)) := by
      show IsOpen (((N.comap th).map (D.Km m).fixingSubgroup.subtype : Subgroup _) : Set (HE.GK K))
      rw [Subgroup.coe_map, Subgroup.coe_subtype]
      exact hH.isOpenMap_subtype_val _ hN0
    obtain ⟨e, he⟩ := htaL N' hN'
    obtain ⟨h', hh', hh'e⟩ := Subgroup.mem_map.1 he
    have hge : h' = g ^ (l ^ e) := Subtype.ext (by simpa using hh'e)
    refine ⟨e, ?_⟩
    rw [← map_pow, ← hge]; exact hh'
  have hx0 : x0 = th g := ProEllFixedByProfinitePower.powFix l hl (th g) x0 a ha hpro hpow
  refine ⟨s, HE.act (c2 * c * c1⁻¹) W, hs, ?_, g, htaI, htaL, ?_, ?_⟩
  · rw [HE.below_act₂]; rfl
  · rw [← hx0, hconj]
    intro h
    apply hx1
    have hxx : x = (c2 * c * c1⁻¹)⁻¹ * ((c2 * c * c1⁻¹) * x * (c2 * c * c1⁻¹)⁻¹) * (c2 * c * c1⁻¹) := by
      group
    rw [hxx, h]; group
  · rw [← hx0, hconj]
    exact inertAt_conj_act₃ hxI

end G
end PadicSections

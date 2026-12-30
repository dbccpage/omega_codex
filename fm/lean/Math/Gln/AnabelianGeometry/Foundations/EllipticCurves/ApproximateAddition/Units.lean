import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace UnitOfReduction
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem unit_of_red (M : GaussModel b F) (i : Fin M.n) (D : M.V i) (hD : M.R i D ≠ 0) : ∃ E : M.V i, D * E = 1 := by
  have := (M.rd i).2.1
  have hu : IsUnit D := isUnit_of_map_unit (M.R i) D (isUnit_iff_ne_zero.2 hD)
  exact hu.exists_right_inv
theorem norm_one_of {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x ≤ 1) (h2 : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have : x * y < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hx h2) hlt
  linarith
theorem pkg (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) (M : GaussModel b F) (c : b.O) (i : Fin M.n) (xA yA xB xS yS D Nm : M.V i) (s : M.Fb i)
    (hD : M.R i D ≠ 0) (hs : M.R i Nm = s * M.R i D)
    (h3 : M.R i xS = s ^ 2 + (1 + algebraMap κ _ (b.r c)) - M.R i xA - M.R i xB)
    (h4 : M.R i yS = -(s * (M.R i xS - M.R i xA) + M.R i yA)) :
    ∃ δ₀ < (1 : ℝ), ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ∃ vD vN vL vxA vyA vxB vxS vyS : b.O,
      ArtinSchreierPicard.Val Q (D : F) vD ∧ ArtinSchreierPicard.Val Q (Nm : F) vN ∧ ArtinSchreierPicard.Val Q (xA : F) vxA ∧ ArtinSchreierPicard.Val Q (yA : F) vyA ∧
      ArtinSchreierPicard.Val Q (xB : F) vxB ∧ ArtinSchreierPicard.Val Q (xS : F) vxS ∧ ArtinSchreierPicard.Val Q (yS : F) vyS ∧ ‖b.j vD‖ = 1 ∧
      (vL : Ω) * vD = vN ∧ ‖b.j ((vxS : Ω) - ((vL : Ω) ^ 2 + (1 + (c : Ω)) - vxA - vxB))‖ ≤ δ₀ ∧
      ‖b.j ((vyS : Ω) + ((vL : Ω) * (vxS - vxA) + vyA))‖ ≤ δ₀ := by
  obtain ⟨E, hE⟩ := unit_of_red M i D hD
  obtain ⟨A, hAd⟩ : ∃ A : M.V i, A = ⟨algebraMap Ω F c, ReductionOfConstants.const_mem M i c⟩ := ⟨_, rfl⟩
  have hA : M.R i A = algebraMap κ _ (b.r c) := by rw [hAd]; exact ReductionOfConstants.red_const M i c
  obtain ⟨L, hLd⟩ : ∃ L : M.V i, L = Nm * E := ⟨_, rfl⟩
  have hL : M.R i L = s := by
    have hE' : M.R i D * M.R i E = 1 := by rw [← map_mul, hE, map_one]
    rw [hLd, map_mul, hs, mul_assoc, hE', mul_one]
  have r1 : M.red i ((xS - (L ^ 2 + (1 + A) - xA - xB) : M.V i) : F) = 0 := by
    rw [ReductionOfConstants.red_coe]; simp only [map_sub, map_add, map_pow, map_one, hA, hL, h3]; ring
  have r2 : M.red i ((yS + (L * (xS - xA) + yA) : M.V i) : F) = 0 := by
    rw [ReductionOfConstants.red_coe]; simp only [map_sub, map_add, map_mul, hL, h4]; ring
  obtain ⟨δ1, hδ1, s1⟩ := hsm _ _ _ _ b M i _ (xS - (L ^ 2 + (1 + A) - xA - xB)).2 r1
  obtain ⟨δ2, hδ2, s2⟩ := hsm _ _ _ _ b M i _ (yS + (L * (xS - xA) + yA)).2 r2
  refine ⟨max δ1 δ2, max_lt hδ1 hδ2, ?_⟩
  have ev : ∀ z : M.V i, ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ → ∃ c : b.O, ArtinSchreierPicard.Val Q (z : F) c.1 ∧ ArtinSchreierPicard.Val W (M.red i z) (b.r c) :=
    fun z => hev _ _ _ _ b M i (z : F) z.2
  filter_upwards [s1, s2, ev D, ev Nm, ev L, ev E, ev xA, ev yA, ev xB, ev xS, ev yS] with W t1 t2 tD tN tL tE txA tyA txB txS tyS Q hQ
  obtain ⟨vD, wD, -⟩ := tD Q hQ
  obtain ⟨vN, wN, -⟩ := tN Q hQ
  obtain ⟨vL, wL, -⟩ := tL Q hQ
  obtain ⟨vE, wE, -⟩ := tE Q hQ
  obtain ⟨vxA, wxA, -⟩ := txA Q hQ
  obtain ⟨vyA, wyA, -⟩ := tyA Q hQ
  obtain ⟨vxB, wxB, -⟩ := txB Q hQ
  obtain ⟨vxS, wxS, -⟩ := txS Q hQ
  obtain ⟨vyS, wyS, -⟩ := tyS Q hQ
  obtain ⟨g1, wg1, ng1⟩ := t1 Q hQ
  obtain ⟨g2, wg2, ng2⟩ := t2 Q hQ
  refine ⟨vD, vN, vL, vxA, vyA, vxB, vxS, vyS, wD, wN, wxA, wyA, wxB, wxS, wyS, ?_, ?_, ?_, ?_⟩
  · have v1 := APEv.val_mul wD wE
    have e : (D : F) * E = 1 := by rw [show (D : F) * E = ((D * E : M.V i) : F) from rfl, hE]; rfl
    rw [e] at v1
    have h1 := APEv.val_unique v1 (ReductionOfConstants.val_one Q)
    refine norm_one_of (norm_nonneg _) (norm_nonneg _) (ReductionOfConstants.j_le vD) (ReductionOfConstants.j_le vE) ?_
    rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  · have v1 := APEv.val_mul wL wD
    have e : (L : F) * D = Nm := by
      rw [show (L : F) * D = ((L * D : M.V i) : F) from rfl, hLd, mul_assoc, mul_comm E D, hE, mul_one]
    rw [e] at v1
    exact APEv.val_unique v1 wN
  · have v : ArtinSchreierPicard.Val Q ((xS - (L ^ 2 + (1 + A) - xA - xB) : M.V i) : F)
        ((vxS : Ω) - ((vL : Ω) ^ 2 + (1 + (c : Ω)) - vxA - vxB)) := by
      have wA : ArtinSchreierPicard.Val Q (A : F) (c : Ω) := by rw [hAd]; exact APEv.val_const Q (c : Ω)
      exact APEv.val_sub wxS (APEv.val_sub (APEv.val_sub (APEv.val_add (ReductionOfConstants.val_pow wL 2)
        (APEv.val_add (ReductionOfConstants.val_one Q) wA)) wxA) wxB)
    rw [← APEv.val_unique wg1 v]
    exact ng1.trans (le_max_left _ _)
  · have v : ArtinSchreierPicard.Val Q ((yS + (L * (xS - xA) + yA) : M.V i) : F)
        ((vyS : Ω) + ((vL : Ω) * (vxS - vxA) + vyA)) :=
      APEv.val_add wyS (APEv.val_add (APEv.val_mul wL (APEv.val_sub wxS wxA)) wyA)
    rw [← APEv.val_unique wg2 v]
    exact ng2.trans (le_max_right _ _)
end UnitOfReduction
theorem apd_of_discValues_of_uniformlySmall (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) : APd := by
  intro l _ Ω κ F _ _ _ _ b M c i uA uB xA yA xB yB xS yS hOk hA hB hS
  obtain ⟨hxA, hyA, nA, rfl⟩ := hA
  obtain ⟨hxB, hyB, nB, rfl⟩ := hB
  obtain ⟨hxS, hyS, hcS⟩ := hS
  obtain ⟨XA, rfl⟩ : ∃ X : M.V i, (X : F) = xA := ⟨⟨xA, hxA⟩, rfl⟩
  obtain ⟨YA, rfl⟩ : ∃ X : M.V i, (X : F) = yA := ⟨⟨yA, hyA⟩, rfl⟩
  obtain ⟨XB, rfl⟩ : ∃ X : M.V i, (X : F) = xB := ⟨⟨xB, hxB⟩, rfl⟩
  obtain ⟨YB, rfl⟩ : ∃ X : M.V i, (X : F) = yB := ⟨⟨yB, hyB⟩, rfl⟩
  obtain ⟨XS, rfl⟩ : ∃ X : M.V i, (X : F) = xS := ⟨⟨xS, hxS⟩, rfl⟩
  obtain ⟨YS, rfl⟩ : ∃ X : M.V i, (X : F) = yS := ⟨⟨yS, hyS⟩, rfl⟩
  have EA := (APCl.eq_iff _ _ _).1 nA.1
  have EB := (APCl.eq_iff _ _ _).1 nB.1
  have rxA := ReductionOfConstants.red_coe M i XA
  have ryA := ReductionOfConstants.red_coe M i YA
  have rxB := ReductionOfConstants.red_coe M i XB
  have ryB := ReductionOfConstants.red_coe M i YB
  have rxS := ReductionOfConstants.red_coe M i XS
  have ryS := ReductionOfConstants.red_coe M i YS
  obtain ⟨A, hAd⟩ : ∃ A : M.V i, A = ⟨algebraMap Ω F c, ReductionOfConstants.const_mem M i c⟩ := ⟨_, rfl⟩
  have hA : M.R i A = algebraMap κ _ (b.r c) := by rw [hAd]; exact ReductionOfConstants.red_const M i c
  by_cases hyy : M.red i YA + M.red i YB = 0
  · have hx : M.red i XA ≠ M.red i XB := by
      intro hx
      have hneg : M.red i YA = (LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).negY (M.red i XB) (M.red i YB) := by
        rw [APCl.negY_eq]; linear_combination hyy
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg] at hcS
      obtain ⟨_, e⟩ := hcS
      cases e
    obtain ⟨hsl, hnd⟩ := APCl.slope_chord (a := algebraMap κ (M.Fb i) (b.r c)) (y₁ := M.red i YA) (y₂ := M.red i YB) hx
    rw [WeierstrassCurve.Affine.Point.add_some hnd] at hcS
    obtain ⟨_, e⟩ := hcS
    obtain ⟨e3, e4⟩ := WeierstrassCurve.Affine.Point.some.inj e
    have h4 : M.R i YS = -((LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) * (M.R i XS - M.R i XA) + M.R i YA) := by
      rw [← rxS, ← ryS, ← rxA, ← ryA, ← e4, APCl.addY_eq, e3]
    have h3 : M.R i XS = (LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) ^ 2 + (1 + algebraMap κ _ (b.r c)) - M.R i XA - M.R i XB := by
      rw [← rxS, ← rxA, ← rxB, ← e3, APCl.addX_eq]
    have hD : M.R i (XB - XA) ≠ 0 := by rw [map_sub, ← rxA, ← rxB]; exact sub_ne_zero.2 (Ne.symm hx)
    have hs : M.R i (YB - YA) = (LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) * M.R i (XB - XA) := by
      rw [map_sub, map_sub, ← rxA, ← rxB, ← ryA, ← ryB]; exact hsl.symm
    obtain ⟨δ₀, hδ₀, hP⟩ := UnitOfReduction.pkg hev hsm M c i XA YA XB XS YS (XB - XA) (YB - YA) _ hD hs h3 h4
    refine ⟨δ₀, hδ₀, fun δ hδ hδ1 => ?_⟩
    filter_upwards [hP] with W hW Q hQ p q hp hq
    obtain ⟨vD, vN, vL, vxA, vyA, vxB, vxS, vyS, wD, wN, wxA, wyA, wxB, wxS, wyS, nD, hLN, b1, b2⟩ := hW Q hQ
    obtain ⟨c1, c1', x1, y1, u1, u1', co1, d1, d1'⟩ := hp
    obtain ⟨c2, c2', x2, y2, u2, u2', co2, d2, d2'⟩ := hq
    rw [APEv.val_unique u1 wxA] at d1
    rw [APEv.val_unique u1' wyA] at d1'
    rw [APEv.val_unique u2 wxB] at d2
    have hvD : (vD : Ω) = vxB - vxA := APEv.val_unique wD (APEv.val_sub wxB wxA)
    have hvN : (vN : Ω) = c2' - vyA := APEv.val_unique wN (APEv.val_sub u2' wyA)
    have hu : ‖b.j vxB - b.j vxA‖ = 1 := by rw [← map_sub, ← hvD]; exact nD
    have hL : b.j vL * (b.j vxB - b.j vxA) = b.j c2' - b.j vyA := by
      rw [← map_sub, ← map_sub, ← hvD, ← hvN, ← map_mul, hLN]
    have e3' : ‖b.j vxS - ((b.j vL) ^ 2 + (1 + b.j c) - b.j vxA - b.j vxB)‖ ≤ δ := by
      have := b1.trans hδ; simpa only [map_sub, map_add, map_pow, map_one] using this
    have e4' : ‖b.j vyS + (b.j vL * (b.j vxS - b.j vxA) + b.j vyA)‖ ≤ δ := by
      have := b2.trans hδ; simpa only [map_sub, map_add, map_mul] using this
    obtain ⟨x3, y3, co3, n3, n3'⟩ := APCl.core_chord (K := ℂ_[l]) hδ1 co1 co2 (ReductionOfConstants.j_le vL) (ReductionOfConstants.j_le vxA)
      (ReductionOfConstants.j_le vxS) d1 d2 d1' d2' hu hL e3' e4'
    exact ⟨vxS, vyS, x3, y3, wxS, wyS, co3, n3, n3'⟩
  · obtain ⟨hsl, hnd⟩ := APCl.slope_sym EA EB hyy
    rw [WeierstrassCurve.Affine.Point.add_some hnd] at hcS
    obtain ⟨_, e⟩ := hcS
    obtain ⟨e3, e4⟩ := WeierstrassCurve.Affine.Point.some.inj e
    have h4 : M.R i YS = -((LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) * (M.R i XS - M.R i XA) + M.R i YA) := by
      rw [← rxS, ← ryS, ← rxA, ← ryA, ← e4, APCl.addY_eq, e3]
    have h3 : M.R i XS = (LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) ^ 2 + (1 + algebraMap κ _ (b.r c)) - M.R i XA - M.R i XB := by
      rw [← rxS, ← rxA, ← rxB, ← e3, APCl.addX_eq]
    have hD : M.R i (YA + YB) ≠ 0 := by rw [map_add, ← ryA, ← ryB]; exact hyy
    have hs : M.R i (XA ^ 2 + XA * XB + XB ^ 2 - (1 + A) * (XA + XB) + A) = (LegendreAffineCurve (algebraMap κ (M.Fb i) (b.r c))).slope (M.red i XA) (M.red i XB) (M.red i YA) (M.red i YB) * M.R i (YA + YB) := by
      simp only [map_add, map_sub, map_mul, map_pow, map_one, hA, ← rxA, ← rxB, ← ryA, ← ryB]
      linear_combination -hsl
    obtain ⟨δ₀, hδ₀, hP⟩ := UnitOfReduction.pkg hev hsm M c i XA YA XB XS YS (YA + YB) _ _ hD hs h3 h4
    refine ⟨δ₀, hδ₀, fun δ hδ hδ1 => ?_⟩
    filter_upwards [hP] with W hW Q hQ p q hp hq
    obtain ⟨vD, vN, vL, vxA, vyA, vxB, vxS, vyS, wD, wN, wxA, wyA, wxB, wxS, wyS, nD, hLN, b1, b2⟩ := hW Q hQ
    obtain ⟨c1, c1', x1, y1, u1, u1', co1, d1, d1'⟩ := hp
    obtain ⟨c2, c2', x2, y2, u2, u2', co2, d2, d2'⟩ := hq
    rw [APEv.val_unique u1 wxA] at d1
    rw [APEv.val_unique u1' wyA] at d1'
    rw [APEv.val_unique u2 wxB] at d2
    have wA : ArtinSchreierPicard.Val Q (A : F) (c : Ω) := by rw [hAd]; exact APEv.val_const Q (c : Ω)
    have hvD : (vD : Ω) = vyA + c2' := APEv.val_unique wD (APEv.val_add wyA u2')
    have hvN : (vN : Ω) = (vxA : Ω) ^ 2 + vxA * vxB + (vxB : Ω) ^ 2 - (1 + (c : Ω)) * (vxA + vxB) + c :=
      APEv.val_unique wN (APEv.val_add (APEv.val_sub (APEv.val_add (APEv.val_add (ReductionOfConstants.val_pow wxA 2)
        (APEv.val_mul wxA wxB)) (ReductionOfConstants.val_pow wxB 2)) (APEv.val_mul (APEv.val_add (ReductionOfConstants.val_one Q) wA)
        (APEv.val_add wxA wxB))) wA)
    have hu : ‖b.j vyA + b.j c2'‖ = 1 := by rw [← map_add, ← hvD]; exact nD
    have hL : b.j vL * (b.j vyA + b.j c2') = APCl.N (b.j c) (b.j vxA) (b.j vxB) := by
      rw [← map_add, ← hvD, ← map_mul, hLN, hvN]
      simp only [APCl.N, map_sub, map_add, map_mul, map_pow, map_one]
    have e3' : ‖b.j vxS - ((b.j vL) ^ 2 + (1 + b.j c) - b.j vxA - b.j vxB)‖ ≤ δ := by
      have := b1.trans hδ; simpa only [map_sub, map_add, map_pow, map_one] using this
    have e4' : ‖b.j vyS + (b.j vL * (b.j vxS - b.j vxA) + b.j vyA)‖ ≤ δ := by
      have := b2.trans hδ; simpa only [map_sub, map_add, map_mul] using this
    obtain ⟨x3, y3, co3, n3, n3'⟩ := APCl.core_sym (K := ℂ_[l]) hδ1 co1 co2 (ReductionOfConstants.j_le c) (ReductionOfConstants.j_le vL) (ReductionOfConstants.j_le vxA)
      (ReductionOfConstants.j_le vxB) (ReductionOfConstants.j_le vxS) d1 d2 d1' d2' hu hL e3' e4'
    exact ⟨vxS, vyS, x3, y3, wxS, wyS, co3, n3, n3'⟩
end PadicSections.G.LocalCurveModels

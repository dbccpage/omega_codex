import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.PointOnDiscs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.ChordReduction
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.FiniteSums
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FinitePointsReduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)

theorem U7_of (hM1 : M1) (hM2 : M2) (hM3 : M3) (hAx : AxLemma₄) (hN1 : N1) (hL1 : L1) : U7 := by
  intro l _ Ω κ F _ _ _ _ b M k₀ τ a ε v Xs hAc hXs hMp
  by_cases hGd : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w
  swap
  · refine ⟨k₀, fun k ρ f r r' R _ P E S S' X x y e J J' _ _ _ _ _ => absurd ?_ hGd⟩
    intro w hw
    obtain ⟨j, rfl⟩ := (X.pl.2.2.2.1 w).1 hw
    exact (X.pl.2.2.2.2 j).1
  by_cases hS : IsSupersingularParameter l ε a
  swap
  · exact ⟨k₀, fun k ρ f r r' R _ P E S S' X x y e J J' _ _ _ _ _ => absurd E.ok.2.1 hS⟩
  by_cases hTe : ∃ c0 : b.O, b.r c0 = a ∧ b.j c0 ^ l ^ 2 = b.j c0
  swap
  · refine ⟨k₀, fun k ρ f r r' R _ P E S S' X x y e J J' _ _ _ _ _ => absurd ?_ hTe⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_integral_lift_la_pow_eq_self E
    exact ⟨c, hc2, by rw [hc1]; exact hc3⟩
  obtain ⟨c0, hc0r, hc0l⟩ := hTe
  obtain ⟨xc, yc, hcn, hxc, hyc, hU⟩ := existsConstantPointRegularLifts_holds hM1 hM3 l Ω κ F b M a ε v Xs hS hXs hMp hGd
  choose xs hxsV ys hysV hrest using hU
  obtain ⟨x0, hx0, y0, hy0, hMb⟩ := hMp
  haveI hΩ : IsAlgClosed Ω := LtL_algClosed b
  have hrd : ∀ d : b.O, ‖b.j d‖ < 1 → b.r d = 0 := fun d hd => by
    by_contra h
    haveI : IsLocalHom b.r := b.ok.1.2.2
    have hu : IsUnit d := isUnit_of_map_unit b.r d (Ne.isUnit h)
    obtain ⟨d', hd'⟩ := hu.exists_right_inv
    have h1 : ‖b.j d‖ * ‖b.j d'‖ = 1 := by
      have e : (d : Ω) * d' = 1 := by simpa using congrArg Subtype.val hd'
      rw [← norm_mul, ← map_mul, e, map_one, norm_one]
    have h2 : ‖b.j d'‖ ≤ 1 := (b.ok.2.2.1 d').1 d'.2
    nlinarith [norm_nonneg (b.j d), norm_nonneg (b.j d')]
  obtain ⟨cx, hcx⟩ := b.ok.2.1 xc
  have hfO : (cx : Ω) * ((cx : Ω) - 1) * ((cx : Ω) - c0) ∈ b.O :=
    mul_mem (mul_mem cx.2 (sub_mem cx.2 (one_mem _))) (sub_mem cx.2 c0.2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((cx : Ω) * ((cx : Ω) - 1) * ((cx : Ω) - c0)) (by norm_num : 0 < 2)
  have htO : t ∈ b.O := by
    have h1 : ‖b.j t‖ ^ 2 ≤ 1 := by rw [← norm_pow, ← map_pow, ht]; exact (b.ok.2.2.1 _).1 hfO
    exact (b.ok.2.2.1 t).2 (by nlinarith [norm_nonneg (b.j t)])
  have hrt : b.r ⟨t, htO⟩ ^ 2 = yc ^ 2 := by
    have e : (⟨t, htO⟩ : b.O) ^ 2 = cx * (cx - 1) * (cx - c0) := Subtype.ext (by simpa using ht)
    rw [← map_pow, e, map_mul, map_mul, map_sub, map_sub, map_one, hcx, hc0r]
    exact (((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a xc yc).1 hcn).1).symm
  obtain ⟨cy, hcy, hcy2⟩ : ∃ cy : b.O, b.r cy = yc ∧ (cy : Ω) ^ 2 = cx * (cx - 1) * (cx - c0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrt with h | h
    · exact ⟨⟨t, htO⟩, h, ht⟩
    · exact ⟨-⟨t, htO⟩, by rw [map_neg, h, neg_neg], by push_cast; rw [neg_sq]; exact ht⟩
  let z : Option (Fin M.n) × Fin 2 → F := fun p => match p with
    | (none, 0) => x0 | (none, 1) => y0 | (some i, 0) => xs i | (some i, 1) => ys i
  obtain ⟨k₂, hk₂⟩ := exists_field_forall_of_eventually (ι := Option (Fin M.n) × Fin 2) (fun p σ => (τ σ).σ (z p) = z p) fun p => hAc.smooth₅ (z p)
  obtain ⟨k₃, hk₃a, hk₃⟩ := Q.exists_finiteExtension_mem_of_isAlgebraic₂ k₂ ((b.ok.2.2.2 (b.j cx)).1 ⟨cx, rfl⟩)
  obtain ⟨k₁, hk₁a, hk₁⟩ := Q.exists_finiteExtension_mem_of_isAlgebraic₂ k₃ ((b.ok.2.2.2 (b.j cy)).1 ⟨cy, rfl⟩)
  refine ⟨k₁, fun k ρ f r r' R _ P E S S' X x y e J J' hk hSh hUp hXe hUc => ?_⟩
  have hk2 : k₂.1 ≤ k.1 := hk₃a.trans (hk₁a.trans hk)
  have hσ : ∀ σ, IsIsometryFixingField k σ → ∀ p, (τ σ).σ (z p) = z p := fun σ hσk => hk₂ k hk2 σ hσk
  have hcxk : b.j cx ∈ k.1 := hk (hk₁a hk₃)
  have hcyk : b.j cy ∈ k.1 := hk hk₁
  have hla : (E.la : ℂ_[l]) = b.j c0 := by
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_integral_lift_la_pow_eq_self E
    rw [← hc1]
    exact frobeniusSqFixedLiftUnique_holds l Ω κ b c c0 (hc2.trans hc0r.symm) (by rw [hc1]; exact hc3) hc0l
  obtain ⟨p0, hp0x, hp0y, hp0A1, hp0A2, hp0R1, hp0R2, hp0c, hp0U, hp0e⟩ := UnitPerturbationResidue.u7b hM2 hAx hN1 X v Xs x0 y0 hx0 hy0
    (fun σ h => ⟨hσ σ h (none, 0), hσ σ h (none, 1)⟩) hMb hSh hXe
  have hxt : ∀ j, S'.C.co x j 0 ∈ k.1 := fun j => ((hSh.2.2.2.2.2 j).1 0).1
  obtain ⟨p1, hB1, hB2, hUB, hR1, hR2, hc1, hU1, he1, ⟨w, hw1, hwn⟩, hcl, hpt, hNr⟩ :=
    GluedPointEvaluation.u7a hAx hN1 hL1 (E := E) (S' := S') X v Xs hcn xs ys (fun i => ⟨hxsV i, hysV i, hrest i⟩)
      (fun σ h i => ⟨hσ σ h (some i, 0), hσ σ h (some i, 1)⟩) cx hcx hcxk hxt hXe
  obtain ⟨hch1, hch2⟩ := ChordReduction.u7c hAx E X v x0 y0 xs ys hcn cx cy (fun i => (hMb i).1)
    (fun i => ⟨hxsV i, hysV i, (hrest i).1, (hrest i).2.1⟩)
    (fun σ h => ⟨hσ σ h (none, 0), hσ σ h (none, 1), fun i => ⟨hσ σ h (some i, 0), hσ σ h (some i, 1)⟩⟩)
    ⟨hcx, hcy⟩ ⟨hcxk, hcyk⟩ p0 p1 w ⟨hp0x, hp0y⟩ hcl ⟨hw1, hwn⟩
  have hs1n : ‖b.j cx‖ ≤ 1 := (b.ok.2.2.1 cx).1 cx.2
  have hs2n : ‖b.j cy‖ = 1 := by
    refine le_antisymm ((b.ok.2.2.1 cy).1 cy.2) (not_lt.1 fun h => hyc ?_)
    rw [← hcy]; exact hrd cy h
  have hs2 : b.j cy ≠ 0 := fun h => by rw [h, norm_zero] at hs2n; exact zero_ne_one hs2n
  have hcurve : S.C.c (b.j cy) ^ 2 = S.C.c (b.j cx) * (S.C.c (b.j cx) - 1) * (S.C.c (b.j cx) - S.C.c E.la.1) := by
    have h := congrArg (fun q => S.C.c (b.j q)) hcy2
    simp only [map_pow, map_mul, map_sub, map_one] at h
    rw [hla]; exact h
  have hRc : ∀ s ∈ k.1, ‖s‖ ≤ 1 → S.CoverSeriesCondition (S.C.c s) := fun s hs hn => ⟨by rw [boundedLaurentRing_norm_const]; exact hn, fun j n => by
    rw [S.C.cs]; split_ifs
    · exact hs
    · exact zero_mem _⟩
  have hUc2 : Un ⊤ (S.C.c (b.j cy)) := ⟨S.C.c (b.j cy)⁻¹, Subring.mem_top _,
    by rw [← map_mul, mul_inv_cancel₀ hs2, map_one], by rw [boundedLaurentRing_norm_const, norm_inv, hs2n, inv_one]⟩
  have hUe2 : ∀ j, e j = 0 → Un S.C.B (S.C.c (b.j cx) - S.C.c (S'.C.co x j 0)) := by
    intro j hj
    obtain ⟨c, hc1', hcX⟩ := hXe j hj
    set s := S'.C.co x j 0 with hsdef
    have hsn : ‖s‖ ≤ 1 := (CoefficientGluing₂.norm_coeff_le_norm S'.C.toLr x j 0).trans hSh.2.2.1
    have h1 : ‖b.j cx - s‖ = 1 := by
      refine le_antisymm (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs1n (by rw [norm_neg]; exact hsn))) (not_lt.1 fun hlt => hxc ?_)
      have hlt2 : ‖b.j ((cx : Ω) - (c : Ω))‖ < 1 := by
        rw [map_sub]
        have e : b.j cx - b.j c = (b.j cx - s) + (s - b.j c) := by ring
        rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt hc1')
      have e2 : ((cx - c : b.O) : Ω) = (cx : Ω) - c := rfl
      have h := hrd (cx - c) (by rw [e2]; exact hlt2)
      rw [map_sub, sub_eq_zero, hcx] at h
      rw [h]; exact hcX
    have h0 : b.j cx - s ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨S.C.c (b.j cx - s)⁻¹, GluedPointEvaluation.cover_const_mem_B₂ S _, ?_, by rw [boundedLaurentRing_norm_const, norm_inv, h1, inv_one]⟩
    rw [← map_sub, ← map_mul, mul_inv_cancel₀ h0, map_one]
  set q : Fin M.n → Fin (r + 1) → ℂ_[l] → Pt E.la.1 := fun i j z => if (X.w j).1 = i then GluedPointEvaluation.pointOfSeriesPair E S p1 j z else 0 with hq
  have hNr' : ∀ i, LiftsPointOnDiscs X E i (v i + ct a (-(Point.some xc yc hcn))) (q i) ρ := by
    intro i
    have e : (ct a (-(Point.some xc yc hcn : Pt a)) : PtL a (M.Fb i)) = -ct a (Point.some xc yc hcn) := by
      have h := IntegralElementValues.constPoint_zsmul (L := M.Fb i) (-1) (Point.some xc yc hcn : Pt a)
      simpa using h
    rw [e, ← sub_eq_add_neg]
    exact hNr i
  have hRd : IsReadOnPointsBy E S (∑ i, q i) (∑ i, J i) := GluedLiftFiniteSums.u7d_sum Finset.univ q J fun i _ => hUc i _ _ _ (hNr' i)
  have hCo : ∀ j z, ‖z‖ < 1 → HasAffineCoordinates₂ ((∑ i, q i) j z) (S.C.ev p1.1 j z) (S.C.ev p1.2 j z) := by
    intro j z hz
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (X.w j).1]
    · simp only [hq, if_pos rfl]; exact hpt j z hz
    · intro i _ hi; simp only [hq]; rw [if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Tm.mk x y e ![p0, p1, (S.C.c (b.j cx), S.C.c (b.j cy))] ((p1.2 - S.C.c (b.j cy)) * w)
      ⟨hSh, hp0A1, hp0A2, hB1, hUB, hB2, RingHom.mem_range.2 ⟨_, rfl⟩, RingHom.mem_range.2 ⟨_, rfl⟩⟩ ?_ ?_,
      hUp, ∑ i, q i, hRd, hCo⟩
  · intro i
    fin_cases i
    · exact ⟨hp0R1, hp0R2, hp0c, hp0U, fun j hj => by simpa using hp0e j hj⟩
    · exact ⟨hR1, hR2, hc1, hU1, fun j hj => by simpa using he1 j hj⟩
    · exact ⟨hRc _ hcxk hs1n, hRc _ hcyk hs2n.le, hcurve, hUc2, fun j hj => by simpa using hUe2 j hj⟩
  · refine ⟨⟨w, Subring.mem_top _, hw1, hwn⟩, ?_, hch1, hch2⟩
    show (p1.2 - S.C.c (b.j cy)) * w * (p1.1 - S.C.c (b.j cx)) = p1.2 - S.C.c (b.j cy)
    calc (p1.2 - S.C.c (b.j cy)) * w * (p1.1 - S.C.c (b.j cx)) = (p1.2 - S.C.c (b.j cy)) * ((p1.1 - S.C.c (b.j cx)) * w) := by ring
      _ = p1.2 - S.C.c (b.j cy) := by rw [hw1, mul_one]

theorem U7_holds (hM1 : M1) (hM2 : M2) (hM3 : M3) (hAx : AxLemma₄) (hN1 : N1) (hL1 : L1) : U7 := U7_of hM1 hM2 hM3 hAx hN1 hL1
end PadicSections.G.LocalCurveModels

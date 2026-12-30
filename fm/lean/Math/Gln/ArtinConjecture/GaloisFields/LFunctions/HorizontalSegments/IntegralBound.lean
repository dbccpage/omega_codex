import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.MajorantIntegral
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq)
open ArtinGaloisProofs.LoneResidue (Sm)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def θc (c : Consts) : ℝ := 1 / (4 * ((c.R : ℝ) + 1))

lemma θc_pos (c : Consts) : 0 < θc c := by unfold θc; positivity
lemma θc_lt (c : Consts) : θc c < 1 := by
  unfold θc; rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ c.R := Nat.cast_nonneg _; linarith
lemma θc_R (c : Consts) : θc c * c.R ≤ 1 / 4 := by
  unfold θc
  have : (0 : ℝ) ≤ c.R := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

section
variable {M : Set B.Form} {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma card_fr (hAx : W.Ax c) (hD : Dat W c i M Φ b π S q) : Fintype.card (Fr mt) ≤ c.R := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_fin]
  refine le_trans ?_ hD.2.2.2.1
  calc m = ∑ _a : Fin m, 1 := by simp
    _ ≤ ∑ a, B.rank (π a) := Finset.sum_le_sum fun a _ => (hAx.a4.rank (π a)).1

lemma b_nonneg (hΦ : ArtinGalois.ContourShiftClaims.IsSymmetricBoundedOnStrip W c i Φ b) : 0 ≤ b :=
  (norm_nonneg _).trans (hΦ.2.1 [] (by simp [Strip]) (by simp [rkL]))

end


section mb
variable {M : Set B.Form} {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

set_option maxHeartbeats 800000 in
theorem main_bound (hAx : W.Ax c) (hnu : ArtinGalois.MeanValueSeriesProperties.ComplexMeasureProperties) (hk : SymmetricJointContinuity) (hs : Sm W c i) {Q : ℝ} (g : Gd W c i Q)
    (hb2 : 2 * dl W i ≤ W.ι i)
    (heps : ∀ π π' z, Couple W c i π π' z → 1 ≤ Q * (-z.re)) (hres : ∀ π, W.Pool c i π → 1 ≤ Q * W.Res π)
    {Ω : ℝ} (hΩ : ∀ π, W.Pool c i π → ∀ s : ℂ, W.ι i ≤ s.re → s.re ≤ 2 * W.ι i → |s.im| ≤ 3 * W.H c i →
      ‖W.ω i π s‖ ≤ Ω)
    (hD : Dat W c i M Φ b π S q) :
    IntegrableOn (HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q) (Box' W c i π q) ∧
      ∫ t in Box' W c i π q, ‖HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t‖ ≤
        b * (Ω * (8 * W.H c i * Real.exp (-(W.H c i) ^ 2 / 4)) *
          (Q ^ (9 * c.R) * Q ^ (16 * (c.R * c.R)) * (2 * Q ^ 12) ^ c.R)) *
          (1 + 9 * c.R * 3 ^ c.R) * (2 * ((6 + 52 / θc c) * W.H c i) ^ c.R) := by
  have hD' := hD
  obtain ⟨hM, hΦ, hpool, hR, hP, hqS, hq⟩ := hD'
  obtain ⟨β', z, hc, hβ', pβ, pβ', hne, z2, z1, u1, u2⟩ := partner g hM hq
  have P : MovedFormPartner W c i Q (π q.1) β' z := ⟨pβ, pβ', hne, z2, z1, u1, u2, heps _ _ _ hc⟩
  set θ := θc c with hθ
  have h0 : 0 < θ := θc_pos c
  have h1 : θ < 1 := θc_lt c
  have hθR : θ * c.R ≤ 1 / 4 := θc_R c
  have hN : Fintype.card (Fr mt) ≤ c.R := card_fr hAx hD
  have hn : Fintype.card (OtherUnmatchedIndex q) ≤ c.R := (Fintype.card_subtype_le _).trans hN
  have hθn2 : θ * (Fintype.card (OtherUnmatchedIndex q) : ℝ) ≤ 1 / 2 := by
    have : (Fintype.card (OtherUnmatchedIndex q) : ℝ) ≤ c.R := by exact_mod_cast hn
    nlinarith
  have hθn : θ * (Fintype.card (OtherUnmatchedIndex q) : ℝ) < 1 := by linarith
  have b0 : 0 ≤ b := b_nonneg hΦ
  have Q1 := g.Q1
  have Q0 := g.Q0
  have H1 := g.H1
  have e0 := g.e0
  have eb := g.eb
  have ba := g.ba
  have a1 := g.a1
  rw [← dl_eq_bb] at eb ba
  have hd0 : 0 ≤ dl W i := by linarith
  have hle : W.ι i ≤ W.ι i + dl W i := by linarith
  set E := 8 * W.H c i * Real.exp (-(W.H c i) ^ 2 / 4) with hE
  have E0 : 0 ≤ E := by positivity
  have Ω0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩ _ pβ ((W.ι i : ℝ) : ℂ) (by simp) (by simp; linarith)
    (by simp; linarith))
  have hχ : ∀ x hh : ℝ, W.ι i ≤ x → x ≤ W.ι i + dl W i → |hh| = 3 * W.H c i →
      ‖W.χ c i ((x : ℂ) + (hh : ℂ) * I)‖ ≤ E := by
    intro x hh hx1 hx2 hh3
    refine ((hnu B c W hAx i).2.2.1 ((x : ℂ) + (hh : ℂ) * I) ?_).2.2 ?_
    · simp; rw [abs_le]; constructor <;> linarith
    · simp; rw [hh3]; linarith
  set N := Fintype.card (Fr mt)
  set n := Fintype.card (OtherUnmatchedIndex q)
  set C := b * (Ω * E) * (Q ^ 9) ^ N * ((Q ^ 16) ^ (N * N) * (2 * Q ^ 12) ^ n) with hC
  have C0 : 0 ≤ C := by positivity
  have hF : ∀ hh : ℝ, |hh| = 3 * W.H c i → ∀ t ∈ Box' W c i π q, (∀ j : OtherUnmatchedIndex q, t j ≠ hh + z.im) →
      ∀ x ∈ Set.Icc (W.ι i) (W.ι i + dl W i), (∀ j : OtherUnmatchedIndex q, x ≠ rr W i S j + z.re ∧ x ≠ rr W i S j - z.re) →
      ‖gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + (hh : ℂ) * I)‖ ≤
        C * (∏ j : OtherUnmatchedIndex q, (1 + |x - (rr W i S j + z.re)| ^ (-θ) + |x - (rr W i S j - z.re)| ^ (-θ))) *
          ∏ j : OtherUnmatchedIndex q, (1 + |t j - (hh + z.im)| ^ (-(1 - θ))) := by
    intro hh hh3 t ht hte x hx hxc
    have hs1 : W.ι i ≤ ((x : ℂ) + (hh : ℂ) * I).re := by simp; exact hx.1
    have hs2 : ((x : ℂ) + (hh : ℂ) * I).re ≤ W.ι i + dl W i := by simp; exact hx.2
    have hs3 : |((x : ℂ) + (hh : ℂ) * I).im| ≤ 3 * W.H c i := by simp; rw [hh3]
    have G := norm_horizontal_integrand_le g P hβ' hD t ht ((x : ℂ) + (hh : ℂ) * I) hs1 hs2 hs3 (Co := Q ^ 16) (Cw := Q ^ 9)
      (one_le_pow₀ Q1) (one_le_pow₀ Q1)
      (fun a b' _ ha hb => norm_groupPairFactor_other_le_pow_sixteen g heps hD t ht a b' ha hb) (fun a ha => norm_weight_other_le_pow_nine g heps hres hD t ht a ha)
    have hFa := prod_factor_le_singular_prod (c := c) (π := π) h0 h1 Q1 β' z q t x hh fun j => ⟨(hxc j).1, (hxc j).2, hte j⟩
    have hw : ‖wt W c i (.inl (π q.1), (x : ℂ) + (hh : ℂ) * I)‖ ≤ Ω * E := by
      simp only [wt, norm_mul]
      exact mul_le_mul (hΩ _ pβ _ hs1 (by linarith) hs3) (hχ x hh hx.1 hx.2 hh3) (norm_nonneg _) Ω0
    have hFa0 : 0 ≤ ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a)
        (((x : ℂ) + (hh : ℂ) * I) - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) :=
      Finset.prod_nonneg fun a _ => by unfold MovedPairFactorBound; split_ifs <;> positivity
    refine G.trans ?_
    have hPA : 0 ≤ ∏ j : OtherUnmatchedIndex q, (1 + |x - (rr W i S j + z.re)| ^ (-θ) + |x - (rr W i S j - z.re)| ^ (-θ)) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hPB : 0 ≤ ∏ j : OtherUnmatchedIndex q, (1 + |t j - (hh + z.im)| ^ (-(1 - θ))) :=
      Finset.prod_nonneg fun j _ => by positivity
    calc b * ‖wt W c i (.inl (π q.1), (x : ℂ) + (hh : ℂ) * I)‖ * (Q ^ 9) ^ N *
          ((Q ^ 16) ^ (N * N) * ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a)
            (((x : ℂ) + (hh : ℂ) * I) - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a))
        ≤ b * (Ω * E) * (Q ^ 9) ^ N * ((Q ^ 16) ^ (N * N) * ((2 * Q ^ 12) ^ n *
            (∏ j : OtherUnmatchedIndex q, (1 + |x - (rr W i S j + z.re)| ^ (-θ) + |x - (rr W i S j - z.re)| ^ (-θ))) *
            ∏ j : OtherUnmatchedIndex q, (1 + |t j - (hh + z.im)| ^ (-(1 - θ))))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw b0) (by positivity))
            (mul_le_mul_of_nonneg_left hFa (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [hC]; ring
  have hbox : Box' W c i π q = Set.univ.pi fun j : OtherUnmatchedIndex q => rng W c i (kindOf W c i π mt j.1) := rfl
  have hIL : ∀ j : OtherUnmatchedIndex q, rng W c i (kindOf W c i π mt j.1) ⊆ Set.Icc (-(3 * W.H c i)) (3 * W.H c i) :=
    fun j τ hτ => abs_le.1 (ArtinGaloisProofs.ContourIntegrability.rng_abs hτ)
  have hIm : ∀ j : OtherUnmatchedIndex q, MeasurableSet (rng W c i (kindOf W c i π mt j.1)) :=
    fun j => (ArtinGaloisProofs.ContourIntegrability.rng_compact _).measurableSet
  have HB := horizontalEnds_integrable_and_bound (fun j : OtherUnmatchedIndex q => rng W c i (kindOf W c i π mt j.1)) hIm (3 * W.H c i) (by linarith) hIL
    h0 h1 hθn hle (fun j => rr W i S j + z.re) (fun j => rr W i S j - z.re) (-(3 * W.H c i) + z.im)
    (3 * W.H c i + z.im) C0
    (fun t x => gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + ((-(3 * W.H c i) : ℝ) : ℂ) * I))
    (fun t x => gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t ((x : ℂ) + ((3 * W.H c i : ℝ) : ℂ) * I))
    (HorizontalSegmentsTerm W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q) (fun t => rfl)
    (by rw [← hbox]; exact aestronglyMeasurable_horizontalEnds hAx hs hnu hk g hb2 hD)
    (by rw [← hbox]; exact hF _ (by rw [abs_neg, abs_of_nonneg (by linarith)]))
    (by rw [← hbox]; exact hF _ (abs_of_nonneg (by linarith)))
  rw [← hbox] at HB
  refine ⟨HB.1, HB.2.trans ?_⟩
  have hz7 : |z.im| ≤ 7 * W.H c i := hc.2.2.2.2.2
  have hzr : -ee W i ≤ z.re ∧ z.re < 0 :=
    ⟨hc.2.2.2.2.1, g.neg _ _ _ hc.2.1 hc.2.2.1 (g.coupleIsZeroInRegion _ _ _ hc)⟩
  have hrr : ∀ j : OtherUnmatchedIndex q, W.ι i ≤ rr W i S j ∧ rr W i S j ≤ W.ι i + dl W i := by
    intro j; unfold rr; split_ifs <;> constructor <;> linarith
  have hc1 : ∀ j : OtherUnmatchedIndex q, |W.ι i - (rr W i S j + z.re)| + |W.ι i + dl W i - (rr W i S j + z.re)| ≤ 1 := by
    intro j
    have := hrr j
    have e1 : |W.ι i - (rr W i S j + z.re)| ≤ dl W i + ee W i := abs_le.2 ⟨by linarith, by linarith⟩
    have e2 : |W.ι i + dl W i - (rr W i S j + z.re)| ≤ dl W i + ee W i := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hc2 : ∀ j : OtherUnmatchedIndex q, |W.ι i - (rr W i S j - z.re)| + |W.ι i + dl W i - (rr W i S j - z.re)| ≤ 1 := by
    intro j
    have := hrr j
    have e1 : |W.ι i - (rr W i S j - z.re)| ≤ dl W i + ee W i := abs_le.2 ⟨by linarith, by linarith⟩
    have e2 : |W.ι i + dl W i - (rr W i S j - z.re)| ≤ dl W i + ee W i := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hIx := integral_singularPowerMajorant_le (J := OtherUnmatchedIndex q) (n := n) (R := c.R) h0.le hθn2 hn hn (fun j => rr W i S j + z.re)
    (fun j => rr W i S j - z.re) hle (by linarith) hc1 hc2
  have Ix0 : 0 ≤ ∫ x in (W.ι i)..(W.ι i + dl W i), SingularPowerMajorant n θ (Finset.univ : Finset (OtherUnmatchedIndex q))
      (fun j => rr W i S j + z.re) (fun j => rr W i S j - z.re) x :=
    intervalIntegral.integral_nonneg hle fun x _ => singularPowerMajorant_nonneg _ _ _ _ _ x
  have hz7' := abs_le.1 hz7
  have he1 : |-(3 * W.H c i) + z.im| ≤ 10 * W.H c i := abs_le.2 ⟨by linarith, by linarith⟩
  have he2 : |3 * W.H c i + z.im| ≤ 10 * W.H c i := abs_le.2 ⟨by linarith, by linarith⟩
  have hIt1 := prod_integral_height_majorant_le hn h0 h1 H1 he1 _ hIm hIL
  have hIt2 := prod_integral_height_majorant_le hn h0 h1 H1 he2 _ hIm hIL
  have It0 : ∀ e : ℝ, 0 ≤ ∏ j : OtherUnmatchedIndex q, ∫ τ in rng W c i (kindOf W c i π mt j.1), (1 + |τ - e| ^ (-(1 - θ))) :=
    fun e => Finset.prod_nonneg fun j _ => integral_nonneg fun τ => by positivity
  have p1 : (Q ^ 9) ^ N ≤ Q ^ (9 * c.R) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left _ hN)
  have p2 : (Q ^ 16) ^ (N * N) ≤ Q ^ (16 * (c.R * c.R)) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ Q1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hN))
  have p3 : (2 * Q ^ 12) ^ n ≤ (2 * Q ^ 12) ^ c.R :=
    pow_le_pow_right₀ (by nlinarith [one_le_pow₀ (n := 12) Q1]) hn
  have hCb : C ≤ b * (Ω * E * (Q ^ (9 * c.R) * Q ^ (16 * (c.R * c.R)) * (2 * Q ^ 12) ^ c.R)) := by
    calc C = b * (Ω * E) * ((Q ^ 9) ^ N * ((Q ^ 16) ^ (N * N) * (2 * Q ^ 12) ^ n)) := by rw [hC]; ring
      _ ≤ b * (Ω * E) * (Q ^ (9 * c.R) * (Q ^ (16 * (c.R * c.R)) * (2 * Q ^ 12) ^ c.R)) := by gcongr
      _ = _ := by ring
  have X0 : 0 ≤ ((6 + 52 / θ) * W.H c i) ^ c.R := by positivity
  calc C * (∫ x in (W.ι i)..(W.ι i + dl W i), SingularPowerMajorant n θ (Finset.univ : Finset (OtherUnmatchedIndex q))
        (fun j => rr W i S j + z.re) (fun j => rr W i S j - z.re) x) *
        ((∏ j : OtherUnmatchedIndex q, ∫ τ in rng W c i (kindOf W c i π mt j.1), (1 + |τ - (-(3 * W.H c i) + z.im)| ^ (-(1 - θ)))) +
          ∏ j : OtherUnmatchedIndex q, ∫ τ in rng W c i (kindOf W c i π mt j.1), (1 + |τ - (3 * W.H c i + z.im)| ^ (-(1 - θ))))
      ≤ b * (Ω * E * (Q ^ (9 * c.R) * Q ^ (16 * (c.R * c.R)) * (2 * Q ^ 12) ^ c.R)) * (1 + 9 * c.R * 3 ^ c.R) *
          (2 * ((6 + 52 / θ) * W.H c i) ^ c.R) := by
        refine mul_le_mul (mul_le_mul hCb hIx Ix0 (by positivity)) (by linarith)
          (add_nonneg (It0 _) (It0 _)) (by positivity)
    _ = _ := by rw [hθ]
end mb

end ArtinGaloisProofs.HorizontalEndsEstimate

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part02
noncomputable section
open Classical Filter
namespace ProPGrothendieck.ChordMapOverTilt
open PadicSections.G PadicSections.G.LocalCurveModels PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mb_of_mx_of_kf_of_lc (hMx : TiltSeriesChordHypotheses) (hKf : ChordClassEqSumOfZeros) (hLc : ZeroPointsClassIsPullback) : ChordMapClassIsPullback := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hph z n hG
  obtain ⟨hAlg, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩ :=
    hMx l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  have H : ChordMapHypotheses U.C (algebraMap κ B a) (TiltSeries U.C S.C x') (TiltSeries U.C S.C y') e 0 :=
    ⟨hAlg, le_rfl, zero_lt_one, h2, hla1, hla2, hxA, hyA, hxn, hyn, heq, ht2, ht3, hlead⟩
  have hum : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hG0 := filtration_zero_eq_bot U.C.toCe
  have hp : Y.β z n ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1 := ((Y.be.2.1 (Y.β z)).1 ⟨z, rfl⟩).2 n
  by_cases hp0 : Y.β z n = 0
  · have hφ0 : φ 0 = 0 := by
      have h0 := (hph.1 0 (zero_mem _)).2.2 0 (zero_mem _)
      rw [hG0, AddSubgroup.mem_bot, add_zero, sub_self, zero_sub, neg_eq_zero] at h0
      exact h0
    have he : (⟨φ (Y.β z n), hG⟩ : U.C.toCe.G 1) = 0 := Subtype.ext (by change φ (Y.β z n) = (0 : U.C.toCe.Q); rw [hp0, hφ0])
    rw [he, map_zero, hp0, map_zero, Pi.single_zero]
  · obtain ⟨p₀, x₀, y₀, hC0, hx0, hy0, hJ⟩ := exists_base_point_avoiding h2 hla1
      (Finset.univ.image fun j => U.C.co (TiltSeries U.C S.C x') j 0) (by
        intro c hc
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
        exact (U.C.nr _ 1 zero_le_one).1 hxn j 0)
    have hbp : IsChordBasePoint U.C (TiltSeries U.C S.C x') e x₀ y₀ :=
      ⟨hx0, fun j _ => hJ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hy0⟩
    obtain ⟨x₁, y₁, hC1, hxs, hys⟩ := smallTranslationBound_holds B (algebraMap κ B a) hum h2 hla1 hla2 p₀ x₀ y₀ hC0 hx0 hy0 _ hp
    have hne : p₀ + Y.β z n ≠ p₀ := fun h => hp0 (by simpa using congrArg (· - p₀) h)
    have hx10 := x_ne_of_near_of_ne h2 hC0 hC1 hy0 hys hne
    obtain ⟨s, hRt, hcl⟩ := hKf r (PadicSections.G.LocalCurveModels.IntegerSubring₃ k) B U.K S.D U.C (algebraMap κ B a) _ _ e H x₀ y₀ x₁ y₁ hbp hxs hys hx10
    have hch := hph.2 p₀ (p₀ + Y.β z n) x₀ y₀ x₁ y₁ hC0 hC1 hx0 hbp.2.1 hy0 hxs hys
    rw [hG0, AddSubgroup.mem_bot, add_sub_cancel_left] at hch
    have hφ : φ (Y.β z n) = -(s.sum fun q m => (m : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) := by
      rw [← hcl]; exact eq_neg_of_add_eq_zero_left hch
    have hLc' := hLc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
      p₀ (p₀ + Y.β z n) x₀ y₀ x₁ y₁ hC0 hC1 hbp hxs hys hne s hRt
    have hpt : ∀ q ∈ s.support, U.C.toCe.cl (U.C.pt q.1 q.2) ∈ U.C.toCe.G 1 := fun q hq =>
      class_mem_filtration_of_norm_sub_one_le U.C (lt_of_le_of_lt (norm_pt_sub_one_le U.C.toLr q.1 q.2) (hRt.1 q hq).1)
        ((norm_pt_sub_one_le U.C.toLr q.1 q.2).trans (hRt.1 q hq).1.le)
    have hmem : ∀ q ∈ s.support, (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2) ∈ U.C.toCe.G 1 := fun q hq =>
      zsmul_mem (hpt q hq) _
    have hS : (s.sum fun q m => (m : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) ∈ U.C.toCe.G 1 := by
      have := neg_mem hG; rwa [hφ, neg_neg] at this
    have he : (⟨φ (Y.β z n), hG⟩ : U.C.toCe.G 1) = -⟨_, hS⟩ := Subtype.ext hφ
    rw [he, map_neg]
    have hsum := map_mk_sum_eq_sum_attach U.m s.support (fun q => (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2)) hmem hS
    rw [show (⟨_, hS⟩ : U.C.toCe.G 1) = ⟨∑ q ∈ s.support, (s q : ℤ) • U.C.toCe.cl (U.C.pt q.1 q.2), hS⟩ from rfl, hsum]
    have hterm : ∀ q : s.support, U.m ⟨(s q.1 : ℤ) • U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hmem q.1 q.2⟩ =
        (s q.1 : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1.1).1 (PadicSections.G.LocalCurveModels.df (U.Q q.1.1 q.1.2) (U.Q q.1.1 0)) := by
      intro q
      have e1 : (⟨(s q.1 : ℤ) • U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hmem q.1 q.2⟩ : U.C.toCe.G 1) =
          (s q.1 : ℤ) • ⟨U.C.toCe.cl (U.C.pt q.1.1 q.1.2), hpt q.1 q.2⟩ := Subtype.ext rfl
      rw [e1, map_zsmul, ((U.pt q.1.1 q.1.2 (hRt.1 q.1 q.2).1).1 (hpt q.1 q.2))]
    rw [Finset.sum_congr rfl (fun q _ => hterm q)]
    rw [Finset.sum_attach s.support (fun q => (s q : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (PadicSections.G.LocalCurveModels.df (U.Q q.1 q.2) (U.Q q.1 0)))]
    have hL : (∑ q ∈ s.support, (s q : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1 (PadicSections.G.LocalCurveModels.df (U.Q q.1 q.2) (U.Q q.1 0))) =
        Pi.single (M := fun i' => Pic B (U.L i')) i (PadicSections.G.LocalCurveModels.pl _ (U.up i u) (p₀ - (p₀ + Y.β z n))) := hLc'
    rw [hL, sub_add_cancel_left, map_neg, Pi.single_neg, neg_neg]

end ProPGrothendieck.ChordMapOverTilt

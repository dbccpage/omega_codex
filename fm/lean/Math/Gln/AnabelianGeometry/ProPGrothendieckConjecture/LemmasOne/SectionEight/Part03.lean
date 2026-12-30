import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part02
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Classical Filter
namespace ProPGrothendieck.ChordMapOverTilt
open PadicSections.G PadicSections.G.LocalCurveModels PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chordMapsTiltComparison_of (hG0 : PadicSections.G.LocalCurveModels.G0) (hL0 : PadicSections.G.LocalCurveModels.L0) (hL2 : PadicSections.G.LocalCurveModels.L2) (hG1 : PadicSections.G.LocalCurveModels.G1) (hN1 : PadicSections.G.LocalCurveModels.N1) : ChordMapsTiltComparison := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ δ' hδ' φS h1 h3
  obtain ⟨hla1, hla2, h2n, hD⟩ := constant_norms_and_sub_mem_nearOrigin_iff hG1 E
  obtain ⟨hl2, -, hlaq2, -, ⟨c₀, hcj, hcr⟩, -, hGa⟩ := E.ok
  have hp : l.Prime := Fact.out
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hlρ
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hodd : Odd (l ^ (2 * f)) := (hp.odd_of_ne_two hl2).pow
  have hlaq : (E.la : ℂ_[l]) ^ l ^ (2 * f) = E.la :=
    pow_pow_two_mul_eq_self₃ (by exact_mod_cast congrArg Subtype.val hlaq2) f
  have norms_le_uniformBound : ∀ {δ : ℝ}, δ < 1 → ∀ {D : PadicSections.G.LocalCurveModels.Pt E.la.1} {x y : ℂ_[l]}, D ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 δ → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ D x y → 1 < ‖x‖ :=
    fun hδ _ _ _ hDe hC => one_lt_norm_x_of_mem_nearOriginSubgroup₃ hD h2n hla1 hla2 hδ hDe hC
  have hEbd : ∀ δ ≥ (0 : ℝ), ∀ g ∈ E.C.toCe.G δ, E.γ g ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 δ := fun δ hδ g hg => by
    have h5 := hGa.2.2.1 δ hδ
    have h6 : E.γ g ∈ E.γ '' (E.C.toCe.G δ : Set _) := ⟨g, hg, rfl⟩
    rw [h5] at h6
    exact h6
  have hγ0 : E.γ 0 = 0 := by
    have h := hGa.2.1 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h
    have h2 : E.γ 0 + 0 = E.γ 0 + E.γ 0 := by rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  obtain ⟨hAlg, h2B, hlaB1, hlaB2, -, -, hxBn, hyBn, heqB, -, -, -⟩ := mx_holds₃ l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
  have hBu : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hBc : CompleteSpace B := Y.tt.1.ul.1.2.1
  have hNh : PadicSections.G.LocalCurveModels.IsApproximateHom Y.fl ρ := Y.tt.1.ul.2.2.2.1
  have hρp : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 hp.pos)) P.ul.2.2.1
  have hDB := sub_mem_nearOriginSubgroup_iff_norm_sub_le hG0 hL0 hL2 hG1 h2B hlaB1 hlaB2
  have hbigB : ∀ {δ : ℝ}, δ < 1 → ∀ {D : PadicSections.G.LocalCurveModels.Pt (algebraMap κ B a)} {x y : B}, D ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) δ → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ D x y → 1 < ‖x‖ :=
    fun hδ _ _ _ hDe hC => one_lt_norm_x_of_mem_nearOriginSubgroup₂ hDB h2B hlaB1 hlaB2 hδ hDe hC
  have hfln : ∀ z : ℂ_[l], ‖Y.fl z‖ = ‖z‖ := norm_fl_eq Y
  have hla0 : (E.la : ℂ_[l]) ∈ PadicSections.G.LocalCurveModels.IntegerSubring₃ k := E.la.2
  have hιla : U.C.ι ⟨(E.la : ℂ_[l]), hla0⟩ = algebraMap κ B a := by rw [tilt_coeffMap_eq_algebraMap_residue U hla0 c₀ hcj, hcr]
  have fla : IsNearImage Y.fl ρ (E.la : ℂ_[l]) (algebraMap κ B a) :=
    ⟨hla1.le, hlaB1.le, by rw [← hιla]; exact norm_iota_sub_fl_le U hla0⟩
  have f1 : IsNearImage Y.fl ρ (1 : ℂ_[l]) 1 := ⟨by simp, by simp, by rw [norm_sub_rev]; exact hNh.1⟩
  have fex : ∀ z : ℂ_[l], ‖z‖ ≤ 1 → IsNearImage Y.fl ρ z (Y.fl z) := fun z hz =>
    ⟨hz, by rw [hfln]; exact hz, by rw [sub_self, norm_zero]; exact hρ0⟩
  have ffx : ∀ {x : ℂ_[l]} {xB : B}, IsNearImage Y.fl ρ x xB →
      IsNearImage Y.fl ρ (x * (x - 1) * (x - E.la)) (xB * (xB - 1) * (xB - algebraMap κ B a)) := fun hx =>
    approximateImage_mul hNh hρ1.le (approximateImage_mul hNh hρ1.le hx (approximateImage_sub hNh hx f1)) (approximateImage_sub hNh hx fla)
  refine ⟨max δ' ρ, max_lt hδ' hρ1, le_max_right _ _, le_max_left _ _, fun z n => ?_⟩
  obtain ⟨w, hw, hwE0⟩ := exists_eq_class_single_point hG1 hN1 E (z.1 n).2
  have hwE : E.toSv.at z n = E.C.toCe.cl (E.C.pt 0 w) := hwE0
  have hβw : ‖PadicSections.G.LocalCurveModels.tc (Y.β z n) - Y.fl w‖ ≤ ρ := Y.be.2.2 z n w hw hwE
  have hβE : Y.β z n ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) 1 := ((Y.be.2.1 (Y.β z)).1 ⟨z, rfl⟩).2 n
  obtain ⟨δβ, hδβ, hδβ0, hβδ⟩ := exists_lt_one_mem_nearOriginSubgroup hlaB1 hβE
  have hx'1 : ‖x'‖ ≤ 1 := hSh.2.2.1
  have hk : ∀ j n, S.C.co x' j n ∈ k.1 := fun j n => ((hSh.2.2.2.2.2 j).1 n).1
  obtain ⟨x₀, hx₀1, hx₀s⟩ := exists_norm_sub_eq_one_forall_mem (insert 0 (insert 1 (insert (E.la : ℂ_[l])
      ((Finset.univ.filter fun j => e j = 0).image fun j => S.C.co x' j 0)))) (by
      intro c hc
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, norm_zero]; exact zero_le_one
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, norm_one]
      rcases Finset.mem_insert.1 hc with h | hc
      · rw [h, hla1]
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact norm_coeff_le_one_of_norm_le_one S.C hx'1 j 0)
  have hx00 : ‖x₀‖ = 1 := by
    have h3 := hx₀s 0 (Finset.mem_insert_self _ _); rwa [sub_zero] at h3
  have hx01 : ‖x₀ - 1‖ = 1 := hx₀s 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hx0l : ‖x₀ - E.la‖ = 1 := hx₀s _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hf0 : ‖x₀ * (x₀ - 1) * (x₀ - E.la)‖ = 1 := by rw [norm_mul, norm_mul, hx00, hx01, hx0l]; norm_num
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ * (x₀ - 1) * (x₀ - E.la)) two_pos
  have hy01 : ‖y₀‖ = 1 := by
    have h3 := congrArg norm hy₀
    rw [norm_pow, hf0] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  obtain ⟨p₀, hC0⟩ := exists_point_of_legendre_equation₂ h2n hla1 hla2 hy₀
  have hO : PadicSections.G.LocalCurveModels.IsAwayFromConstantTerms S x' e x₀ := ⟨hx₀1, fun j hj => hx₀s _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩))))⟩
  have hx0B1 : ‖Y.fl x₀‖ ≤ 1 := by rw [hfln]; exact hx₀1
  have hfy0 : ‖Y.fl y₀‖ = 1 := by rw [hfln]; exact hy01
  have hfe : ‖Y.fl x₀ * (Y.fl x₀ - 1) * (Y.fl x₀ - algebraMap κ B a) - Y.fl y₀ ^ 2‖ ≤ ρ := by
    have h4 := (ffx (fex x₀ hx₀1)).2.2
    have h5 := (approximateImage_mul hNh hρ1.le (fex y₀ hy01.le) (fex y₀ hy01.le)).2.2
    rw [← hy₀, sq] at h4
    rw [sq]
    have e : Y.fl x₀ * (Y.fl x₀ - 1) * (Y.fl x₀ - algebraMap κ B a) - Y.fl y₀ * Y.fl y₀ =
        (Y.fl x₀ * (Y.fl x₀ - 1) * (Y.fl x₀ - algebraMap κ B a) - Y.fl (y₀ * y₀)) + -(Y.fl y₀ * Y.fl y₀ - Y.fl (y₀ * y₀)) := by ring
    rw [e]
    exact norm_add_le_of_norm_le_ultrametric h4 (by rw [norm_neg]; exact h5)
  haveI := hAlg
  obtain ⟨y₀B, hy₀Be, hy₀Bc⟩ := exists_sqrt_norm_sub_le h2B hfy0 hfe
  have hy0B1 : ‖y₀B‖ = 1 := norm_eq_one_of_norm_sub_lt_one₃ hfy0 (lt_of_le_of_lt hy₀Bc hρ1)
  obtain ⟨p₀B, hC0B⟩ := exists_point_of_legendre_equation h2B hlaB1 hlaB2 hy₀Be
  have hokx : HasIntegralCoefficients S.C x' := fun j n =>
    mem_integerSubring_iff.2 ⟨((hSh.2.2.2.2.2 j).1 n).1, norm_coeff_le_one_of_norm_le_one S.C hx'1 j n⟩
  have hOB : ∀ j, e j = 0 → ‖Y.fl x₀ - U.C.co (TiltSeries U.C S.C x') j 0‖ = 1 := by
    intro j hj
    have hfi := norm_iota_sub_fl_le U (hokx j 0)
    rw [coeff_tiltSeries U.C S.C hokx, toIntegerSubring_of_mem (hokx j 0)]
    have hd1 : ‖Y.fl (x₀ - S.C.co x' j 0)‖ = 1 := by rw [hfln]; exact hO.2 j hj
    have hd2 := (hNh.2 (x₀ - S.C.co x' j 0) (S.C.co x' j 0) (hO.2 j hj).le (norm_coeff_le_one_of_norm_le_one S.C hx'1 j 0)).2.1
    rw [sub_add_cancel] at hd2
    have hd3 : ‖Y.fl x₀ - Y.fl (S.C.co x' j 0)‖ = 1 := norm_eq_one_of_norm_sub_lt_one₃ hd1 (by
      rw [show Y.fl x₀ - Y.fl (S.C.co x' j 0) - Y.fl (x₀ - S.C.co x' j 0) = Y.fl x₀ - Y.fl (x₀ - S.C.co x' j 0) - Y.fl (S.C.co x' j 0) by ring]
      exact lt_of_le_of_lt hd2 hρ1)
    refine norm_eq_one_of_norm_sub_lt_one₃ hd3 ?_
    rw [show Y.fl x₀ - U.C.ι ⟨S.C.co x' j 0, hokx j 0⟩ - (Y.fl x₀ - Y.fl (S.C.co x' j 0)) =
      -(U.C.ι ⟨S.C.co x' j 0, hokx j 0⟩ - Y.fl (S.C.co x' j 0)) by ring, norm_neg]
    exact lt_of_le_of_lt hfi hρ1
  obtain ⟨x₁B, y₁B, hC1B⟩ : ∃ x y, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (p₀B + Y.β z n) x y := by
    cases hp1 : p₀B + Y.β z n with
    | zero =>
      exfalso
      have hPn : Y.β z n = -p₀B := eq_neg_of_add_eq_zero_right hp1
      have h3' := hbigB hδβ hβδ (show PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (Y.β z n) (Y.fl x₀) (-y₀B) by rw [hPn]; exact coords_neg₂ hC0B)
      linarith
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hclB := (hDB δβ hδβ p₀B _ (Y.fl x₀) y₀B x₁B y₁B hC0B hC1B hx0B1 hδβ0).1
    (by rw [sub_add_cancel_left]; exact neg_mem hβδ)
  have hx10B : ‖x₁B - Y.fl x₀‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hclB.1 hδβ
  have hy10B : ‖y₁B - y₀B‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hclB.2 hδβ
  have e0B := legendre_equation_of_coords₂ hC0B
  have e1B := legendre_equation_of_coords₂ hC1B
  have hlipB0 := (lipschitz_chordParameterOfSlope_isometry h2B hlaB1.le hx0B1 hy0B1 hx10B hy10B (x₁' := Y.fl x₀) (y₁' := y₀B) (by simp) (by simp) e1B e0B).2
  have hBB : ‖y₁B + y₀B‖ = 1 := norm_add_eq_one_of_norm_sub_lt_one₂ h2B hy0B1 hy10B
  have hBB0 : y₁B + y₀B ≠ 0 := fun h => by rw [h, norm_zero] at hBB; exact zero_ne_one hBB
  have hyp516 : ‖x₁B‖ ≤ 1 := by rw [show x₁B = (x₁B - Y.fl x₀) + Y.fl x₀ by ring]; exact norm_add_le_of_norm_le_ultrametric hx10B.le hx0B1
  have hyp527 : ‖y₁B‖ ≤ 1 := by rw [show y₁B = (y₁B - y₀B) + y₀B by ring]; exact norm_add_le_of_norm_le_ultrametric hy10B.le hy0B1.le
  have hαB1 : ‖(x₁B - Y.fl x₀) / (y₁B + y₀B)‖ < 1 := by rw [norm_div, hBB, div_one]; exact hx10B
  have htcR : PadicSections.G.LocalCurveModels.tc (Y.β z n) = ChordParameterOfSlope (algebraMap κ B a) ((x₁B - Y.fl x₀) / (y₁B + y₀B)) (Y.fl x₀) x₁B y₁B := by
    by_cases hxx : x₁B = Y.fl x₀
    · have hyy : y₁B = y₀B := eq_of_sq_eq_of_norm_sub_lt_one h2B hy0B1 hy10B e0B (by rw [← hxx]; exact e1B)
      have hpp : p₀B + Y.β z n = p₀B := point_eq_of_coords_eq₂ hC1B (by rw [hxx, hyy]; exact hC0B)
      have hβ0 : Y.β z n = 0 := by simpa using hpp
      rw [hβ0, hxx, sub_self, zero_div]
      unfold PadicSections.G.LocalCurveModels.tc ChordParameterOfSlope
      rw [dif_neg (by rintro ⟨q, hq, h4⟩; cases h4)]
      simp
    · have hD1 := coords_sub_chord hC1B hC0B hxx
      rw [add_sub_cancel_left] at hD1
      rw [tc_eq_neg_div_of_coords hD1]
      have hden := norm_one_add_sq_add_cube_eq_one (c := 1 + algebraMap κ B a - 2 * x₁B - Y.fl x₀) (norm_sub_le_of_norm_le_of_norm_le₃ (norm_sub_le_of_norm_le_of_norm_le₃
        (norm_add_le_of_norm_le_ultrametric (by simp) hlaB1.le) (by rw [norm_mul, h2B, one_mul]; exact hyp516)) hx0B1) hyp527 hαB1
      exact chordParameter_eq_of_slope rfl hxx hBB0 (fun h => by rw [h, norm_zero] at hden; exact zero_ne_one hden)
  have hRB := norm_chordParameter_eq h2B hlaB1.le hx0B1 hyp516 hyp527 hαB1
  by_cases hw0 : w = 0
  · have hφ0 : φS 0 ∈ S.C.toCe.G δ' := by
      have h := (h1 0 (zero_mem _)).2.2 0 (zero_mem _)
      rw [add_zero, sub_self, zero_sub, neg_mem_iff] at h
      exact h
    have htc : ‖PadicSections.G.LocalCurveModels.tc (Y.β z n)‖ ≤ ρ := by
      have hfl0 : Y.fl 0 = 0 := norm_eq_zero.1 (by rw [hfln, norm_zero])
      rw [hw0, hfl0, sub_zero] at hβw
      exact hβw
    rw [htcR, hRB, norm_div, hBB, div_one] at htc
    have hβρ : Y.β z n ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup (algebraMap κ B a) ρ := by
      have h6 := (hDB ρ hρ1 p₀B _ (Y.fl x₀) y₀B x₁B y₁B hC0B hC1B hx0B1 hρ0).2
        ⟨by rw [norm_sub_rev]; exact htc, by rw [norm_sub_rev]; exact hlipB0.trans htc⟩
      have h7 := neg_mem h6
      rwa [neg_sub, add_sub_cancel_left] at h7
    refine ⟨1, 1, show ‖(1 : S.K) - 1‖ < 1 by simp, show ‖(1 : U.K) - 1‖ < 1 by simp, ?_, ?_,
      fun j i => (hasApproxImageCoeffs_one S.C U.C hNh hρ0 le_rfl j i).trans (le_max_right _ _)⟩
    · rw [hwE, hw0, laurent_discPoint_zero, class_one_eq_zero, hγ0, class_one_eq_zero, sub_zero]
      exact ringClassFiltration_mono _ (le_max_left _ _) hφ0
    · rw [class_one_eq_zero, sub_zero]
      have h8 := (hφ.1 _ hβE).2.1 ρ hρ0 hβρ
      rw [max_eq_left hρ0] at h8
      exact ringClassFiltration_mono _ (le_max_right _ _) h8
  have hptU : PadicSections.G.LocalCurveModels.U1 (E.C.pt 0 w) := lt_of_le_of_lt (norm_pt_sub_one_le E.C.toLr 0 w) hw
  have hPE : E.γ (E.C.toCe.cl (E.C.pt 0 w)) ∈ PadicSections.G.LocalCurveModels.NearOriginSubgroup E.la.1 ‖w‖ :=
    hEbd _ (norm_nonneg _) _ (AddSubgroup.subset_closure ⟨_, ⟨hptU, norm_pt_sub_one_le E.C.toLr 0 w⟩, rfl⟩)
  obtain ⟨xP, yP, hCP, hxP⟩ := hGa.2.2.2 w hw0 hw
  have hxP1 := norms_le_uniformBound hw hPE hCP
  obtain ⟨x₁, y₁, hC1⟩ : ∃ x₁ y₁, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w))) x₁ y₁ := by
    cases hp1 : p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w)) with
    | zero =>
      exfalso
      have hPn : E.γ (E.C.toCe.cl (E.C.pt 0 w)) = -p₀ := eq_neg_of_add_eq_zero_right hp1
      have h3 := norms_le_uniformBound hw hPE (show PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (E.γ (E.C.toCe.cl (E.C.pt 0 w))) x₀ (-y₀) by rw [hPn]; exact coords_neg₂ hC0)
      linarith
    | some x₁ y₁ hn1 => exact ⟨x₁, y₁, hn1, rfl⟩
  have hcl := (hD ‖w‖ hw p₀ _ x₀ y₀ x₁ y₁ hC0 hC1 hx₀1 (norm_nonneg _)).1 (by rw [sub_add_cancel_left]; exact neg_mem hPE)
  have hx10 : ‖x₁ - x₀‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hcl.1 hw
  have hy10 : ‖y₁ - y₀‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt hcl.2 hw
  have hx11 : ‖x₁‖ ≤ 1 := by
    have e2 : x₁ = (x₁ - x₀) + x₀ := by ring
    rw [e2]; exact padicComplex_norm_add_le₂ hx10.le hx₀1
  have hy11 : ‖y₁‖ = 1 := norm_eq_one_of_norm_sub_lt_one₄ hy01 hy10
  have hB : ‖y₁ + y₀‖ = 1 := padicComplex_norm_add_eq_one_of_near hl2 hy01 hy10
  have hB0 : y₁ + y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hB; exact zero_ne_one hB
  have e0 := legendre_equation_of_coords₂ hC0
  have e1 := legendre_equation_of_coords₂ hC1
  have hyp520 : x₁ ≠ x₀ := by
    intro hxx
    have hyy : y₁ = y₀ := sqrt_eq_of_norm_sub_lt_one hl2 hy01 hy10 e0 (by rw [← hxx]; exact e1)
    have h3 : p₀ + E.γ (E.C.toCe.cl (E.C.pt 0 w)) = p₀ := point_eq_of_coords_eq₂ hC1 (by rw [hxx, hyy]; exact hC0)
    have hP0 : E.γ (E.C.toCe.cl (E.C.pt 0 w)) = 0 := by simpa using h3
    rw [hP0] at hCP
    obtain ⟨_, h4⟩ := hCP
    cases h4
  have hD1 := coords_sub_chord hC1 hC0 hyp520
  rw [add_sub_cancel_left] at hD1
  obtain ⟨hXe, hYe⟩ := coords_unique₃ hCP hD1
  have hα1 : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1 := by rw [norm_div, hB, div_one]; exact hx10
  have h2x : ∀ x : ℂ_[l], ‖x‖ ≤ 1 → ‖x + x‖ ≤ 1 := fun x hx => padicComplex_norm_add_le₂ hx hx
  have hcn : ∀ u v : ℂ_[l], ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖1 + (E.la : ℂ_[l]) - 2 * u - v‖ ≤ 1 := fun u v hu hv => by
    rw [show 1 + (E.la : ℂ_[l]) - 2 * u - v = 1 + E.la + -(u + u) + -v by ring]
    exact padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ norm_one.le hla1.le) (by rw [norm_neg]; exact h2x u hu)) (by rw [norm_neg]; exact hv)
  have hcn1 : ∀ u v : ℂ_[l], ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖1 + (E.la : ℂ_[l]) - u - v‖ ≤ 1 := fun u v hu hv => by
    rw [show 1 + (E.la : ℂ_[l]) - u - v = 1 + E.la + -u + -v by ring]
    exact padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ (padicComplex_norm_add_le₂ norm_one.le hla1.le) (by rw [norm_neg]; exact hu)) (by rw [norm_neg]; exact hv)
  have hDn := norm_one_add_sq_mul_add_mul_cube_eq_one (hcn x₁ x₀ hx11 hx₀1) hy11.le hα1
  have hDn0 : 1 + ((x₁ - x₀) / (y₁ + y₀)) ^ 2 * (1 + (E.la : ℂ_[l]) - 2 * x₁ - x₀) + y₁ * ((x₁ - x₀) / (y₁ + y₀)) ^ 3 ≠ 0 :=
    fun h => by rw [h, norm_zero] at hDn; exact zero_ne_one hDn
  have hpar := chordParameter_eq_of_slope (lam := (E.la : ℂ_[l])) rfl hyp520 hB0 hDn0
  have hyP0 : yP ≠ 0 := fun h => by rw [h, mul_zero] at hxP; rw [hxP, norm_zero] at hxP1; linarith
  have hwR : w = (x₁ - x₀) / (y₁ + y₀) * (1 + (1 + (E.la : ℂ_[l]) - x₁ - x₀) * ((x₁ - x₀) / (y₁ + y₀)) ^ 2) /
      (1 + ((x₁ - x₀) / (y₁ + y₀)) ^ 2 * (1 + (E.la : ℂ_[l]) - 2 * x₁ - x₀) + y₁ * ((x₁ - x₀) / (y₁ + y₀)) ^ 3) := by
    have h5 : w = -xP / yP := by rw [hxP]; field_simp
    rw [h5, hXe, hYe]; exact hpar
  have hc := h3 p₀ _ x₀ y₀ x₁ y₁ hC0 hC1 hO hy01 hx10 hy10
  rw [add_sub_cancel_left] at hc
  have hfy1 : ‖Y.fl y₁‖ = 1 := by rw [hfln]; exact hy11
  have hfe1 : ‖Y.fl x₁ * (Y.fl x₁ - 1) * (Y.fl x₁ - algebraMap κ B a) - Y.fl y₁ ^ 2‖ ≤ ρ := by
    have h4 := (ffx (fex x₁ hx11)).2.2
    have h5 := (approximateImage_mul hNh hρ1.le (fex y₁ hy11.le) (fex y₁ hy11.le)).2.2
    rw [← e1, sq] at h4
    rw [sq]
    have e : Y.fl x₁ * (Y.fl x₁ - 1) * (Y.fl x₁ - algebraMap κ B a) - Y.fl y₁ * Y.fl y₁ =
        (Y.fl x₁ * (Y.fl x₁ - 1) * (Y.fl x₁ - algebraMap κ B a) - Y.fl (y₁ * y₁)) + -(Y.fl y₁ * Y.fl y₁ - Y.fl (y₁ * y₁)) := by ring
    rw [e]
    exact norm_add_le_of_norm_le_ultrametric h4 (by rw [norm_neg]; exact h5)
  obtain ⟨yt, hyte, hytc⟩ := exists_sqrt_norm_sub_le h2B hfy1 hfe1
  have hyt1 : ‖yt‖ = 1 := norm_eq_one_of_norm_sub_lt_one₃ hfy1 (lt_of_le_of_lt hytc hρ1)
  have hxt0 : ‖Y.fl x₁ - Y.fl x₀‖ < 1 := lt_of_le_of_lt (approximateHom_norm_sub_le_max hNh hx₀1 hx10.le) (max_lt hx10 hρ1)
  have hyt0 : ‖yt - y₀B‖ < 1 := by
    have e : yt - y₀B = (yt - Y.fl y₁) + ((Y.fl y₁ - Y.fl y₀) + -(y₀B - Y.fl y₀)) := by ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le_of_norm_le_ultrametric (hytc.trans (le_max_left ρ ‖y₁ - y₀‖)) (norm_add_le_of_norm_le_ultrametric
      ((approximateHom_norm_sub_le_max hNh hy01.le hy10.le).trans (max_le (le_max_right _ _) (le_max_left _ _)))
      (by rw [norm_neg]; exact hy₀Bc.trans (le_max_left _ _)))) (max_lt hρ1 hy10)
  have hlip := lipschitz_chordParameterOfSlope_isometry h2B hlaB1.le hx0B1 hy0B1 hxt0 hyt0 hx10B hy10B hyte e1B
  have fαt := approximateImage_div hNh hρ1 (approximateImage_sub hNh (fex x₁ hx11) (fex x₀ hx₀1))
    (isNearImage_add hNh ⟨hy11.le, hyt1.le, hytc⟩ ⟨hy01.le, hy0B1.le, hy₀Bc⟩) hB (norm_add_eq_one_of_norm_sub_lt_one₂ h2B hy0B1 hyt0)
  have hαt1 : ‖(Y.fl x₁ - Y.fl x₀) / (yt + y₀B)‖ < 1 := by rw [norm_div, norm_add_eq_one_of_norm_sub_lt_one₂ h2B hy0B1 hyt0, div_one]; exact hxt0
  have hRt := (approximateImage_chordParameter hNh hρ1 fla fαt (fex x₀ hx₀1) (fex x₁ hx11) ⟨hy11.le, hyt1.le, hytc⟩ hα1 hαt1).2.2
  have hwR' : ChordParameterOfSlope (E.la : ℂ_[l]) ((x₁ - x₀) / (y₁ + y₀)) x₀ x₁ y₁ = w := hwR.symm
  rw [hwR'] at hRt
  have hRR : ‖ChordParameterOfSlope (algebraMap κ B a) ((Y.fl x₁ - Y.fl x₀) / (yt + y₀B)) (Y.fl x₀) (Y.fl x₁) yt -
      ChordParameterOfSlope (algebraMap κ B a) ((x₁B - Y.fl x₀) / (y₁B + y₀B)) (Y.fl x₀) x₁B y₁B‖ ≤ ρ := by
    rw [← htcR, show ∀ A C : B, A - C = (A - Y.fl w) + -(C - Y.fl w) from fun A C => by ring]
    exact norm_add_le_of_norm_le_ultrametric hRt (by rw [norm_neg]; exact hβw)
  have a2 : ‖x₁B - Y.fl x₁‖ ≤ ρ := by rw [norm_sub_rev]; exact hlip.1.trans hRR
  have a3 : ‖y₁B - Y.fl y₁‖ ≤ ρ := by
    rw [show y₁B - Y.fl y₁ = -(yt - y₁B) + (yt - Y.fl y₁) by ring]
    exact norm_add_le_of_norm_le_ultrametric (by rw [norm_neg]; exact hlip.2.trans (hlip.1.trans hRR)) hytc
  obtain ⟨hepS, hepB, hT⟩ := chordFunction_tilt_correspondence hN1 U hSh hO hy01 hx10 hy10 hy0B1 hx10B hy10B
    (by rw [sub_self, norm_zero]; exact hρ0) hy₀Bc a2 a3 h2B
  have hcB := hφ.2 p₀B _ (Y.fl x₀) y₀B x₁B y₁B hC0B hC1B hx0B1 hOB hy0B1 hx10B hy10B
  rw [add_sub_cancel_left] at hcB
  have hcB0 := eq_zero_of_mem_filtration_zero₂ _ hcB
  obtain ⟨v, hv1, hv, -⟩ := (hN1 _ S.C.toCe).1 _ hepS
  obtain ⟨v', hv1', hv', -⟩ := (hN1 _ U.C.toCe).1 _ hepB
  have hvU : PadicSections.G.LocalCurveModels.U1 v := lt_of_le_of_lt hv1 hepS
  have hvU' : PadicSections.G.LocalCurveModels.U1 v' := lt_of_le_of_lt hv1' hepB
  have hclv : ∀ {K₀ : Type} [NormedCommRing K₀] (C₀ : PadicSections.G.LocalCurveModels.Ce K₀) (A B' : K₀), PadicSections.G.LocalCurveModels.U1 A → PadicSections.G.LocalCurveModels.U1 B' → A * B' = 1 → C₀.cl B' = -C₀.cl A :=
    fun C₀ A B' hA hB' hAB => by
      have h := ((hN1 _ C₀).2.1 _ _ (isUnit_of_principalUnit₃ hN1 C₀ hA) (isUnit_of_principalUnit₃ hN1 C₀ hB')).1
      rw [hAB, ringClass_one hN1] at h
      exact eq_neg_of_add_eq_zero_right h.symm
  refine ⟨v, v', hvU, hvU', ?_, ?_, ?_⟩
  · rw [hwE, hclv S.C.toCe _ _ hepS hvU hv, sub_neg_eq_add]
    exact ringClassFiltration_mono _ (le_max_left _ _) hc
  · rw [hclv U.C.toCe _ _ hepB hvU' hv', sub_neg_eq_add, hcB0]
    exact zero_mem _
  · have hTv := hasApproxImageCoeffs_inv S.C U.C hNh hρp hρ1.le le_rfl (norm_le_one_of_u1 S.C.toCe hepS) (norm_le_one_of_u1 S.C.toCe hvU)
      (norm_le_one_of_u1 U.C.toCe hepB) (norm_le_one_of_u1 U.C.toCe hvU') hv hv' hT
    exact fun j i => (hTv j i).trans (le_max_right _ _)

end ProPGrothendieck.ChordMapOverTilt

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.Part03
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem traceReadingsEqualAtComparison_holds (hM2 : M2) (hL1 : L1) (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1) (hN2 : N2) : TraceReadingsEqualAtComparison := by
  intro l _ Ω κ F _ _ _ _ b τ a ε M r E _ _ p q cc a' i c₀ c pc x y xc yc x' y' m p₀ δ T₀ N k'' ρ'' f'' R'' _ P'' E''
    rr S'' X' e i' v' u' Dsc Js' J' hS hfun ha' hδ hNp hLu hLv hH hJs' hJ' y₁ z z' hz hz' hrep
  obtain ⟨hla, hc₀, hVe, hVi, hxyV, hpc, hconst, hnpxy, hnpx', hPuE, hPhE, hDscE, hT0, hIm, hDeg⟩ := hH
  have hOk : IsLegendreParameter a := hS.1
  have hyp231 : IsLegendreParameter (b.r c₀) := hc₀ ▸ hOk
  have hE : LegendreBallCoordinates.EbC E''.la.1 := by rw [hla]; exact legendreBallCoordinates_property_of_residue hG0 hL0 hL2 hG1 c₀ hyp231
  have hla0 : E''.la.1 ≠ 0 := by
    rw [hla]; intro h0
    have : (c₀ : Ω) = 0 := b.j.injective (by rw [h0, map_zero])
    rw [show c₀ = 0 from Subtype.ext this, map_zero] at hc₀; exact hOk.2.1 hc₀.symm
  have hla1 : E''.la.1 ≠ 1 := by
    rw [hla]; intro h0
    have : (c₀ : Ω) = 1 := b.j.injective (by rw [h0, map_one])
    rw [show c₀ = 1 from Subtype.ext this, map_one] at hc₀; exact hOk.2.2 hc₀.symm
  obtain ⟨pJ, δJ, hNrJ, hapJ⟩ := exists_points_near_values_of_lifts (E := E'') hL1 X' hla hc₀ hLv (fun j _ n hn => hnpxy j n hn)
  have hRdJ : IsReadOnPointsBy E'' S'' pJ J' := hJ' c pJ δJ hNrJ
  choose pS δS hNrS hapS using fun ι i₀ =>
    exists_points_near_values_of_lifts (E := E'') hL1 X' hla hc₀ (hLu ι i₀) (fun j hj n hn => hnpx' ι i₀ j hj n hn)
  have hRdS : ∀ ι i₀, IsReadOnPointsBy E'' S'' (pS ι i₀) (Js' ι i₀) := fun ι i₀ =>
    hJs' ι i₀ 0 (pS ι i₀) (δS ι i₀) (by rw [ct_zero₂, add_zero]; exact hNrS ι i₀)
  obtain ⟨δ1, hδ1, hR1⟩ := gamma_at_sub_divisorEval_mem_eb X' hM2 hRdJ hz'
  choose δ2 hδ2 hR2 using fun ι i₀ => gamma_at_sub_divisorEval_mem_eb X' hM2 (hRdS ι i₀) hz
  obtain ⟨cx, hcx⟩ := b.ok.2.1 xc
  obtain ⟨cy, hcy⟩ := b.ok.2.1 yc
  have hce : yc ^ 2 = xc ^ 3 - (1 + a) * xc ^ 2 + a * xc := (APCl.eq_iff _ _ _).1 hpc.1.1
  set dd : b.O := cy ^ 2 - (cx ^ 3 - (1 + c₀) * cx ^ 2 + c₀ * cx) with hdd
  have hdd0 : b.r dd = 0 := by
    rw [hdd]; simp only [map_sub, map_add, map_mul, map_pow, map_one, hcx, hcy, hc₀]; rw [hce]; ring
  have hγc := norm_lt_one_of_residue_eq_zero₂ dd hdd0
  have hbc : ‖b.j cy ^ 2 - APCl.f E''.la.1 (b.j cx)‖ ≤ Real.sqrt ‖b.j dd‖ ^ 2 := by
    rw [Real.sq_sqrt (norm_nonneg _), hla, hdd]; unfold APCl.f
    apply le_of_eq; congr 1; push_cast; simp only [map_sub, map_add, map_mul, map_pow, map_one]; try ring
  obtain ⟨Pc, Yc, hPc, hYc⟩ := APCl.hensel_pt (K := ℂ_[l]) two_ne_zero hla0 hla1 (b.j cx) (b.j cy) (Real.sqrt_nonneg _) hbc
  have hsq1 : Real.sqrt ‖b.j dd‖ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hγc
  have hsm : ∀ i'' : Fin N.n, ∃ g : ℝ, 0 ≤ g ∧ g < 1 ∧ (N.V i'' ≠ M.V i → ∀ j, (X'.w j).1 = i'' → ∀ n,
      ‖S''.C.co (X'.ex (x - algebraMap Ω F cx)) j n‖ ≤ g ∧ ‖S''.C.co (X'.ex (y - algebraMap Ω F cy)) j n‖ ≤ g) := by
    intro i''
    by_cases hne : N.V i'' = M.V i
    · exact ⟨0, le_rfl, zero_lt_one, fun h => absurd hne h⟩
    have hG : LiesOverGaussPoint₂ b N.t (N.V i'') := (N.ff.2.2.2 (N.V i'')).2 ⟨i'', rfl⟩
    have hcxV : algebraMap Ω F cx ∈ N.V i'' := (hG.1 cx).2 cx.2
    have hcyV : algebraMap Ω F cy ∈ N.V i'' := (hG.1 cy).2 cy.2
    have hmx : x - algebraMap Ω F cx ∈ N.V i'' := sub_mem (hxyV i'').1 hcxV
    have hmy : y - algebraMap Ω F cy ∈ N.V i'' := sub_mem (hxyV i'').2 hcyV
    have hrx : N.red i'' (x - algebraMap Ω F cx) = 0 := by
      rw [red_eq_R_of_mem_V i'' hmx]
      have e : (⟨x - algebraMap Ω F cx, hmx⟩ : N.V i'') = ⟨x, (hxyV i'').1⟩ - ⟨_, hcxV⟩ := rfl
      rw [e, map_sub, ← red_eq_R_of_mem_V i'' (hxyV i'').1, (hconst i'' hne).1, N.rd i'' |>.2.2.2 cx hcxV, hcx, sub_self]
    have hry : N.red i'' (y - algebraMap Ω F cy) = 0 := by
      rw [red_eq_R_of_mem_V i'' hmy]
      have e : (⟨y - algebraMap Ω F cy, hmy⟩ : N.V i'') = ⟨y, (hxyV i'').2⟩ - ⟨_, hcyV⟩ := rfl
      rw [e, map_sub, ← red_eq_R_of_mem_V i'' (hxyV i'').2, (hconst i'' hne).2, N.rd i'' |>.2.2.2 cy hcyV, hcy, sub_self]
    obtain ⟨g1, h10, h11, h1⟩ := exists_uniform_coeff_bound_lt_one X' i'' _ hmx hrx
    obtain ⟨g2, h20, h21, h2⟩ := exists_uniform_coeff_bound_lt_one X' i'' _ hmy hry
    exact ⟨max g1 g2, le_max_of_le_left h10, max_lt h11 h21, fun _ j hj n =>
      ⟨(h1 j hj n).trans (le_max_left _ _), (h2 j hj n).trans (le_max_right _ _)⟩⟩
  choose gm hgm0 hgm1 hgm using hsm
  obtain ⟨Δ, hΔ, hcΔ, hgΔ⟩ := exists_lt_one_ge_of_fintype_lt_one (α := Fin N.n ⊕ (Fin r × Fin M.n))
    (Sum.elim gm fun pp => max (δS pp.1 pp.2) (δ2 pp.1 pp.2)) (max 0 (max δ (max δJ (max (Real.sqrt ‖b.j dd‖) δ1))))
    (max_lt zero_lt_one (max_lt hδ (max_lt (nonneg_and_lt_one_of_nr hNrJ).2 (max_lt hsq1 hδ1))))
    (fun pp => by
      rcases pp with i'' | pp
      · exact hgm1 i''
      · exact max_lt (nonneg_and_lt_one_of_nr (hNrS pp.1 pp.2)).2 (hδ2 pp.1 pp.2))
  have hΔ0 : 0 ≤ Δ := (le_max_left _ _).trans hcΔ
  have hδΔ : δ ≤ Δ := (le_max_left _ _).trans ((le_max_right _ _).trans hcΔ)
  have hδJΔ : δJ ≤ Δ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hcΔ))
  have hsqΔ : Real.sqrt ‖b.j dd‖ ≤ Δ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hcΔ)))
  have hδ1Δ : δ1 ≤ Δ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hcΔ)))
  have hgmΔ : ∀ i'', gm i'' ≤ Δ := fun i'' => hgΔ (Sum.inl i'')
  have hδSΔ : ∀ ι i₀, δS ι i₀ ≤ Δ := fun ι i₀ => (le_max_left _ _).trans (hgΔ (Sum.inr (ι, i₀)))
  have hδ2Δ : ∀ ι i₀, δ2 ι i₀ ≤ Δ := fun ι i₀ => (le_max_right _ _).trans (hgΔ (Sum.inr (ι, i₀)))
  have heinj : Function.Injective e := fun i₁ i₂ h => M.ff.2.2.1 (by rw [← hVe i₁, ← hVe i₂, h])
  have hVinj : Function.Injective N.V := N.ff.2.2.1
  set cst : Pt (b.j c₀) →+ Pt E''.la.1 := pointCastParamHom hla.symm with hcst
  choose PB hPB using fun ι (Q : HPlace Ω F) => hPuE ι (Finsupp.single Q 1)
  let gI : ∀ ι, HPlace Ω (E ι) → HPlace Ω F := fun ι W =>
    if h : ∃ jw : Fin (rr + 1) × Ω, ‖b.j jw.2‖ < 1 ∧ W.1.comap (q ι).toRingHom = (X'.Q jw.1 jw.2).1
    then X'.Q h.choose.1 h.choose.2 else X'.Q 0 0
  have hgI : ∀ ι j w, j ∈ Dsc → ‖b.j w‖ < 1 → ∀ W ∈ (PB ι (X'.Q j w)).support,
      (gI ι W).1 = W.1.comap (q ι).toRingHom ∧ ∃ j'' w'', ‖b.j w''‖ < 1 ∧ gI ι W = X'.Q j'' w'' := by
    intro ι j w hj hw W hW
    obtain ⟨j'', w'', hw'', hc⟩ := hIm ι j hj w hw _ (hPB ι _) W hW
    have h : ∃ jw : Fin (rr + 1) × Ω, ‖b.j jw.2‖ < 1 ∧ W.1.comap (q ι).toRingHom = (X'.Q jw.1 jw.2).1 :=
      ⟨(j'', w''), hw'', hc⟩
    refine ⟨?_, h.choose.1, h.choose.2, h.choose_spec.1, ?_⟩
    · simp only [gI, dif_pos h]; exact h.choose_spec.2.symm
    · simp only [gI, dif_pos h]
  have hsmΔ : ∀ j, (X'.w j).1 ≠ i' → ∀ n, ‖S''.C.co (X'.ex (x - algebraMap Ω F cx)) j n‖ ≤ Δ ∧
      ‖S''.C.co (X'.ex (y - algebraMap Ω F cy)) j n‖ ≤ Δ := fun j hp n => by
    have hne : N.V (X'.w j).1 ≠ M.V i := fun h => hp (hVinj (h.trans hVi.symm))
    exact ⟨(hgm _ hne j rfl n).1.trans (hgmΔ _), (hgm _ hne j rfl n).2.trans (hgmΔ _)⟩
  have hD1 : ∀ ι i₀ j w, j ∈ Dsc → (X'.w j).1 = e i₀ → ‖b.j w‖ < 1 →
      pS ι i₀ j (b.j w) - ((l ^ m : ℕ) • divisorEval (fun W => imageReading X' pJ i' Pc (gI ι W)) (PB ι (X'.Q j w)) + cst (p₀ ι i₀)) ∈
        NearOriginSubgroup E''.la.1 Δ := by
    intro ι i₀ j w hj hpart hw
    obtain ⟨W, hOv, hW⟩ := hT0 i₀ j hj hpart w hw
    obtain ⟨pt, hpt, hQ⟩ := hNp i₀ W hW _ hOv ι _ (hPB ι _)
    obtain ⟨c1, c2, X1, Y1, hv1, hv2, hco, hd1, hd2⟩ := hQ
    have e1 : b.j c1 = S''.C.ev (X'.ex (x' ι i₀)) j (b.j w) :=
      (X'.pt j w hw).2.2.1 _ c1 (fun n hn => (hnpx' ι i₀ j hpart n hn).1) hv1
    have e2 : b.j c2 = S''.C.ev (X'.ex (y' ι i₀)) j (b.j w) :=
      (X'.pt j w hw).2.2.1 _ c2 (fun n hn => (hnpx' ι i₀ j hpart n hn).2) hv2
    obtain ⟨X2, Y2, hco2, hd3, hd4⟩ := hapS ι i₀ j hpart (b.j w) hw
    have hco' := (co_point_cast_iff hla.symm _ X1 Y1).2 hco
    have hn1 : ‖b.j (c1 : Ω)‖ ≤ 1 := (b.ok.2.2.1 _).1 c1.2
    have h1 := sub_mem_eb_of_coords_near hE hco2 hco' (u := b.j c1) (v := b.j c2) hn1 (by rw [e1]; exact hd3.trans (hδSΔ ι i₀))
      (hd1.trans hδΔ) (by rw [e2]; exact hd4.trans (hδSΔ ι i₀)) (hd2.trans hδΔ) hΔ0 hΔ
    have h2 : divisorEval (fun Q' => cst (pt Q')) (PB ι (X'.Q j w)) -
        divisorEval (fun W => imageReading X' pJ i' Pc (gI ι W)) (PB ι (X'.Q j w)) ∈ NearOriginSubgroup E''.la.1 Δ :=
      divisorEval_mod _ _ _ _ fun Q' hQ' => by
        obtain ⟨hg1, j'', w'', hw'', hg2⟩ := hgI ι j w hj hw Q' hQ'
        obtain ⟨d1, d2, X3, Y3, hv3, hv4, hco3, hd5, hd6⟩ := hpt Q' hQ'
        have hv3' : Val (gI ι Q') x d1 := (value_map_iff_value_comap (q ι) hg1.symm x d1).1 hv3
        have hv4' : Val (gI ι Q') y d2 := (value_map_iff_value_comap (q ι) hg1.symm y d2).1 hv4
        rw [hg2] at hv3' hv4' ⊢
        exact near_reading_of_near_values hL1 X' hE hnpxy hapJ hPc hΔ0 hΔ hδΔ hδJΔ (hYc.trans hsqΔ) hsmΔ j'' w'' hw'' d1 d2 X3 Y3 _
          hv3' hv4' ((co_point_cast_iff hla.symm _ X3 Y3).2 hco3) hd5 hd6 hM2
    have e3 : (pointCastParamHom hla.symm (l ^ m • (PB ι (X'.Q j w)).sum (fun Q' n => n • pt Q') + p₀ ι i₀) : Pt E''.la.1) =
        (l ^ m : ℕ) • divisorEval (fun Q' => cst (pt Q')) (PB ι (X'.Q j w)) + cst (p₀ ι i₀) := by
      rw [map_add, map_nsmul, hcst]
      congr 2
      unfold divisorEval
      rw [map_finsuppSum]
      simp only [map_zsmul]
    rw [pointCastParamHom_apply] at e3
    rw [e3] at h1
    have := add_mem h1 (AddSubgroup.nsmul_mem _ h2 (l ^ m))
    convert this using 1
    rw [smul_sub]; abel
  apply eq_zsmul_of_forall_gamma_at_sub_mem_eb hN2 E'' _ _ _ hΔ
  intro n
  obtain ⟨s, hs, hys⟩ := hrep n
  haveI : Nonempty (Fin M.n) := ⟨i⟩
  have hγL : E''.γ (E''.toSv.at ((∑ ι, ∑ i₀, cc ι • Js' ι i₀) z) n) =
      ∑ ι, cc ι • ∑ i₀, E''.γ (E''.toSv.at (Js' ι i₀ z) n) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, el_at_sum, el_at_zsmul]
    rw [gamma_map_sum E'' _ _ (fun ι _ => AddSubgroup.sum_mem _ fun i₀ _ => zsmul_mem (el_at_mem_G_one E'' _ n) _)]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [gamma_map_sum E'' _ _ (fun i₀ _ => zsmul_mem (el_at_mem_G_one E'' _ n) _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [gamma_map_zsmul E'' _ (el_at_mem_G_one E'' _ n)]
  rw [hγL]
  have hL : ((l : ℤ) ^ m) • E''.γ (E''.toSv.at (J' z') n) = (l ^ m : ℕ) • E''.γ (E''.toSv.at (J' z') n) := by
    rw [← natCast_zsmul]; push_cast; rfl
  rw [hL]
  exact traces_read_on_discClass hM2 X' p q cc a' ha' e heinj Dsc hDscE s hs pS (fun ι i₀ j hj => eq_zero_of_nr_of_part_ne (hNrS ι i₀) j hj)
    PB hPB gI hgI hDeg hPhE pJ (imageReading X' pJ i' Pc) (fun D hD hdeg => imageReading_psi hM2 X' hNrJ Pc D hD hdeg)
    (fun ι i₀ => cst (p₀ ι i₀)) m Δ hD1 (fun ι i₀ => E''.γ (E''.toSv.at (Js' ι i₀ z) n)) (E''.γ (E''.toSv.at (J' z') n))
    (y₁ n) hys (fun ι i₀ D hD hdeg hy => nearOriginSubgroup_mono₃ _ (hδ2Δ ι i₀) (hR2 ι i₀ n D hD hdeg hy))
    (fun D hD hdeg hy => nearOriginSubgroup_mono₃ _ hδ1Δ (hR1 n D hD hdeg hy))
end PadicSections.G.LocalCurveModels

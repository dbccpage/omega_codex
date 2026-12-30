import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.GaussPoint
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.DominatingModel
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem pullbacksEqualDegree_holds (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (h7 : M7) (hCn : ModelConstantsStatement) : PullbacksEqualDegree := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M k₁ r E _ _ p q cc a' i v c₀ c M' x y xc yc u x' y' m p₀ δ T₀ hA hS hk hs hc₀ hff hrel hδ hT₀ hL hMod hL' hR
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hκ : IsAlgClosed κ := b.ok.1.2.1
  have hF : IsFunField Ω F := M.ff.1
  have hN : ∀ ι, ∃ N : GaussModel b (E ι), N.t = p ι M.t := fun ι =>
    let ⟨N, hN, _⟩ := ((h0 l Ω (E ι)).2 κ b).2.2 (p ι M.t) (hff ι) (transcendental_algHom_apply (p ι) M.ff.2.1); ⟨N, hN⟩
  choose N hNt using hN
  have hpart : ∀ ι (j : Fin (N ι).n), ∃ j' : Fin M'.n, M'.V j' = ((N ι).V j).comap (q ι).toRingHom := by
    intro ι j
    have hG : LiesOverGaussPoint₂ b (p ι M.t) ((N ι).V j) := by rw [← hNt ι]; exact ((N ι).ff.2.2.2 _).2 ⟨j, rfl⟩
    exact hMod.2.1 ι _ hG
  choose j' hj' using hpart
  have hq : ∀ ι j, ∃ (q'' : M'.Fb (j' ι j) →ₐ[κ] (N ι).Fb j) (A : Set (HPlace κ ((N ι).Fb j))), A.Finite ∧
      ∀ W ∉ A, ∃ W' : HPlace κ (M'.Fb (j' ι j)), W.1.comap q''.toRingHom = W'.1 ∧ (N ι).Gd ⟨j, W⟩ ∧ M'.Gd ⟨j' ι j, W'⟩ ∧
        ∀ Q Q', (N ι).PlaceReducesTo₂ Q ⟨j, W⟩ → Q.1.comap (q ι).toRingHom = Q'.1 → M'.PlaceReducesTo₂ Q' ⟨j' ι j, W'⟩ := by
    intro ι j
    obtain ⟨q'', -, hq''⟩ := (h7 l Ω κ (E ι) b (N ι) F M' (q ι) j).2 (j' ι j) (hj' ι j).symm
    exact ⟨q'', _, Filter.eventually_cofinite.1 hq'', fun W hW => not_not.1 hW⟩
  choose qq A hAfin hAprop using hq
  let zq : ∀ ι j, HPlace κ ((N ι).Fb j) → HPlace κ (M'.Fb (j' ι j)) := fun ι j =>
    VBelowMap.placeBelowAlongEmbedding (M'.rd (j' ι j)).1 ((N ι).rd j).1 (qq ι j)
  have hpp : ∀ ι (j : Fin (N ι).n), ∃ i0 : Fin M.n, M.V i0 = ((N ι).V j).comap (p ι).toRingHom := by
    intro ι j
    have hG : LiesOverGaussPoint₂ b (p ι M.t) ((N ι).V j) := by rw [← hNt ι]; exact ((N ι).ff.2.2.2 _).2 ⟨j, rfl⟩
    exact (M.ff.2.2.2 _).1 (gs_comap_of_gs_map (p ι) hG)
  choose i0 hi0 using hpp
  have hpq : ∀ ι j, ∃ (Ap : Set (HPlace κ ((N ι).Fb j))), Ap.Finite ∧ ∀ W ∉ Ap, ∃ W' : HPlace κ (M.Fb (i0 ι j)),
      (N ι).Gd ⟨j, W⟩ ∧ M.Gd ⟨i0 ι j, W'⟩ ∧
        ∀ Q Q', (N ι).PlaceReducesTo₂ Q ⟨j, W⟩ → Q.1.comap (p ι).toRingHom = Q'.1 → M.PlaceReducesTo₂ Q' ⟨i0 ι j, W'⟩ := by
    intro ι j
    obtain ⟨q', -, hq'⟩ := (h7 l Ω κ (E ι) b (N ι) F M (p ι) j).2 (i0 ι j) (hi0 ι j).symm
    refine ⟨_, Filter.eventually_cofinite.1 hq', fun W hW => ?_⟩
    obtain ⟨W', -, hg1, hg2, hov⟩ := not_not.1 hW
    exact ⟨W', hg1, hg2, hov⟩
  choose Ap hApfin hApprop using hpq
  let Ex : ∀ ι j, Set (HPlace κ ((N ι).Fb j)) := fun ι j => A ι j ∪ Ap ι j
  have hEx : ∀ ι j, (Ex ι j).Finite := fun ι j => (hAfin ι j).union (hApfin ι j)
  let Tv : Set κ := ⋃ ι, ⋃ j, {cv | ∃ W ∈ Ex ι j, Val W ((N ι).red j (N ι).t) cv}
  have hTv : Tv.Finite := Set.finite_iUnion fun ι => Set.finite_iUnion fun j =>
    ((hEx ι j).biUnion fun W _ => (show {cv : κ | Val W ((N ι).red j (N ι).t) cv}.Subsingleton from
      fun c₁ h₁ c₂ h₂ => APEv.val_unique h₁ h₂).finite).subset (by rintro cv ⟨W, hW, hv⟩; exact Set.mem_biUnion hW hv)
  have hT' : {w : M.SpecialFibrePlace | M.red w.1 M.t ∉ w.2.1 ∨ ∃ cv ∈ Tv, Val w.2 (M.red w.1 M.t) cv}.Finite := by
    refine (Set.finite_iUnion fun j => (finite_places_pole_or_value_mem M j Tv hTv).image (Sigma.mk j)).subset ?_
    rintro ⟨j, W⟩ hw
    exact Set.mem_iUnion.2 ⟨j, W, hw, rfl⟩
  have hT : {w : M.SpecialFibrePlace | ¬ M.Gd w ∨ (M.red w.1 M.t ∉ w.2.1 ∨ ∃ cv ∈ Tv, Val w.2 (M.red w.1 M.t) cv)}.Finite :=
    ((h3 l Ω κ F b M).1.union hT').subset fun w hw => hw
  refine hT.subset ?_
  rintro ⟨i₀, W₀⟩ hw
  by_contra hwT
  apply hw
  have hgd : M.Gd ⟨i₀, W₀⟩ := by by_contra h; exact hwT (Or.inl h)
  have hwt : M.red i₀ M.t ∈ W₀.1 := by by_contra h; exact hwT (Or.inr (Or.inl h))
  have hwv : ∀ cv ∈ Tv, ¬ Val W₀ (M.red i₀ M.t) cv := fun cv hcv hv => hwT (Or.inr (Or.inr ⟨cv, hcv, hv⟩))
  obtain ⟨a, ha, hu⟩ := hgd.2
  obtain ⟨Q₀, hQ₀⟩ := ((h2 l Ω κ F b M).2.2 ⟨i₀, W₀⟩).1
  obtain ⟨d₀, -, hv₀⟩ := exists_val_param_of_ov M ⟨i₀, W₀⟩ hwt Q₀ hQ₀
  have hd₀ : b.r d₀ ∉ Tv := fun h => hwv _ h hv₀
  have hFib : ∀ ι, {wN : (N ι).SpecialFibrePlace | Val wN.2 ((N ι).red wN.1 (N ι).t) (b.r d₀)}.Finite := fun ι =>
    (Set.finite_iUnion fun j => ((finite_places_pole_or_value_mem (N ι) j {b.r d₀} (Set.finite_singleton _)).image (Sigma.mk j))).subset
      (by rintro ⟨j, W⟩ hW; exact Set.mem_iUnion.2 ⟨j, W, Or.inr ⟨b.r d₀, rfl, hW⟩, rfl⟩)
  have hoff : ∀ ι j W, Val W ((N ι).red j (N ι).t) (b.r d₀) → W ∉ Ex ι j := fun ι j W hv h =>
    hd₀ (Set.mem_iUnion.2 ⟨ι, Set.mem_iUnion.2 ⟨j, W, h, hv⟩⟩)
  have hDq : ∀ ι (j : Fin (N ι).n), ∃ D₁ : HDiv κ ((N ι).Fb j),
      (N ι).red j (p ι a) ≠ 0 → IsDivOf κ _ ((N ι).red j (p ι a)) D₁ := by
    intro ι j
    by_cases h : (N ι).red j (p ι a) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨D₁, hD₁⟩ := CapCntZ.div_exists ((N ι).rd j).1 h
      exact ⟨D₁, fun _ => hD₁⟩
  choose Dq hDq using hDq
  let ε : ∀ ι, (N ι).SpecialFibrePlace → ℤ := fun ι wN => if ∃ Q'' : HPlace Ω (E ι), (N ι).PlaceReducesTo₂ Q'' wN ∧
    M.PlaceReducesTo₂ (VBelowMap.placeBelowAlongEmbedding hF (hff ι) (p ι) Q'') ⟨i₀, W₀⟩ then Dq ι wN.1 wN.2 else 0
  have hdisc : ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W₀⟩ → ∀ ι (D' : HDiv Ω (E ι)), ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' →
      ∀ j W, Val W ((N ι).red j (N ι).t) (b.r d₀) →
        (D'.sum fun Q'' n => if (N ι).PlaceReducesTo₂ Q'' ⟨j, W⟩ then n else 0) = ε ι ⟨j, W⟩ := by
    intro Q hQ ι D' hD j W hWv
    have hWE := hoff ι j W hWv
    obtain ⟨W', hgN, -, hov⟩ := hApprop ι j W (fun h => hWE (Or.inr h))
    by_cases hc : ∃ Q'' : HPlace Ω (E ι), (N ι).PlaceReducesTo₂ Q'' ⟨j, W⟩ ∧ M.PlaceReducesTo₂ (VBelowMap.placeBelowAlongEmbedding hF (hff ι) (p ι) Q'') ⟨i₀, W₀⟩
    · have hε : ε ι ⟨j, W⟩ = Dq ι j W := if_pos hc
      rw [hε]
      obtain ⟨Q₁, hQ₁, hQ₁w⟩ := hc
      have hw' : (⟨i0 ι j, W'⟩ : M.SpecialFibrePlace) = ⟨i₀, W₀⟩ := by
        have h1' := hov Q₁ (VBelowMap.placeBelowAlongEmbedding hF (hff ι) (p ι) Q₁) hQ₁ rfl
        exact hgd.1 _ ((((h2 l Ω κ F b M).2.2 ⟨i₀, W₀⟩).2.1 _ _ hQ₁w).1 h1')
      have hi : i0 ι j = i₀ := congrArg Sigma.fst hw'
      obtain ⟨cQ, hcQ, -⟩ := hQ a ha
      obtain ⟨hred0, haV, hr, -, hg0⟩ := red_sub_const_eq_and_ne_zero M i₀ W₀ Q hQ a ha hu cQ hcQ
      have hV : M.V i₀ = ((N ι).V j).comap (p ι).toRingHom := by rw [← hi]; exact hi0 ι j
      have ha1 : (M.V i₀).valuation a = 1 := LtL_D1_PtA.val_one_of_red haV hred0
      have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at ha1; exact zero_ne_one ha1
      have hpa : ((N ι).V j).valuation (p ι a) = 1 := by
        rw [valuation_eq_one_iff_mem_and_inv_mem₁₆ _ ha0, hV, ValuationSubring.mem_comap, ValuationSubring.mem_comap] at ha1
        rw [valuation_eq_one_iff_mem_and_inv_mem₁₆ _ ((map_ne_zero (p ι)).2 ha0)]
        simpa [map_inv₀] using ha1
      have hpaV : p ι a ∈ (N ι).V j := (((N ι).V j).valuation_le_one_iff _).1 hpa.le
      have hredpa : (N ι).red j (p ι a) ≠ 0 := LtL_D1_PtA.red_ne_zero_of_val hpa
      have hcN : algebraMap Ω (E ι) cQ.1 ∈ (N ι).V j := LtL_D1_PtA.const_mem.2 cQ.2
      have hpg : p ι (a - algebraMap Ω F cQ.1) = p ι a - algebraMap Ω (E ι) cQ.1 := by
        rw [map_sub, AlgHom.commutes]
      have hredpg : (N ι).red j (p ι (a - algebraMap Ω F cQ.1)) = (N ι).red j (p ι a) := by
        rw [hpg, gaussModel_red_sub₃ (N ι) j hpaV hcN, red_c (N ι) j cQ, hr, map_zero, sub_zero]
      obtain ⟨Dg, hDg⟩ := CapCntZ.div_exists hF hg0
      have hloc := div_loc h1 h2 hCn M i₀ W₀ hgd Q hQ a ha hu cQ hcQ Dg hDg
      have hpg0 : p ι (a - algebraMap Ω F cQ.1) ≠ 0 := (map_ne_zero (p ι)).2 hg0
      obtain ⟨Ep, hEp⟩ := CapCntZ.div_exists (hff ι) hpg0
      have hcn := degree_over_good_disc_eq_order_red h1 h2 hCn (N ι) j W hgN _ hpg0 Ep hEp (Dq ι j)
        (by rw [hredpg]; exact hDq ι j hredpa) (by rw [hredpg]; exact hredpa)
      rw [← hcn]
      refine (finsupp_sum_ite_congr Ep D' _ fun Q'' hQ'' => divisor_sub_const_eq_pullback hΩ hF (hff ι) (p ι) Q _ Dg hDg D' Ep hD hEp Q'' ?_).symm
      refine hloc _ ?_
      have h4 := hov Q'' (VBelowMap.placeBelowAlongEmbedding hF (hff ι) (p ι) Q'') hQ'' rfl
      rwa [hw'] at h4
    · have hε : ε ι ⟨j, W⟩ = 0 := if_neg hc
      rw [hε]
      refine Finset.sum_eq_zero fun Q'' hQ'' => if_neg fun hQov => hc ⟨Q'', hQov, ?_⟩
      have hc1 := comap_eq_of_mem_support_pointPushforward hΩ hF (hff ι) (p ι) Q D' hD Q'' hQ''
      have e : VBelowMap.placeBelowAlongEmbedding hF (hff ι) (p ι) Q'' = Q := Subtype.ext hc1
      rw [e]; exact hQ
  have hall : ∀ Q, M.PlaceReducesTo₂ Q ⟨i₀, W₀⟩ → ∀ ι (D' : HDiv Ω (E ι)), ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) D' → ∀ w'' : M'.SpecialFibrePlace,
      (D'.sum fun Q' n => if ∃ P'' : HPlace Ω F, P''.1 = Q'.1.comap (q ι).toRingHom ∧ M'.PlaceReducesTo₂ P'' w'' then n else 0) =
      ∑ wN ∈ (hFib ι).toFinset, if M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w'' then ε ι wN else 0 := by
    intro Q hQ ι D' hD w''
    have hpt : ∀ Q' ∈ D'.support, ∃ wN ∈ (hFib ι).toFinset, (N ι).PlaceReducesTo₂ Q' wN ∧
        (∀ wN' ∈ (hFib ι).toFinset, (N ι).PlaceReducesTo₂ Q' wN' → wN' = wN) ∧
        ((∃ P'' : HPlace Ω F, P''.1 = Q'.1.comap (q ι).toRingHom ∧ M'.PlaceReducesTo₂ P'' w'') ↔
          M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w'') := by
      intro Q' hQ'
      have hc1 := comap_eq_of_mem_support_pointPushforward hΩ hF (hff ι) (p ι) Q D' hD Q' hQ'
      obtain ⟨c1, hcQ, hcW⟩ := exists_val_param_of_ov M ⟨i₀, W₀⟩ hwt Q hQ
      have hcv : b.r c1 = b.r d₀ := APEv.val_unique hcW hv₀
      have hcQ' : Val Q' (N ι).t c1.1 := by rw [hNt ι]; exact place_value_of_comap (p ι) Q Q' hc1 hcQ
      obtain ⟨⟨j, W⟩, hwN⟩ := (h2 l Ω κ (E ι) b (N ι)).2.1 Q'
      obtain ⟨-, hvN⟩ := red_param_mem_and_val_of_ov (N ι) ⟨j, W⟩ Q' hwN c1 hcQ'
      rw [hcv] at hvN
      have hWE := hoff ι j W hvN
      obtain ⟨W', hW', hgN, -, hovq⟩ := hAprop ι j W (fun h => hWE (Or.inl h))
      have hWz : W' = zq ι j W := Subtype.ext hW'.symm
      subst hWz
      refine ⟨⟨j, W⟩, (hFib ι).mem_toFinset.2 hvN, hwN, fun wN' _ hov' =>
        hgN.1 _ ((((h2 l Ω κ (E ι) b (N ι)).2.2 ⟨j, W⟩).2.1 _ _ hwN).1 hov'), ?_⟩
      have hP := hovq Q' (VBelowMap.placeBelowAlongEmbedding hF (hff ι) (q ι) Q') hwN rfl
      constructor
      · rintro ⟨P'', hP'', hPw⟩
        have e : P'' = VBelowMap.placeBelowAlongEmbedding hF (hff ι) (q ι) Q' := Subtype.ext hP''
        rw [e] at hPw
        exact (((h2 l Ω κ F b M').2.2 _).2.1 _ _ hP).1 hPw
      · intro hs
        exact ⟨_, rfl, (((h2 l Ω κ F b M').2.2 _).2.1 _ _ hP).2 hs⟩
    calc (D'.sum fun Q' n => if ∃ P'' : HPlace Ω F, P''.1 = Q'.1.comap (q ι).toRingHom ∧ M'.PlaceReducesTo₂ P'' w'' then n else 0)
        = D'.sum fun Q' n => ∑ wN ∈ (hFib ι).toFinset, if (N ι).PlaceReducesTo₂ Q' wN then
            (if M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w'' then n else 0) else 0 := by
          refine Finsupp.sum_congr fun Q' hQ' => ?_
          obtain ⟨wN, hwF, hov, huniq, hiff⟩ := hpt Q' hQ'
          rw [Finset.sum_eq_single wN (fun wN' hw' hne => if_neg fun h => hne (huniq wN' hw' h))
            (fun h => absurd hwF h), if_pos hov]
          by_cases hs : M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w''
          · rw [if_pos (hiff.2 hs), if_pos hs]
          · rw [if_neg (fun h => hs (hiff.1 h)), if_neg hs]
      _ = ∑ wN ∈ (hFib ι).toFinset, D'.sum fun Q' n => if (N ι).PlaceReducesTo₂ Q' wN then
            (if M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w'' then n else 0) else 0 := by
          unfold Finsupp.sum; exact Finset.sum_comm
      _ = ∑ wN ∈ (hFib ι).toFinset, if M'.SameChartValues ⟨j' ι wN.1, zq ι wN.1 wN.2⟩ w'' then ε ι wN else 0 := by
          refine Finset.sum_congr rfl fun wN hwN => ?_
          obtain ⟨j, W⟩ := wN
          have hv := (hFib ι).mem_toFinset.1 hwN
          by_cases hs : M'.SameChartValues ⟨j' ι j, zq ι j W⟩ w''
          · rw [if_pos hs, ← hdisc Q hQ ι D' hD j W hv]
            exact Finsupp.sum_congr fun Q' _ => by simp only [if_pos hs]
          · rw [if_neg hs]
            exact Finset.sum_eq_zero fun Q' _ => by simp only [if_neg hs, ite_self]
  intro Q Q₀' hQ hQ₀' ι D' D₀ hD hD₀ w''
  rw [hall Q hQ ι D' hD w'', hall Q₀' hQ₀' ι D₀ hD₀ w'']
end PadicSections.G.LocalCurveModels

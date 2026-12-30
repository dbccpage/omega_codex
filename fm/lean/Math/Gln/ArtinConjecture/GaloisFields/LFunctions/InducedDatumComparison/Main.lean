import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.GammaProductEstimate
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.TwistExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.LandauConvergence
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.tacticAnalysis false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj ArtinGaloisProofs.TowerRankinSelbergBounds

theorem ArtinGalois.EN.inducedEqOfPairZeroReduction_holds : ArtinGalois.EN.InducedEqOfPairZeroReduction := by
  intro hMain hBase htemperedMember hLandau hOrders hApprox hLimit hMoments hA13 hOftenGoodOfHypothesis hGE hInducedContinuationUnderHyp
  intro k k' L K _ _ _ hS hBF hH B hB
  have hInducedPairContinuation := hInducedContinuationUnderHyp k k' L K hS hBF hH B hB
  letI : Algebra k K := ArtinGalois.alg (hS.le1.trans hS.le2)
  show ∀ S : RamanujanSelberg.RealIsobaricSum k, IsSum S → Pair (ind k (cuspFormDatum B) - isobaricSumDatum S) (ind k (cuspFormDatum B) - isobaricSumDatum S) 0 →
    EqAtAlmostAllPlaces (ind k (cuspFormDatum B)) (isobaricSumDatum S)
  intro S hSum hP
  haveI : NumberField L := { to_finiteDimensional := hS.fin }
  by_contra hne
  obtain ⟨β₀, hβ₀, hsum₀⟩ := landau_step hMain.orth hBase.adj hLandau hOrders B hB hInducedPairContinuation S hSum hP
  obtain ⟨ϑ, hϑ, Cb, hCb, hbd⟩ := bd_step hMain.lrs B hB S hSum
  have hS0 := setting_self k
  obtain ⟨P, Sig, hPp, hSig, ⟨T₀, hT₀B, hT₀S⟩, hTi⟩ := sig_step k k' L K hS hS0 B hB S hSum
  choose T hTB hTS using hTi
  have hPi : ∀ v m, isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := fun v m => by
    simp [isobaricSumDatum, hSum.1 _]
  set Δ : Dat k := fun v m => if v ∈ Sig then 0 else ind k (cuspFormDatum B) v m - isobaricSumDatum S v m with hΔdef
  set β : ℝ := min (min β₀ (ϑ / 8)) (1 / 4) with hβdef
  have hβpos : 0 < β := lt_min (lt_min hβ₀ (by linarith)) (by norm_num)
  have hβ8 : 8 * β ≤ ϑ := by
    have : β ≤ ϑ / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβ4 : β ≤ 1 / 4 := min_le_right _ _
  have hsumΔ : Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖ :=
    summable_norm_term_off_finset Sig _ ((min_le_left _ _).trans (min_le_left _ _)) hsum₀
  have hbΔ : ∀ v m, 0 < m → ‖Δ v m‖ ≤ (Cb * (1 + S.r)) * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
    intro v m hm
    have hq := qpos v
    simp only [hΔdef]
    split_ifs
    · simp only [norm_zero]; positivity
    rw [hPi]
    calc ‖ind k (cuspFormDatum B) v m - ∑ i, cuspFormDatum (S.f i) v m‖
        ≤ ‖ind k (cuspFormDatum B) v m‖ + ∑ i, ‖cuspFormDatum (S.f i) v m‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ Cb * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) + ∑ _i : Fin S.r, Cb * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) :=
          add_le_add (hbd v m hm).1 (Finset.sum_le_sum fun i _ => (hbd v m hm).2 i)
      _ = _ := by simp; ring
  have hBdΔ : Bd ϑ Δ := ⟨_, hbΔ⟩
  set C'n : ℕ := T₀.d * Module.finrank ℚ k + ∑ i, (T i).d * Module.finrank ℚ k with hC'n
  obtain ⟨A₀, hA₀⟩ := hApprox β (C'n : ℝ) hβpos hβ4 (Nat.cast_nonneg _)
  set A : ℕ := ⌈A₀⌉₊ + 1 with hAdef
  have hAge : (A : ℝ) ≥ A₀ := by
    have := Nat.le_ceil A₀
    simp only [hAdef, Nat.cast_add, Nat.cast_one]; linarith
  have hAp := hA₀ A hAge
  obtain ⟨N₀, hN₀⟩ := hMoments k hBF Δ ϑ β A hβpos hβ8 hBdΔ hsumΔ (by omega)
  have hOG := hOftenGoodOfHypothesis k k' L K hS hBF hH T₀
  obtain ⟨N, hNge, hNp, hTw⟩ := hOG (max N₀ (∑ i, (T i).d + 1))
  obtain ⟨g₀, hg₀⟩ := hN₀ N (le_of_max_le_left hNge)
  obtain ⟨Tw, hTwN, hgap, c₀, hc₀C, hc₀d, δ, hδ, x₀, hx₀⟩ := hTw g₀
  have hdlt : ∀ i, (T i).d < Tw.N := by
    intro i
    have h1 : (T i).d ≤ ∑ j, (T j).d := Finset.single_le_sum (f := fun j => (T j).d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := le_of_max_le_right hNge
    omega
  have hA13i : ∀ i, ∃ c : GoodnessConstants, c.C₀ = (T i).d * Module.finrank ℚ k ∧ c.d = (T i).d ∧ ∃ e₁ : ℕ, ∀ e ≥ e₁,
      ∀ t ∈ Tw.Floor e, Good Tw.toTower (T i).Sig (T i).φd c e t := by
    intro i
    obtain ⟨c, h1, h2, e₁, he⟩ := hA13 k k k k hS0 (T i) Tw hBF (hdlt i)
    refine ⟨c, h1, h2, e₁, fun e he' t ht => he e he' t ht (weakBaseChangeDatum_self Tw ht _) ?_⟩
    intro M _ hM hL
    obtain rfl : M = k := le_antisymm hL.2.1 hM
    exact weakBaseChangeDatum_self Tw ht _
  choose ci hciC hcid e₁ he₁ using hA13i
  set dat : Option (Fin S.r) → Dat k := fun ι => ι.elim T₀.φd (fun i => (T i).φd) with hdat
  set c : Option (Fin S.r) → GoodnessConstants := fun ι => ι.elim c₀ ci with hcdef
  have hdatS : ∀ i v m, dat (some i) v m = cuspFormDatum (S.f i) v m := by
    intro i v m
    simp only [hdat, Option.elim, Twist.φd]
    rw [ind_triv (alg_self_id _), hTB]
  have hdat0 : ∀ v m, dat none v m = ind k (cuspFormDatum B) v m := by
    intro v m
    simp only [hdat, Option.elim, Twist.φd, hT₀B]
  have hΔeq : ∀ w, w ∉ Sig → ∀ m, 0 < m → Δ w m = dat none w m - ∑ i, dat (some i) w m := by
    intro w hw m _
    simp only [hΔdef, if_neg hw, hdat0, hdatS, hPi]
  have hΔS : ∀ w ∈ Sig, ∀ m, Δ w m = 0 := fun w hw m => by simp only [hΔdef, if_pos hw]
  have hq12 : ∀ (v : RamanujanSelberg.Pl k) (m : ℕ), RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) ≤ RamanujanSelberg.q v ^ ((m : ℝ) / 2) := by
    intro v m
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ v).le ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  set Cb' : ℝ := Cb * (1 + S.r) with hCb'
  have hCb'0 : 0 ≤ Cb' := by positivity
  have hb : ∀ ι w m, 0 < m → ‖dat ι w m‖ ≤ Cb' * RamanujanSelberg.q w ^ ((m : ℝ) / 2) := by
    intro ι w m hm
    have hq := qpos w
    have h1 : Cb * RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * m) ≤ Cb' * RamanujanSelberg.q w ^ ((m : ℝ) / 2) := by
      refine mul_le_mul ?_ (hq12 w m) (by positivity) hCb'0
      have : (0 : ℝ) ≤ S.r := Nat.cast_nonneg S.r
      nlinarith
    cases ι with
    | none => rw [hdat0]; exact (hbd w m hm).1.trans h1
    | some i => rw [hdatS]; exact ((hbd w m hm).2 i).trans h1
  have hbΔ' : ∀ w m, 0 < m → ‖Δ w m‖ ≤ Cb' * RamanujanSelberg.q w ^ ((m : ℝ) / 2) := fun w m hm =>
    (hbΔ w m hm).trans (mul_le_mul_of_nonneg_left (hq12 w m) hCb'0)
  have hCsum : ((∑ ι, (c ι).C₀ : ℕ) : ℝ) = (C'n : ℝ) := by
    congr 1
    rw [Fintype.sum_option]
    simp only [hcdef, Option.elim, hc₀C, hciC, hC'n]
  choose pc hpc using fun w : RamanujanSelberg.Pl k => exists_char w
  set PT : Finset ℕ := P ∪ Tw.S.image pc with hPT
  have hPTp : ∀ p ∈ PT, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hPp p h
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 h; exact (hpc w).1
  have hEfin := over_finite (F := k) PT hPTp
  obtain ⟨w₀, hw₀E, m₀, hm₀, hw₀⟩ := exists_bad _ hEfin _ _ hne
  have hw₀Sig : w₀ ∉ Sig := by
    intro h
    obtain ⟨p, hp, hpw⟩ := (hSig w₀).1 h
    exact hw₀E ⟨p, Finset.mem_union_left _ hp, hpw⟩
  have hw₀S : w₀ ∉ Tw.S := by
    intro h
    exact hw₀E ⟨pc w₀, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hpc w₀).2⟩
  have hΔw₀ : Δ w₀ m₀ ≠ 0 := by
    simp only [hΔdef, if_neg hw₀Sig]
    exact sub_ne_zero.2 hw₀
  set n₀ : ℕ := Ideal.absNorm w₀.asIdeal ^ m₀ with hn₀def
  have hn₀2 : 2 ≤ n₀ := by
    have h2 := DirichletSeriesPositivity.two_le_norm k w₀
    calc 2 ≤ Ideal.absNorm w₀.asIdeal := h2
      _ ≤ _ := Nat.le_self_pow hm₀.ne' _
  have hn₀ : ∀ p : ℕ, p.Prime → (∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) →
      ∀ a : ℕ, p ^ a ≠ n₀ := by
    rintro p hp ⟨w, hw, hpw⟩ a ha
    have hpPT : p ∈ PT := by
      rcases hw with hw | hw
      · have := char_unique w hp (hpc w).1 hpw (hpc w).2
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, this.symm⟩)
      · obtain ⟨p', hp', hpw'⟩ := (hSig w).1 hw
        have := char_unique w hp (hPp p' hp') hpw hpw'
        exact Finset.mem_union_left _ (this ▸ hp')
    have hmem : ((p : 𝓞 k)) ^ a ∈ w₀.asIdeal := by
      have : ((n₀ : ℕ) : 𝓞 k) ∈ w₀.asIdeal := by
        rw [hn₀def, Nat.cast_pow]
        exact Ideal.pow_mem_of_mem _ (Ideal.absNorm_mem _) _ hm₀
      rw [← ha, Nat.cast_pow] at this
      exact this
    have hp0 : (p : 𝓞 k) ∈ w₀.asIdeal := w₀.isPrime.mem_of_pow_mem _ hmem
    exact hw₀E ⟨p, hpPT, hp0⟩
  set Ty : Finset (Option (Fin S.r) → Multiset ℂ) := Fintype.piFinset fun ι => (c ι).Gs with hTy
  set δM : ℝ := δ / (Ty.card + 1) with hδM
  have hδM0 : 0 < δM := div_pos hδ (by positivity)
  obtain ⟨CM, cM, hcM, e₀, hmom⟩ := hg₀ Tw hTwN hgap δM hδM0 w₀ m₀ hw₀S hm₀ hΔw₀
  have hqn : RamanujanSelberg.q w₀ ^ m₀ = ((n₀ : ℕ) : ℝ) := by
    simp only [hn₀def, RamanujanSelberg.q, Nat.cast_pow]
  set E0 : ℕ := e₀ + ∑ i, e₁ i with hE0
  have hgood : ∀ x : ℕ, ∃ e ≥ x, ∃ t t' : Tw.Dat, (∀ w, ∀ z ∈ t w, ‖z‖ = 1) ∧ (∀ w, ∀ z ∈ t' w, ‖z‖ = 1) ∧
      (∀ w, (t w).card = Tw.N) ∧ (∀ w, (t' w).card = Tw.N) ∧
      (∀ ι, ∃ μ, GoodMu Tw.toTower Sig (dat ι) (c ι) e t μ ∧ GoodMu Tw.toTower Sig (dat ι) (c ι) e t' μ) ∧
      (∀ u : ℂ, -β / 2 ≤ u.re → ‖hd Tw.toTower Δ (Tw.X e ^ ((A : ℝ) / 2)) t t' u‖ ≤ CM * (1 + ‖u‖)) ∧
      cM ≤ ‖coN Tw.toTower Δ t t' (n₀ : ℝ)‖ := by
    intro x
    obtain ⟨e, hxe, -, hdens⟩ := hx₀ (max (x : ℝ) (max x₀ (E0 : ℝ))) (le_max_of_le_right (le_max_left _ _))
    have hex : x ≤ e := by exact_mod_cast (le_max_left _ _).trans hxe
    have heE : E0 ≤ e := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hxe
    have he₀ : e₀ ≤ e := le_trans (Nat.le_add_right _ _) heE
    have he₁' : ∀ i, e₁ i ≤ e := fun i => le_trans (le_trans
      (Finset.single_le_sum (f := e₁) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)) heE
    refine ⟨e, hex, ?_⟩
    set Gs := {t ∈ Tw.Floor e | Good Tw.toTower T₀.Sig T₀.φd c₀ e t} with hGs
    have hParameterPos : 0 < Tw.T e := Finset.prod_pos fun w _ => pow_pos (qpos w) _
    have hVpos : 0 < δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) := mul_pos hδ (Real.rpow_pos_of_pos hParameterPos _)
    have hncard : 0 < Gs.ncard := by
      have := hVpos.trans_le hdens
      exact_mod_cast this
    have hfin : Gs.Finite := Set.finite_of_ncard_pos hncard
    set G := hfin.toFinset with hG
    have hGcard : (Gs.ncard : ℝ) = G.card := by rw [Set.ncard_eq_toFinset_card Gs hfin]
    have hmemG : ∀ t ∈ G, t ∈ Tw.Floor e ∧ Good Tw.toTower T₀.Sig T₀.φd c₀ e t := fun t ht =>
      (Set.Finite.mem_toFinset hfin).1 ht
    have hμ : ∀ t ∈ G, ∀ ι, ∃ μ, GoodMu Tw.toTower Sig (dat ι) (c ι) e t μ := by
      intro t ht ι
      cases ι with
      | none =>
        have h := (hmemG t ht).2
        rw [hT₀S] at h
        exact (good_iff _ _ _ _ _ _).1 h
      | some i =>
        have h := he₁ i e (he₁' i) t (hmemG t ht).1
        rw [hTS] at h
        exact (good_iff _ _ _ _ _ _).1 h
    choose! f hf using hμ
    have hfTy : ∀ t ∈ G, f t ∈ Ty := by
      intro t ht
      rw [hTy, Fintype.mem_piFinset]
      intro ι
      obtain ⟨_, _, _, _, _, _, _, _, h1, _⟩ := hf t ht ι
      exact h1
    have hGne : G.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < G.card := by rw [← hGcard]; exact_mod_cast hncard
      exact_mod_cast this
    have hTyne : Ty.Nonempty := by
      obtain ⟨t, ht⟩ := hGne; exact ⟨f t, hfTy t ht⟩
    have hTypos : (0 : ℝ) < Ty.card := by exact_mod_cast hTyne.card_pos
    obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (b := (G.card : ℝ) / Ty.card)
      hfTy hTyne (by rw [nsmul_eq_mul, mul_div_cancel₀ _ hTypos.ne'])
    set 𝒢 := G.filter (fun t => f t = y) with h𝒢
    have h𝒢F : (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e := fun t ht =>
      (hmemG t (Finset.mem_filter.1 ht).1).1
    have h𝒢c : δM * Vol Tw e ≤ 𝒢.card := by
      refine le_trans ?_ hy
      have hV : Vol Tw e = Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) := by
        simp only [Vol]
      rw [hδM, hV, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hTypos]
      calc δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) * Ty.card
          ≤ G.card * Ty.card := by rw [← hGcard]; exact mul_le_mul_of_nonneg_right hdens hTypos.le
        _ ≤ G.card * (Ty.card + 1) := by nlinarith [(Nat.cast_nonneg G.card : (0 : ℝ) ≤ G.card)]
    obtain ⟨t, ht, t', ht', hbound, hco⟩ := hmom e he₀ 𝒢 h𝒢F h𝒢c
    have htG := Finset.mem_filter.1 ht
    have htG' := Finset.mem_filter.1 ht'
    have htF := (hmemG t htG.1).1
    have htF' := (hmemG t' htG'.1).1
    refine ⟨t, t', htemperedMember k Tw e t htF, htemperedMember k Tw e t' htF', floor_card Tw htF, floor_card Tw htF', ?_, hbound, ?_⟩
    · intro ι
      refine ⟨y ι, ?_, ?_⟩
      · have := hf t htG.1 ι; rwa [htG.2] at this
      · have := hf t' htG'.1 ι; rwa [htG'.2] at this
    · rw [hqn] at hco; exact hco
  exact core Tw.toTower Sig dat Δ hΔeq hΔS Cb' hCb'0 hb hbΔ' c β hβpos A (by rw [hCsum]; exact hAp) (by omega) hLimit n₀ hn₀2
    hn₀ CM cM hcM hgood

import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.SystemExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par ArtinGaloisProofs.a12_l1d
open LocalCorrespondence (lf)

theorem ArtinGalois.BaseChangeLemmaOfInputs.pairSeries_bound_holds : ArtinGalois.BaseChangeLemmaOfInputs.FamilyConvexityOfNearParameter := by
  intro hN hT _ hL1 k _ _ k' L K _ _ hS T gc _ R
  obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
  obtain ⟨C₀, hC₀⟩ := hL1 a ε r hr k R
  refine ⟨max C₀ 0 + 2 * (R * R : ℕ), fun Tw n σ hσ => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hC₀ σ hσ
  refine ⟨max c₀ 0 * ∏ w ∈ Tw.S, ((lf w).q : ℝ) ^ (2 * σ * (R * R : ℕ)), fun π π' hπ hπ' => ?_⟩
  change π.out.1.n ≤ R at hπ
  change π'.out.1.n ≤ R at hπ'
  have hf := π.out.2
  have hg := π'.out.2
  generalize ef : π.out.1 = f at hπ hf
  generalize eg : π'.out.1 = g at hπ' hg
  obtain ⟨η, E, Φ, B, G, hη, hloc, hG⟩ := loc_ex hT hN hr R hf hg hπ hπ'
  obtain ⟨ηf, Ef, Φf, Bf, Gf, hηf, hlf, -⟩ := loc_ex hT hN hr R hf hf hπ hπ
  obtain ⟨ηg, Eg, Φg, Bg, Gg, -, hlg, -⟩ := loc_ex hT hN hr R hg hg hπ' hπ'
  have hδ : ∀ z : ℂ, z ^ δ f g = if π = π' then z else 1 := fun z => by
    have hiff : π = π' ↔ ArtinGalois.Pair.Near f g := by
      rw [← ef, ← eg]
      exact Quotient.out_equiv_out.symm
    by_cases h : π = π'
    · simp [δ, hiff.1 h, h]
    · simp [δ, mt hiff.2 h, h]
  refine ⟨fun z => E (1 + z) * (∏ w ∈ Tw.S, pol (projectionDatum (ArtinGalois.PW.roots f w) (ArtinGalois.PW.roots g w)) (uq w (1 + z))) *
    ∏ w ∈ B, pol (G w) (uq w (1 + z)), ⟨?_, fun z hz => ?_⟩, fun z hz hz1 => ?_⟩
  · refine ((hloc.fin.1.comp (differentiable_id.const_add 1)).mul (Differentiable.fun_finsetProd fun w _ => pol_diff _ w)).mul
      (Differentiable.fun_finsetProd fun w _ => pol_diff _ w)
  · have hs : 1 < (1 + z).re := by simpa using hz
    show E (1 + z) * _ * _ = _
    rw [hloc.euler hs (summable_pair hlf hlg hs) Tw.S, add_sub_cancel_left, hδ]
    unfold ArtinGalois.AW.Places.D
    have h := pairSeries_eq_eulerSeries T Tw n gc π π' z
    rw [ef, eg] at h
    exact congrArg (fun t => (if π = π' then z else 1) * exp t) h.symm
  · have hq1 : ∀ w : RamanujanSelberg.Pl k, (1 : ℝ) ≤ ((lf w).q : ℝ) := fun w => (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)).le
    have hσ0 : (0 : ℝ) ≤ 2 * σ * (R * R : ℕ) := by positivity
    have hle : ∀ w, ∀ c ∈ rt (η.fin w) (Φ w), ‖c‖ ≤ ((lf w).q : ℝ) := fun w c hc =>
      (hloc.bd w c hc).trans ((Real.rpow_le_rpow_of_exponent_le (hq1 w) hloc.lt.le).trans (le_of_eq (Real.rpow_one _)))
    have hcard : ∀ w, (projectionDatum (ArtinGalois.PW.roots f w) (ArtinGalois.PW.roots g w)).card ≤ R * R := fun w => by
      obtain ⟨-, hd⟩ := ArtinGaloisProofs.a12_ht.rankinSelberg_gd_and_rank_le hT hr hf.1 hg.1 hπ hπ' hη
      exact ((Multiset.card_le_card (pairProducts_le_frobeniusRoots hT hN hr hf.1 hg.1 hη (hloc.frob w)).1).trans (card_frobeniusRoots_le _ _)).trans (hd ⟨w⟩)
    have b1 : ‖∏ w ∈ Tw.S, pol (projectionDatum (ArtinGalois.PW.roots f w) (ArtinGalois.PW.roots g w)) (uq w (1 + z))‖ ≤
        ∏ w ∈ Tw.S, ((lf w).q : ℝ) ^ (2 * σ * (R * R : ℕ)) := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => pol_bound hσ (hcard w)
        (fun c hc => hle w c (by rw [hloc.eq]; exact Multiset.mem_add.2 (Or.inl hc))) hz
    have hfin : ∀ h : RamanujanSelberg.Form k, ∀ φ, OfForm r h φ → {w : RamanujanSelberg.Pl k | ¬ ArtinGalois.Aut.Unr w h.φ}.Finite := fun h φ hφ =>
      Filter.eventually_cofinite.1 (φ.unr.mono fun w hw => ((hN a ε r hr k h φ hφ).2.2.1 w).1 hw)
    have hη' := hη
    obtain ⟨φ, ψ, ψ', hφ, hψ, -⟩ := hη'
    have hc1 : 1 ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g :=
      one_le_mul_of_one_le_of_one_le (ArtinGaloisProofs.a12_ht.cond_one_le f) (ArtinGaloisProofs.a12_ht.cond_one_le g)
    have hQ : AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (2 + ‖z‖) :=
      le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg z])
    have hQ1 : 1 ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (2 + ‖z‖) := hc1.trans hQ
    have b2 : ‖∏ w ∈ B, pol (G w) (uq w (1 + z))‖ ≤
        (AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (2 + ‖z‖)) ^ (2 * σ * (R * R : ℕ)) := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => pol_bound hσ (hG w)
        (fun c hc => hle w c (by rw [hloc.eq]; exact Multiset.mem_add.2 (Or.inr hc))) hz).trans ?_
      rw [Real.finsetProd_rpow _ _ fun w _ => Nat.cast_nonneg _]
      refine Real.rpow_le_rpow (by positivity) ((bad_cond hT hf.1 hg.1 hloc.bad (hfin f φ hφ) (hfin g ψ hψ)).trans hQ) hσ0
    have b0 : ‖E (1 + z)‖ ≤ max c₀ 0 * (AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g * (2 + ‖z‖)) ^ (max C₀ 0 * σ) := by
      have h := hc₀ f g η E hf hg hπ hπ' hη hloc.fin (1 + z) (by simp; linarith) (by simp; linarith)
      rw [add_sub_cancel_left] at h
      refine h.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hQ1
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) (Real.rpow_nonneg (by linarith) _) (le_max_right _ _))
    show _ ≤ _ * (AutomorphicAnalyticInputs.cond π.out.1 * AutomorphicAnalyticInputs.cond π'.out.1 * (2 + ‖z‖)) ^ ((max C₀ 0 + 2 * (R * R : ℕ)) * σ)
    rw [ef, eg, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul b0 b1 (norm_nonneg _) (by positivity)) b2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show (max C₀ 0 + 2 * ((R * R : ℕ) : ℝ)) * σ = max C₀ 0 * σ + 2 * σ * (R * R : ℕ) by ring,
      Real.rpow_add (by linarith)]
    ring

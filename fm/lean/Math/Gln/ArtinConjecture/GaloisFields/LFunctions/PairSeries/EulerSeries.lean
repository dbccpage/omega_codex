import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerIdentity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par
open LocalCorrespondence (lf WD)

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem loc_ex (hT : Tree) (hN : ArtinGalois.BaseChangeIntermediate.NearPar) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (R : ℕ) {f g : RamanujanSelberg.Form k} (hf : IsNormalizedForm f)
    (hg : IsNormalizedForm g) (hfR : f.n ≤ R) (hgR : g.n ≤ R) :
    ∃ η E Φ B G, IsRankinSelbergFamily r f g η ∧ Loc f g η E Φ (1 - 2 / ((R : ℝ) ^ 2 + 1)) B G ∧ ∀ w, (G w).card ≤ R * R := by
  obtain ⟨η, E, hη, hE⟩ := exists_rankinSelbergFamily hT hL f g hf hg
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
  obtain ⟨hGd, hdim⟩ := ArtinGaloisProofs.a12_ht.rankinSelberg_gd_and_rank_le hT hL hf.1 hg.1 hfR hgR hη
  have hfin : {w : RamanujanSelberg.Pl k | ¬ (Aut.Unr w f.φ ∧ Aut.Unr w g.φ)}.Finite := by
    obtain ⟨φ, ψ, ψ', hφ, hψ, -⟩ := hη
    have h := ((φ.unr.mono fun w hw => ((hN a ε r hL k f φ hφ).2.2.1 w).1 hw).and
      (ψ.unr.mono fun w hw => ((hN a ε r hL k g ψ hψ).2.2.1 w).1 hw))
    exact Filter.eventually_cofinite.1 h
  let G : RamanujanSelberg.Pl k → Multiset ℂ := fun w => rt (η.fin w) (Φ w) - projectionDatum (PW.roots f w) (PW.roots g w)
  have hle := fun w => pairProducts_le_frobeniusRoots hT hN hL hf.1 hg.1 hη (hΦ w)
  refine ⟨η, E, Φ, hfin.toFinset, G, hη, ⟨hE, hΦ, sub_lt_self _ (by positivity), fun w => ?_, fun w c hc => ?_,
    fun w hw => ?_, fun w hw => hfin.mem_toFinset.1 hw⟩, fun w => ?_⟩
  · exact (add_tsub_cancel_of_le (hle w).1).symm
  · obtain ⟨v, hv, hv0, he⟩ := exists_eigenvector_of_mem_frobeniusRoots _ _ hc
    exact ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le (hGd w _ (hΦ w)) hv0 ((mem_inertiaInvariantKernel_iff _ _).1 hv).2 he
  · simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hw
    show _ - _ = 0
    rw [(hle w).2 hw.1 hw.2, tsub_self]
  · exact (Multiset.card_le_card tsub_le_self).trans ((card_frobeniusRoots_le _ _).trans (hdim ⟨w⟩))

theorem q_eq (w : RamanujanSelberg.Pl k) : RamanujanSelberg.q w = ((lf w).q : ℝ) ∧ (lf w).q = Ideal.absNorm w.asIdeal := ⟨rfl, rfl⟩

theorem pol_diff (M : Multiset ℂ) (w : RamanujanSelberg.Pl k) : Differentiable ℂ fun z => pol M (uq w (1 + z)) := by
  induction M using Multiset.induction_on with
  | empty => simpa [pol] using differentiable_const (1 : ℂ)
  | cons c M ih =>
    simp only [pol, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    refine Differentiable.mul (Differentiable.const_sub (Differentiable.mul_const ?_ _) _) ih
    have hq : ((lf w).q : ℂ) ≠ 0 := by
      have := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)
      exact_mod_cast (by linarith : ((lf w).q : ℝ) ≠ 0)
    exact Differentiable.const_cpow (differentiable_id.const_add 1).neg (Or.inl hq)

theorem pol_bound {M : Multiset ℂ} {w : RamanujanSelberg.Pl k} {σ : ℝ} {d : ℕ} (hσ : 1 ≤ σ) (hd : M.card ≤ d)
    (hM : ∀ c ∈ M, ‖c‖ ≤ ((lf w).q : ℝ)) {z : ℂ} (hz : -σ ≤ z.re) :
    ‖pol M (uq w (1 + z))‖ ≤ ((lf w).q : ℝ) ^ (2 * σ * d) := by
  have hq : (2 : ℝ) ≤ (lf w).q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt (lf w)
  have hq0 : (0 : ℝ) < (lf w).q := by linarith
  have h1 : (1 : ℝ) ≤ ((lf w).q : ℝ) ^ (2 * σ) := Real.one_le_rpow (by linarith) (by linarith)
  have key : ‖pol M (uq w (1 + z))‖ ≤ (((lf w).q : ℝ) ^ (2 * σ)) ^ M.card := by
    induction M using Multiset.induction_on with
    | empty => simp [pol]
    | cons c M ih =>
      have ih := ih ((Multiset.card_le_card (Multiset.le_cons_self M c)).trans hd) fun x hx => hM x (Multiset.mem_cons_of_mem hx)
      simp only [pol, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul] at ih ⊢
      refine mul_le_mul ?_ ih (norm_nonneg _) (by linarith)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_residueCard_cpow_neg₃]
      have h2 : ((lf w).q : ℝ) ^ (-(1 + z).re) * ‖c‖ ≤ ((lf w).q : ℝ) ^ σ := by
        refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (y := -(1 + z).re) (z := σ - 1) (by linarith) (by simp; linarith))
          (hM c (Multiset.mem_cons_self _ _)) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [← Real.rpow_add_one hq0.ne', sub_add_cancel]
      have h3 : (2 : ℝ) ≤ ((lf w).q : ℝ) ^ σ := hq.trans (Real.self_le_rpow_of_one_le (by linarith) hσ)
      rw [show 2 * σ = σ + σ by ring, Real.rpow_add hq0]
      nlinarith
  refine key.trans ((pow_le_pow_right₀ h1 hd).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]

theorem bad_cond (hT : Tree) {f g : RamanujanSelberg.Form k} (hf : Sph f.φ) (hg : Sph g.φ) {B : Finset (RamanujanSelberg.Pl k)}
    (hB : ∀ w ∈ B, ¬ (Aut.Unr w f.φ ∧ Aut.Unr w g.φ)) (hff : {w : RamanujanSelberg.Pl k | ¬ Aut.Unr w f.φ}.Finite)
    (hgg : {w : RamanujanSelberg.Pl k | ¬ Aut.Unr w g.φ}.Finite) :
    ∏ w ∈ B, ((lf w).q : ℝ) ≤ AutomorphicAnalyticInputs.cond f * AutomorphicAnalyticInputs.cond g := by
  have hq : ∀ w : RamanujanSelberg.Pl k, (1 : ℝ) ≤ RamanujanSelberg.q w := fun w => by
    rw [(q_eq w).1]; exact (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)).le
  have fin : ∀ h : RamanujanSelberg.Form k, Sph h.φ → {w : RamanujanSelberg.Pl k | ¬ Aut.Unr w h.φ}.Finite →
      ∏ w ∈ B, RamanujanSelberg.q w ^ aExp h w ≤ AutomorphicAnalyticInputs.cond h := fun h hh hfin => by
    have e := finprod_eq_prod_of_mulSupport_subset (fun w => RamanujanSelberg.q w ^ aExp h w) (s := B ∪ hfin.toFinset) (fun w hw => by
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine Or.inr fun hu => hw ?_
      show RamanujanSelberg.q w ^ aExp h w = 1
      rw [((hT.conductorInfCharCompat₂ k h hh).1 w).2 hu, pow_zero])
    unfold AutomorphicAnalyticInputs.cond
    rw [e]
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left (fun w _ => pow_nonneg (zero_le_one.trans (hq w)) _)
      (fun w _ _ => one_le_pow₀ (hq w))).trans (le_mul_of_one_le_right (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (hq w)) _)
      (Finset.one_le_prod₀ fun τ _ => ?_))
    generalize formInfinitesimalCharacter h τ = l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons c l ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg c]) ih
  refine le_trans ?_ (mul_le_mul (fin f hf hff) (fin g hg hgg) (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (hq w)) _)
    (zero_le_one.trans (ArtinGaloisProofs.a12_ht.cond_one_le f)))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w hw => ?_
  rw [← (q_eq w).1, ← pow_add]
  refine le_self_pow₀ (hq w) fun h0 => hB w hw ?_
  exact ⟨((hT.conductorInfCharCompat₂ k f hf).1 w).1 (by omega), ((hT.conductorInfCharCompat₂ k g hg).1 w).1 (by omega)⟩

theorem bar_bar {P : ArtinGalois.AW.Places} (p : P.P) : ArtinGalois.AW.Places.bar (ArtinGalois.AW.Places.bar p) = p := by
  obtain ⟨⟨v, b, m⟩, hb⟩ := p
  by_cases hs : P.split v <;> simp [ArtinGalois.AW.Places.bar, hs] <;> rfl

variable {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem pair_term (Tw : ArtinGalois.FieldTowers.Tower2 k) (f g : RamanujanSelberg.Form k) (z : ℂ) (p : (ArtinGalois.PW.places k).P) :
    ArtinGalois.AW.Places.off (ArtinGalois.PW.PlacesOfRealSubfield Tw) (ArtinGalois.PW.normalizedPowerSumDatum f) p * (ArtinGalois.AW.Places.nm p : ℂ) ^ (-z) *
      starRingEnd ℂ (ArtinGalois.AW.Places.off (ArtinGalois.PW.PlacesOfRealSubfield Tw) (ArtinGalois.PW.normalizedPowerSumDatum g) p) =
    if _h : ArtinGalois.PW.wOf p ∈ Tw.S then 0 else term f g (1 + z) (ArtinGalois.PW.wOf p, ArtinGalois.AW.Places.deg p - 1) := by
  have hiff := ArtinGaloisProofs.g1true.wOf_mem_iff Tw p
  simp only [ArtinGalois.AW.Places.off]
  by_cases hS' : ArtinGalois.PW.wOf p ∈ Tw.S
  · rw [if_pos (hiff.2 hS'), if_pos (hiff.2 hS'), dif_pos hS']
    simp
  · rw [if_neg (mt hiff.1 hS'), if_neg (mt hiff.1 hS'), dif_neg hS', ArtinGaloisProofs.g1true.absNorm_wOf]
    simp only [ArtinGalois.PW.normalizedPowerSumDatum, term, negLogTerm, sum_pairProducts_pow₂]
    obtain ⟨m, hm⟩ : ∃ m, ArtinGalois.AW.Places.deg p = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (p.1.2.2 : ℕ+).pos).symm⟩
    rw [hm, Nat.add_sub_cancel, uq, (q_eq (ArtinGalois.PW.wOf p)).2]
    generalize hN : Ideal.absNorm (ArtinGalois.PW.wOf p).asIdeal = N
    have hN1 : (1 : ℝ) < N := by rw [← hN, ← (q_eq (ArtinGalois.PW.wOf p)).2]; exact ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt _
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => by rw [h] at hN1; norm_num at hN1
    rw [map_div₀, Complex.conj_ofReal, Nat.cast_pow, ← natCast_cpow_natCast_mul, neg_add, cpow_add _ _ hN0,
      cpow_neg_one, mul_pow, inv_pow, ← cpow_nat_mul (x := (N : ℂ)) (n := m + 1) (y := -z)]
    have hsq : ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m + 1)) : ℝ) : ℂ) * (Real.sqrt (((m + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m + 1)) : ℝ) =
        ((m + 1 : ℕ) : ℂ) * (N : ℂ) ^ (m + 1) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      ring
    push_cast at hsq ⊢
    simp only [div_eq_mul_inv]
    have hinv := congrArg (·⁻¹) hsq
    simp only [mul_inv] at hinv
    linear_combination (((ArtinGalois.PW.roots f (ArtinGalois.PW.wOf p)).map (· ^ (m + 1))).sum *
      starRingEnd ℂ (((ArtinGalois.PW.roots g (ArtinGalois.PW.wOf p)).map (· ^ (m + 1))).sum) * (N : ℂ) ^ (((m : ℂ) + 1) * -z)) * hinv


theorem pairSeries_eq_eulerSeries (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : ArtinGalois.FieldTowers.Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (π π' : ArtinGalois.PW.Form k) (z : ℂ) :
    ArtinGalois.AW.Places.pr (ArtinGalois.AW.Places.sh ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π) z) (ArtinGalois.AW.Places.st ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π')) =
      ∑' p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ, term π.out.1 π'.out.1 (1 + z) (p.1.1, p.2) := by
  rw [ArtinGaloisProofs.g1true.tsum_pairs Tw fun p => term π.out.1 π'.out.1 (1 + z) (p.1.1, p.2)]
  refine tsum_congr fun p => ?_
  refine Eq.trans ?_ (pair_term Tw π.out.1 π'.out.1 z p)
  show _ * _ * starRingEnd ℂ ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π' (ArtinGalois.AW.Places.bar (ArtinGalois.AW.Places.bar p))) = _
  rw [bar_bar p]
  rfl

end ArtinGaloisProofs.a12_l1d

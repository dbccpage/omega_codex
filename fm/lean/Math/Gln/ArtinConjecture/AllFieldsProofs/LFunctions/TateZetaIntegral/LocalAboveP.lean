import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LocalTateIntegrals
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
namespace ArtinAllFieldsLemmas.TateLocalAboveP
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {K : Type} [Field K] [NumberField K] (w : FinitePlaceType K)

lemma one_lt_nrm : 1 < nrm K w := by
  have h0 : nrm K w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : nrm K w ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

lemma norm_pow (s : ℂ) :
    ‖(nrm K w : ℂ) ^ (-s)‖ = Real.exp (Real.log (nrm K w : ℝ) * (-s.re)) := by
  have h := one_lt_nrm w
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < nrm K w)),
    Complex.neg_re]

lemma log_pos : 0 < Real.log (nrm K w : ℝ) :=
  Real.log_pos (by exact_mod_cast one_lt_nrm w)

lemma far_ne (P : ℂ[X]) (hP : P ≠ 0) : ∀ᶠ s in far, P.eval ((nrm K w : ℂ) ^ (-s)) ≠ 0 := by
  have hfin : {z : ℂ | P.IsRoot z ∧ z ≠ 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hP).subset fun z hz => hz.1
  have ht : Tendsto (fun s : ℂ => (nrm K w : ℂ) ^ (-s)) far (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_pow w]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_comap).const_mul_atBot (log_pos w))
  have hn := ht.eventually (hfin.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
  refine hn.mono fun s hs h => hs ⟨h, ?_⟩
  rw [← norm_pos_iff, norm_pow]
  exact Real.exp_pos _

lemma eq_zero_of_nearNeg (P : ℂ[X]) (h : ∀ᶠ s in nearNeg, P.eval ((nrm K w : ℂ) ^ (-s)) = 0) : P = 0 := by
  by_contra hP
  obtain ⟨M, hM⟩ := ((Polynomial.finite_setOfPred_isRoot hP).image (fun z => ‖z‖)).bddAbove
  have : (nearNeg).NeBot := comap_neBot fun t ht => by
    obtain ⟨r, hr⟩ := Filter.nonempty_of_mem ht
    exact ⟨(r : ℂ), by simpa using hr⟩
  have ht : Tendsto (fun s : ℂ => ‖(nrm K w : ℂ) ^ (-s)‖) nearNeg atTop := by
    simp only [norm_pow w]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_neg_atBot_atTop.comp tendsto_comap).const_mul_atTop (log_pos w))
  obtain ⟨s, hs, norms_le_uniformBound⟩ := (h.and (ht.eventually (eventually_gt_atTop M))).exists
  exact absurd (hM ⟨_, hs, rfl⟩) (not_le.mpr norms_le_uniformBound)

lemma rat_eq_C (B : RatFunc ℂ) (M : ℂ)
    (h : ∀ᶠ s in nearNeg, B.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s)) = M) : B = RatFunc.C M := by
  have hp : (B.num - C M * B.denom) * B.denom = 0 := by
    refine eq_zero_of_nearNeg w _ (h.mono fun s hs => ?_)
    simp only [RatFunc.eval, Polynomial.eval₂_id] at hs
    by_cases hd : B.denom.eval ((nrm K w : ℂ) ^ (-s)) = 0
    · simp [hd]
    · rw [div_eq_iff hd] at hs
      simp [hs]
  have h1 : B.num = C M * B.denom :=
    sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right B.denom_ne_zero)
  conv_lhs => rw [← RatFunc.num_div_denom B, h1, map_mul, RatFunc.algebraMap_C]
  exact mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero B.denom_ne_zero)

lemma mean_zero : mean w (fun _ => (0 : ℂ)) = 0 := by
  let O := (w.adicCompletionIntegers K).toAddSubgroup
  have he : ∃ c : ℂ, ∀ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) →
      Λ ≤ O → (∀ x, ∀ y ∈ Λ, (fun _ => (0 : ℂ)) (x + y) = (fun _ => (0 : ℂ)) x) →
      (Λ.relIndex O : ℂ) * c = ∑ᶠ x : w.adicCompletion K ⧸ Λ, (fun _ => (0 : ℂ)) x.out :=
    ⟨0, fun Λ _ _ _ => by simp⟩
  have hO : IsOpen (O : Set (w.adicCompletion K)) := Valued.isOpen_valuationSubring _
  have h : (O.relIndex O : ℂ) * mean w (fun _ => (0 : ℂ)) =
      ∑ᶠ x : w.adicCompletion K ⧸ O, (fun _ => (0 : ℂ)) x.out :=
    Classical.epsilon_spec he O hO le_rfl (fun _ _ _ => rfl)
  simp only [AddSubgroup.relIndex_self, Nat.cast_one, one_mul, finsum_zero] at h
  exact h

lemma zeta_dual (c : (w.adicCompletion K)ˣ →* ℂˣ) (U : Subgroup (w.adicCompletion K)ˣ)
    (hU : ArtinAllFieldsProofs.Z.X.IsOpenUnits U) (s : ℂ) :
    zeta w (fun x => unitSubgroupIndicator U x * quasiCharacterFun c x) (fun x => (quasiCharacterFun c x)⁻¹) s = mean w (unitSubgroupIndicator U) := by
  have key : ∀ n : ℤ, ((shell w n).indicator fun x => unitSubgroupIndicator U x * quasiCharacterFun c x * (quasiCharacterFun c x)⁻¹) =
      if n = 0 then unitSubgroupIndicator U else fun _ => 0 := by
    intro n
    funext x
    by_cases hx : ∃ u ∈ U, (u : w.adicCompletion K) = x
    · obtain ⟨u, hu, rfl⟩ := hx
      have hv := hU.2 u hu
      have hc : quasiCharacterFun c (u : w.adicCompletion K) ≠ 0 := by
        simp [quasiCharacterFun, u.ne_zero]
      by_cases hn : n = 0
      · subst hn
        rw [if_pos rfl, Set.indicator_of_mem (by simp [shell, hv]), mul_assoc, mul_inv_cancel₀ hc, mul_one]
      · rw [if_neg hn, Set.indicator_of_notMem]
        simp only [shell, hv, Set.mem_setOf_eq]
        rw [← WithZero.coe_one, WithZero.coe_inj, eq_comm, ofAdd_eq_one, neg_eq_zero]
        exact hn
    · have h0 : unitSubgroupIndicator U x = 0 := Set.indicator_of_notMem (s := {x | ∃ u ∈ U, (u : w.adicCompletion K) = x}) hx _
      split_ifs with hn <;> by_cases hs : x ∈ shell w n <;> simp [hs, h0]
  unfold zeta
  rw [tsum_eq_single 0]
  · rw [key, if_pos rfl]; simp
  · intro n hn
    rw [key, if_neg hn, mean_zero, mul_zero]

lemma gamma_eq (c : w.adicCompletion K → ℂ) (R : RatFunc ℂ) (hR : IsGamma w c R)
    (hu : ∀ R R', IsGamma w c R → IsGamma w c R' → R = R') (s : ℂ) :
    ArtinAllFieldsProofs.Z.gamma w c s = R.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s)) := by
  unfold ArtinAllFieldsProofs.Z.gamma
  rw [hu _ R (Classical.epsilon_spec ⟨R, hR⟩) hR]

lemma eval_solve (A R : RatFunc ℂ) (M : ℂ) (hR : R ≠ 0) (h : RatFunc.C M = R * A) :
    ∀ᶠ s in far, A.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s)) =
      M * (R.eval (RingHom.id ℂ) ((nrm K w : ℂ) ^ (-s)))⁻¹ := by
  have hp : C M * (R.denom * A.denom) = R.num * A.num := by
    apply RatFunc.algebraMap_injective ℂ
    have hd := RatFunc.algebraMap_ne_zero (K := ℂ) R.denom_ne_zero
    have hd' := RatFunc.algebraMap_ne_zero (K := ℂ) A.denom_ne_zero
    rw [← RatFunc.num_div_denom R, ← RatFunc.num_div_denom A, div_mul_div_comm,
      eq_div_iff (mul_ne_zero hd hd')] at h
    simpa only [map_mul, RatFunc.algebraMap_C] using h
  filter_upwards [far_ne w R.num (RatFunc.num_ne_zero hR), far_ne w A.denom A.denom_ne_zero] with s h1 h2
  simp only [RatFunc.eval, Polynomial.eval₂_id]
  have he := congrArg (Polynomial.eval ((nrm K w : ℂ) ^ (-s))) hp
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at he
  rw [inv_div, div_eq_iff h2]
  field_simp
  linear_combination -he

end ArtinAllFieldsLemmas.TateLocalAboveP

open ArtinAllFieldsLemmas.TateLocalAboveP ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X in
theorem ArtinAllFieldsProofs.Z.X.headTateP_holds : ArtinAllFieldsProofs.Z.X.HeadTateP := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTateP
  intro hFE K _ _ w c hc U hU φ hφ hF
  obtain ⟨⟨R, hR0, hR⟩, hu⟩ := hFE K w c hc
  obtain ⟨A, B, hA, hB, hBA⟩ := hR φ hφ
  have hBc : B = RatFunc.C (mean w (unitSubgroupIndicator U)) := rat_eq_C w B _ (hB.mono fun s hs => by
    rw [← hs, hF]
    exact zeta_dual w c U hU (1 - s))
  filter_upwards [hA, eval_solve w A R _ hR0 (hBc ▸ hBA)] with s h1 h2
  rw [h1, gamma_eq w _ R hR hu s]
  exact h2

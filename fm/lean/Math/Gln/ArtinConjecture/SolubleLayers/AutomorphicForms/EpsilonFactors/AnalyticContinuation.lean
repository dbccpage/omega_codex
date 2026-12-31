import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.EpsilonFactors.RootLowerBoundDefs
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.ProductRepresentation
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.L7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGaloisProofs.LocalFactorLogarithmicSeries
namespace ZetaFactorContinuation
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem zeta_factor_good_of_root_bounds (Q : ℕ) (hQ : 1 < Q) {m R : ℕ} (t : Fin m → ℝ) (x : ℂ × Bool × Fin m) (ϑ M : ℝ)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hM : R + 1 < M) (hb : ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - ϑ))
    (hl : x.1 ≠ 0 → (Q : ℝ) ^ (-(R : ℝ)) ≤ ‖x.1‖) :
    GoodM (Real.exp (Real.log Q * (M - ϑ))) x.2.1 (zA Q t (M : ℂ) x) := by
  have R0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  have hup := norm_zA_le_exp Q hQ t (M : ℂ) x ϑ hb
  simp only [Complex.ofReal_re] at hup
  obtain ⟨r, b, j⟩ := x
  cases b
  · simp only [sr, Bool.false_eq_true, if_false] at hup
    refine ⟨fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
    · calc ‖zA Q t (M : ℂ) (r, false, j)‖ * Real.exp (Real.log Q * (M - ϑ))
          ≤ Real.exp (Real.log Q * (-1 * M - ϑ)) * Real.exp (Real.log Q * (M - ϑ)) := by gcongr
        _ < 1 := by rw [← Real.exp_add, Real.exp_lt_one_iff]; nlinarith
    · exact hup.trans_lt (by rw [Real.exp_lt_one_iff]; nlinarith)
  · simp only [sr, if_true] at hup
    refine ⟨fun _ => ⟨?_, by simpa using hup⟩, fun h => absurd h (by simp)⟩
    by_cases h0 : r = 0
    · exact Or.inl (shiftedRoot_eq_zero Q t _ _ h0)
    · right
      have hlo := exp_le_norm_zA Q hQ t (M : ℂ) (r, true, j) (1 / 2 - R) (by rw [sub_sub_cancel]; exact hl h0)
      simp only [sr, if_true, Complex.ofReal_re] at hlo
      refine lt_of_lt_of_le ?_ hlo
      rw [Real.one_lt_exp_iff]; nlinarith

theorem atom_norm_bounds (hBd : RootBd) (hLo : RootLoR) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (R : ℕ) {m : ℕ}
    (π : Fin m → (base T).Form) (hπ : ∀ a, (base T).rank (π a) ≤ R) (w : RamanujanSelberg.Pl k) (Q : ℕ)
    (hQw : Ideal.absNorm w.asIdeal = Q) (x : ℂ × Bool × Fin m) (hx : x ∈ atoms T π w) :
    ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - th R) ∧ (x.1 ≠ 0 → (Q : ℝ) ^ (-(R : ℝ)) ≤ ‖x.1‖) := by
  obtain ⟨f, hf, hmem⟩ := mem_atoms T π w x hx
  have hr : (base T).rank f ≤ R := by
    rcases hf with rfl | rfl
    · exact (rank_conjugateDual T (π x.2.2)).trans_le (hπ _)
    · exact hπ _
  have hq : (RamanujanSelberg.q w : ℝ) = (Q : ℝ) := by simp [RamanujanSelberg.q, hQw]
  refine ⟨?_, fun h0 => ?_⟩
  · have := hBd k k' L K hS T R f hr w x.1 hmem; rwa [hq] at this
  · have := hLo k k' L K hS T R f hr w x.1 hmem h0; rwa [hq] at this

theorem rep_inertR (hBd : RootBd) (hLo : RootLoR) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : R + 1 < M) {m : ℕ} (π : Fin m → (base T).Form)
    (hπ : ∀ a, (base T).rank (π a) ≤ R) (v : (base T).V) (hv : ¬ (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) : HasProductRepresentation (W0 T Tw n gc) (th R) v π M := by
  set Q := (places k).q v
  have hQ : 1 < Q := one_lt_Q v.1
  let xs : Fin (aL T π v.1).length → ℂ × Bool × Fin m := fun i => (aL T π v.1)[i.1]
  have hxs : ∀ i, xs i ∈ atoms T π v.1 := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hbd := fun i => atom_norm_bounds hBd hLo T R π hπ v.1 Q rfl (xs i) (hxs i)
  have hzs := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (xs i) (th R) (th_pos R) (hbd i).1 hu
  have hg := fun t i => zeta_factor_good_of_root_bounds Q hQ t (xs i) (th R) M (th_pos R) (th_le R) hM (hbd i).1 (hbd i).2
  have hA := one_le_exp_log_mul_sub Q hQ M (th R) (by linarith [th_le R])
  refine ⟨IdI _, inferInstance, fun t => cI Q t xs, kI Q xs, sI xs, ?_, kI_ne_zero Q xs hQ, ?_, ?_, ?_⟩
  · intro t u hu
    rw [Gf_eq_Gin]
    exact localExponentialFactor_Ju_eq_Gin T Tw n gc π t u v hv hvS (hzs t u hu)
  · intro t u hu
    refine (numerator_and_denominatorFactorProduct_ne_zero _ _ (sI xs) u fun k => ?_).2
    rcases k with i | p
    · rw [wf_inl]; exact one_sub_ne (by rw [norm_boolSign_mul]; exact hzs t u hu i)
    · rw [wf_inr]; exact one_sub_ne (norm_mul_lt (hzs t u hu _) (hzs t u hu _))
  · intro t
    refine numerator_and_denominatorFactorProduct_ne_zero _ _ _ (M : ℂ) fun k => ?_
    rcases k with i | p
    · rw [wf_inl]; exact single_ne (hg t i)
    · rw [wf_inr]; exact pair_ne hA (hg t _) (hg t _)
  · intro k
    rcases k with i | p
    · exact continuous_const.mul (continuous_rootCoefficient Q (xs i))
    · exact (continuous_rootCoefficient Q _).mul (continuous_rootCoefficient Q _)

theorem rep_splitR (hBd : RootBd) (hLo : RootLoR) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : R + 1 < M) {m : ℕ} (π : Fin m → (base T).Form)
    (hπ : ∀ a, (base T).rank (π a) ≤ R) (v : (base T).V) (hv : (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) : HasProductRepresentation (W0 T Tw n gc) (th R) v π M := by
  set Q := (places k).q v
  have hQ : 1 < Q := one_lt_Q v.1
  let xs : Fin (aL T π v.1).length → ℂ × Bool × Fin m := fun i => (aL T π v.1)[i.1]
  let ys : Fin (aL T π (conjOf v.1)).length → ℂ × Bool × Fin m := fun i => (aL T π (conjOf v.1))[i.1]
  have hxs : ∀ i, xs i ∈ atoms T π v.1 := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hys : ∀ i, ys i ∈ atoms T π (conjOf v.1) := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hbd := fun i => atom_norm_bounds hBd hLo T R π hπ v.1 Q rfl (xs i) (hxs i)
  have hbd' := fun i => atom_norm_bounds hBd hLo T R π hπ (conjOf v.1) Q (ArtinGaloisProofs.g1true.absNorm_conjOf v.1) (ys i) (hys i)
  have hzs := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (xs i) (th R) (th_pos R) (hbd i).1 hu
  have hzs' := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (ys i) (th R) (th_pos R) (hbd' i).1 hu
  have hg := fun t i => zeta_factor_good_of_root_bounds Q hQ t (xs i) (th R) M (th_pos R) (th_le R) hM (hbd i).1 (hbd i).2
  have hg' := fun t i => zeta_factor_good_of_root_bounds Q hQ t (ys i) (th R) M (th_pos R) (th_le R) hM (hbd' i).1 (hbd' i).2
  have hA := one_le_exp_log_mul_sub Q hQ M (th R) (by linarith [th_le R])
  refine ⟨_, inferInstance, fun t => cS Q t xs ys, kS Q xs ys, sS xs ys, ?_, kS_ne_zero Q xs ys hQ, ?_, ?_, ?_⟩
  · intro t u hu
    rw [Gf_eq_Gsp]
    exact localExponentialFactor_Ju_eq_Gsp T Tw n gc π t u v hv hvS fun i j => norm_mul_lt (hzs t u hu i) (hzs' t u hu j)
  · intro t u hu
    refine (numerator_and_denominatorFactorProduct_ne_zero _ _ (sS xs ys) u fun p => ?_).2
    rw [wf_S]; exact one_sub_ne (norm_mul_lt (hzs t u hu _) (hzs' t u hu _))
  · intro t
    refine numerator_and_denominatorFactorProduct_ne_zero _ _ _ (M : ℂ) fun p => ?_
    rw [wf_S]; exact pair_ne hA (hg t _) (hg' t _)
  · intro p
    exact (continuous_rootCoefficient Q _).mul (continuous_rootCoefficient Q _)

theorem repR (hBd : RootBd) (hLo : RootLoR) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : R + 1 < M) {m : ℕ} (π : Fin m → (base T).Form)
    (hπ : ∀ a, (base T).rank (π a) ≤ R) (v : (base T).V) : HasProductRepresentation (W0 T Tw n gc) (th R) v π M := by
  by_cases hvS : v ∈ (W0 T Tw n gc).S
  · exact rep_S T Tw n gc _ M π v hvS
  by_cases hv : (base T).split v
  · exact rep_splitR hBd hLo T Tw n gc R M hM π hπ v hv hvS
  · exact rep_inertR hBd hLo T Tw n gc R M hM π hπ v hv hvS

theorem analytic_continuation_of_root_lower_bound (hBd : RootBd) (hLo : RootLoR) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ) (hM : R + 1 < M) (hr : r ≤ R) :
    ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.AContB T gc R n Tw M r := by
  have R0 : (0 : ℝ) ≤ R := R.cast_nonneg
  have main : ∀ v (c : Cf (base T) r), (∀ t, (∃ U G, IsStripContinuation (W0 T Tw n gc) (th R) v c.2.1 t M U G) ∧
      AvC (W0 T Tw n gc) (th R) v c.2.1 t M ≠ 0) ∧
      Continuous fun t => AvC (W0 T Tw n gc) (th R) v c.2.1 t M := by
    intro v c
    have hπ : ∀ a, (base T).rank (c.2.1 a) ≤ R := fun a =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (c.2.2.le.trans hr)
    obtain ⟨ι, _, cF, κ, σ, h1, h2, h3, h4, h5⟩ := repR hBd hLo T Tw n gc R M hM c.2.1 hπ v
    exact assemble (W0 T Tw n gc) (th R) v c.2.1 M (th_pos R) (by linarith [th_pos R]) cF κ σ h1 h2 h3 h4 h5
  exact ⟨fun v c t => (main v c).1 t, fun v c => (main v c).2⟩

end ZetaFactorContinuation

theorem aCont (hBd : RootBd) (hLo : RootLoR) : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.AContB T gc R n Tw M r := by
  intro k _ _ k' L K _ _ hS T gc _ g R
  refine ⟨0, fun n _ O => ⟨R + 1, fun M₀ hM₀ => ⟨0, fun κ _ Tw _ S M _ hM1 _ r hr => ?_⟩⟩⟩
  exact ZetaFactorContinuation.analytic_continuation_of_root_lower_bound hBd hLo T gc R n Tw M r (by linarith) (Finset.mem_Icc.1 hr).2

theorem continuation_of_gamma_holomorphic (hBd : RootBd) (hLo : RootLoR)
    (hB : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.EvContB T gc g R n O κ Tw S M r)
    (hC : ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems fun k _ _ k' L K _ _ hS T gc g R n O κ Tw S M r => ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.GamHolB T gc g R n O κ Tw S M r) : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.StandardSystemMeanContinuation := by
  have hA := aCont hBd hLo
  intro k _ _ k' L K _ _ hS T gc hBF g R
  obtain ⟨n₁, h₁⟩ := hA k k' L K hS T gc hBF g R
  obtain ⟨n₂, h₂⟩ := hB k k' L K hS T gc hBF g R
  obtain ⟨n₃, h₃⟩ := hC k k' L K hS T gc hBF g R
  refine ⟨max n₁ (max n₂ n₃), fun n hn O => ?_⟩
  obtain ⟨M₁, g₁⟩ := h₁ n (le_trans (le_max_left _ _) hn) O
  obtain ⟨M₂, g₂⟩ := h₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) O
  obtain ⟨M₃, g₃⟩ := h₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) O
  refine ⟨max M₁ (max M₂ M₃), fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, k₁⟩ := g₁ M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨κ₂, k₂⟩ := g₂ M₀ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀)
  obtain ⟨κ₃, k₃⟩ := g₃ M₀ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀)
  refine ⟨max κ₁ (max κ₂ κ₃), fun κ hκ Tw hTw S M hX hM hM' r hr => ?_⟩
  have a := k₁ κ (le_trans (le_max_left _ _) hκ) Tw hTw S M hX hM hM' r hr
  have b := k₂ κ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ) Tw hTw S M hX hM hM' r hr
  have c := k₃ κ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ) Tw hTw S M hX hM hM' r hr
  exact ⟨a.1, a.2, fun i μ hμ f h1 h2 h3 v c' t =>
    ⟨b i μ hμ f h1 h2 h3 v c' t, c i μ hμ f h1 h2 h3 v c' t⟩⟩

end ArtinSoluble.X.L7

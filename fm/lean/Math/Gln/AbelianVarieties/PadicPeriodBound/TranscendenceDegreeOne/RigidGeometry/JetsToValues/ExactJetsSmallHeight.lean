import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.Defs

open MvPolynomial NumberField Filter
noncomputable section
namespace TranscendenceDegreeOne.E.SP
open MumfordTateTateForms.LU.S MumfordTateTateForms.LG Classical
section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
theorem coeff_prod_C_add_X_pow₂ (u : Fin n → R) (δ β : Fin n →₀ ℕ) :
    (∏ i, (C (u i) + X i : MvPolynomial (Fin n) R) ^ δ i).coeff β = ∏ i, (u i ^ (δ i - β i) * ((δ i).choose (β i) : R)) := by
  have a : ∀ i k, (C (u i) + X i : MvPolynomial (Fin n) R) ^ k = ∑ m ∈ Finset.range (k + 1), C (u i ^ (k - m) * (k.choose m : R)) * X i ^ m := fun i k => by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun m _ => by simp only [map_mul, map_pow, map_natCast]; ring
  simp_rw [a]
  rw [Finset.prod_univ_sum, coeff_sum]
  have key : ∀ κ : Fin n → ℕ, (∏ i, C (u i ^ (δ i - κ i) * ((δ i).choose (κ i) : R)) * X i ^ κ i).coeff β =
      if (⇑β = κ) then ∏ i, (u i ^ (δ i - κ i) * ((δ i).choose (κ i) : R)) else 0 := fun κ => by
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, coeff_prod_X_pow]
    have e : (β = Finsupp.indicator Finset.univ fun i _ => κ i) ↔ ⇑β = κ := ⟨by rintro rfl; funext i; simp, fun h => by ext i; simp [← h]⟩
    by_cases h : ⇑β = κ
    · rw [if_pos (e.2 h), if_pos h, mul_one]
    · rw [if_neg (mt e.1 h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun κ _ => key κ, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hm
    obtain ⟨i, hi⟩ := hm
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero])).symm
theorem coeff_shifted_mvPolynomial [Algebra S R] (u : Fin n → R) (T : MvPolynomial (Fin n) S) (β) : (aeval (fun i => (C (u i) + X i : MvPolynomial (Fin n) R)) T).coeff β =
    ∑ μ ∈ T.support, algebraMap S R (T.coeff μ) * ∏ i, (u i ^ (μ i - β i) * ((μ i).choose (β i) : R)) := by
  rw [aeval_def, eval₂_eq', coeff_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_prod_C_add_X_pow₂]
theorem le_of_ne {u : Fin n → R} {μ β : Fin n →₀ ℕ} (h : ∏ i, (u i ^ (μ i - β i) * ((μ i).choose (β i) : R)) ≠ 0) : β ≤ μ := fun i => not_lt.1 fun l =>
  h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt l, Nat.cast_zero, mul_zero]))
theorem coeff_taylor_shift_eq_choose_mul (T : MvPolynomial (Fin n) S) (γ β) : MvPowerSeries.coeff β ((aeval (fun i => (C (.X i) + X i : MvPolynomial (Fin n) (MvPowerSeries (Fin n) S))) T).coeff γ) =
    (∏ i, (β i + γ i).choose (γ i) : ℕ) * T.coeff (β + γ) := by
  have e : ∀ μ : Fin n →₀ ℕ, ∏ i, ((.X i : MvPowerSeries (Fin n) S) ^ (μ i - γ i) * ((μ i).choose (γ i) : MvPowerSeries (Fin n) S)) =
      .monomial (μ - γ) ((∏ i, (μ i).choose (γ i) : ℕ) : S) := fun μ => by
    rw [← coe_monomial, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib, mul_comm, ← coeToMvPowerSeries.ringHom_apply, map_mul, map_prod]
    simp
  rw [coeff_shifted_mvPolynomial, map_sum, Finset.sum_eq_single (β + γ) (fun μ _ q => ?_) fun q => by rw [notMem_support_iff.1 q]; simp]
  · rw [e, add_tsub_cancel_right, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_same, mul_comm]; rfl
  · by_cases l : γ ≤ μ
    · rw [e, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_ne fun t => q (by rw [t, tsub_add_cancel_of_le l]), mul_zero]
    · rw [not_not.1 (mt le_of_ne l), mul_zero, map_zero]
theorem card_supp {T : MvPolynomial (Fin n) R} {s : ℕ} (h : T.totalDegree ≤ s) : (∀ μ ∈ T.support, μ.degree ≤ s ∧ ∀ i, μ i ≤ s) ∧ T.support.card ≤ 2 ^ (s * n) := by
  have a : ∀ μ ∈ T.support, μ.degree ≤ s ∧ ∀ i, μ i ≤ s := fun μ m => ⟨(le_totalDegree m).trans h, fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree _ _)).trans h⟩
  refine ⟨a, (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.range (s + 1)) (fun μ : Fin n →₀ ℕ => ⇑μ) (fun μ m => by
    simpa [Nat.lt_succ_iff] using (a μ m).2) DFunLike.coe_injective.injOn).trans ?_⟩
  rw [Fintype.card_piFinset, pow_mul]
  simpa using Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) n
theorem rn_low {V V' : Type} {e : V → V'} (i : Function.Injective e) {s} {G : MvPolynomial V ℤ} (h : Low s G) :
    Low s (rename e G) ∧ ∀ v ∉ Set.range e, (rename e G).degreeOf v = 0 :=
  ⟨⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    by_cases q : (rename e G).coeff μ = 0
    · rw [q]; positivity
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ q
      rw [coeff_rename_mapDomain _ i]; exact h.2 u⟩, fun v m => Nat.le_zero.1 (degreeOf_le_iff.2 fun μ q => by
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 q)
    exact (Finsupp.mapDomain_notin_range _ _ m).le)⟩
theorem coeff_rename_inl_sumElim {V : Type} (P : MvPolynomial (Fin n) R) (γ) (γ' : V →₀ ℕ) : (rename Sum.inl P).coeff (Finsupp.sumElim γ γ') = if γ' = 0 then P.coeff γ else 0 := by
  split_ifs with h
  · rw [← coeff_rename_mapDomain (Sum.inl : _ → _ ⊕ V) Sum.inl_injective P γ, h]
    rw [Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero]
  · refine coeff_rename_eq_zero _ _ _ fun u q => (h (Finsupp.ext fun i => ?_)).elim
    exact (DFunLike.congr_fun q (.inr i)).symm.trans (Finsupp.mapDomain_notin_range _ _ (by simp))
theorem coeff_jet_eq_aeval_hasseDeriv {V : Type} (a : V → S) (g : MvPolynomial V ℤ) (α) : (jt a g).coeff α = aeval a (MumfordTateTateForms.AS.hd α g) := by
  rw [MumfordTateTateForms.AS.hd, ← AlgHom.coe_toRingHom, ← coeff_map, jt]
  refine congrArg (fun P : MvPolynomial V S => P.coeff α) ?_
  induction g using MvPolynomial.induction_on <;> simp [*]
theorem coeff_jet_eq_aeval_hasseDeriv₂ {V : Type} [I : Algebra ℤ S] (a : V → S) (g : MvPolynomial V ℤ) (α) : (jt a g).coeff α = aeval a (MumfordTateTateForms.AS.hd α g) := by
  obtain rfl : I = Ring.toIntAlgebra S := Subsingleton.elim _ _
  exact coeff_jet_eq_aeval_hasseDeriv a g α
theorem jets {J V : Type} {d : ℕ} {y : Fin n → S} {w : J → MvPolynomial (Fin n) S} {G} {T : MvPolynomial (Fin n) S} (h : Shows d 0 w ∅ (zi S G) (aeval (fun i => C (-y i) + X i) T)) {e : J → V}
    {a : V → MvPowerSeries (Fin n) S} (q : ∀ u, a (e u) = aeval (fun i => .C (y i) + .X i) (w u)) (γ : Fin n →₀ ℕ) (γ' : V →₀ ℕ) (β) (l : γ.degree + γ'.degree < d) :
    MvPowerSeries.coeff β (aeval (Sum.elim (fun i => .C (y i) + .X i) a) (MumfordTateTateForms.AS.hd (Finsupp.sumElim γ γ') (rename (Sum.map id e) G))) =
      if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * T.coeff (β + γ) else 0 := by
  have r := h (MvPolynomial (Fin n ⊕ V) (MvPowerSeries (Fin n) S)) (RingHom.ker constantCoeff) (fun i => C (.C (y i) + .X i) + X (.inl i)) (fun u => C (a (e u)) + X (.inr (e u)))
    (by simp) fun u => by
      rw [RingHom.mem_ker, map_sub, q, sub_eq_zero]
      induction w u using MvPolynomial.induction_on <;> simp_all [MvPolynomial.algebraMap_apply]
  have := (MumfordTateTateForms.LU.mem_jetOrderIdeal_iff _ _).1 (MumfordTateTateForms.LU.ker_constantCoeff_pow_jetOrder _ _ _ r) (Finsupp.sumElim γ γ') (by
    rwa [Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain])
  rw [coeff_sub, sub_eq_zero] at this
  rw [← coeff_jet_eq_aeval_hasseDeriv₂, ← coeff_taylor_shift_eq_choose_mul, ← map_zero (MvPowerSeries.coeff (R := S) β), ← apply_ite, ← coeff_rename_inl_sumElim]
  clear h r
  convert congrArg (MvPowerSeries.coeff β) this using 4 <;> clear this
  · induction G using MvPolynomial.induction_on with
    | C a => simp [jt]
    | add p q a b => simp_all [jt]
    | mul_X p u b => rcases u with u | u <;> simp_all [jt]
  · induction T using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_apply]
    | add p q a b => simp_all
    | mul_X p u b => simp only [map_mul, b, aeval_X, map_add, aeval_C, rename_C, rename_X, MvPolynomial.algebraMap_apply, map_neg, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring
end
variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p])
omit [NumberField K] in
theorem houseBound_mono₂ {a b : ℕ} {x : 𝓞 K} (h : HouseBound a x) (l : a ≤ b) : HouseBound b x := fun σ => (h σ).trans (pow_le_pow_right₀ one_le_two l)
theorem exists_houseBound_of_finite {ι : Type} [Finite ι] (x : ι → 𝓞 K) : ∃ h, ∀ i, HouseBound h (x i) := by
  obtain ⟨M, m⟩ := (Set.finite_range fun t : ι × (K →+* ℂ) => ‖t.2 (x t.1)‖).bddAbove
  obtain ⟨h, q⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  exact ⟨h, fun i σ => (m ⟨(i, σ), rfl⟩).trans q.le⟩
theorem shift (y : Fin n → K) (hy : ∀ i, ‖io (y i)‖ ≤ 1) : ∃ c, ∀ (J : Type) (T : J → MvPolynomial (Fin n) K) s L, Bd io s L T →
    Bd io (c * s) L fun a => aeval (fun i => (C (y i) + X i : MvPolynomial (Fin n) K)) (T a) := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) y
  choose z hz using hD
  obtain ⟨H, hH⟩ := exists_houseBound_of_finite fun i : Option (Fin n) => i.elim D.1 z
  refine ⟨n * (H + 2) + 1, fun J T s L ⟨N, N0, hN, h⟩ => ⟨N * (D.1 ^ s) ^ n, mul_ne_zero N0 (pow_ne_zero _ (pow_ne_zero _ (nonZeroDivisors.ne_zero D.2))), fun σ => ?_, fun a => ?_⟩⟩
  · simp only [map_mul, map_pow, norm_mul, norm_pow]
    calc _ ≤ (2 : ℝ) ^ s * ((2 ^ H) ^ s) ^ n := by gcongr; exacts [hN σ, hH none σ]
      _ ≤ _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (n * s)])
  obtain ⟨c₁, c₂⟩ := card_supp (h a).1
  choose b x x₁ x₂ using (h a).2
  refine ⟨Finset.sup_le fun β m => ?_, fun β => ⟨?_, ∑ μ ∈ (T a).support, x μ * ∏ i, (z i ^ (μ i - β i) * D.1 ^ (s - (μ i - β i)) * (μ i).choose (β i)), fun σ => ?_, ?_⟩⟩
  · rw [mem_support_iff, coeff_shifted_mvPolynomial] at m
    obtain ⟨μ, q, r⟩ := Finset.exists_ne_zero_of_sum_ne_zero m
    exact ((Finsupp.degree_mono (le_of_ne (right_ne_zero_of_mul r))).trans (c₁ μ q).1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [coeff_shifted_mvPolynomial, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun μ _ => ?_
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) (fun _ _ x y => ⟨mul_nonneg x.1 y.1, mul_le_one₀ x.2 y.1 y.2⟩)
      ⟨zero_le_one, le_rfl⟩ fun i _ => ⟨norm_nonneg _, ?_⟩).2).trans (b μ)
    rw [map_mul, norm_mul, map_pow, norm_pow, map_natCast]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hy i)) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  · simp only [map_sum, map_mul, map_prod, map_pow, map_natCast]
    refine (norm_sum_le_of_le (n := fun _ => (2 : ℝ) ^ s * ∏ _i : Fin n, (2 ^ H) ^ s * 2 ^ s) _ fun μ m => ?_).trans ?_
    · rw [norm_mul, norm_prod]
      gcongr with i
      · exact x₁ μ σ
      have l := (c₁ μ m).2 i
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      refine mul_le_mul (le_trans (b := (2 ^ H) ^ (μ i - β i) * (2 ^ H) ^ (s - (μ i - β i))) (by gcongr; exacts [hH (some i) σ, hH none σ])
        (by rw [← pow_add, Nat.add_sub_cancel' (by omega)])) ?_ (by positivity) (by positivity)
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos l)
    · rw [Finset.sum_const, Finset.prod_const, Finset.card_fin, nsmul_eq_mul]
      calc _ ≤ (2 : ℝ) ^ (s * n) * (2 ^ s * ((2 ^ H) ^ s * 2 ^ s) ^ n) := by gcongr; exact_mod_cast c₂
        _ = _ := by ring
  · rw [coeff_shifted_mvPolynomial, Finset.mul_sum]
    simp only [map_sum, map_mul, map_prod, map_pow, map_natCast]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [show algebraMap _ K (x μ) = _ from x₂ μ, mul_mul_mul_comm, ← Fin.prod_const n, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    have l := (c₁ μ m).2 i
    rw [hz i, Algebra.smul_def, mul_pow, mul_right_comm _ (y i ^ _), ← pow_add, Nat.add_sub_cancel' (by omega), mul_assoc]
abbrev BoundedExponents₃ (n B : ℕ) := Ax (Option (Fin n)) (Fin n) B
theorem core (hP : TruncatedSeriesPolynomial) (y : Fin n → K) (hy : ∀ i, ‖io (y i)‖ ≤ 1) (d B : ℕ) {V : Type} (W : BoundedExponents₃ n B ↪ V) : ∃ c : ℕ, ∀ᶠ κ : ℕ in atTop,
    ∀ (J : Type) (T : J → MvPolynomial (Fin n) K) s L, c * (s + 1) ≤ κ ^ B → Bd io s L T → ∃ (N : 𝓞 K) (b : V → MvPolynomial (Fin n) (𝓞 K)) (w : V → MvPowerSeries (Fin n) K)
      (F : J → MvPolynomial (Fin n ⊕ V) ℤ), (N ≠ 0 ∧ HouseBound (c * κ * (s + 1)) N) ∧ (∀ u, (N : K) • w u = (b u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) (fun i => .C (y i) + .X i) ∧
        (b u).totalDegree ≤ c * κ * (s + 1) ∧ (∀ x, HouseBound (c * κ * (s + 1)) ((b u).coeff x) ∧ ‖io ((b u).coeff x)‖ ≤ ‖io N‖ * p ^ (L + c)) ∧ (u ∉ Set.range W → b u = 0)) ∧
      ∀ a, Low (κ ^ 4) (F a) ∧ (∀ u ∉ Set.range W, (F a).degreeOf (.inr u) = 0) ∧ ∀ (γ : Fin n →₀ ℕ) (γ' : V →₀ ℕ) β, γ.degree + γ'.degree < d →
        MvPowerSeries.coeff β (aeval (Sum.elim (fun i => .C (y i) + .X i) w) (MumfordTateTateForms.AS.hd (Finsupp.sumElim γ γ') (F a))) =
          if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * (T a).coeff (β + γ) else 0 := by
  obtain ⟨c₀, h₀⟩ := shift io (-y ·) (by simpa using hy)
  choose c hc using fun B' : Fin (B + 1) => hP K p io (Fin n) 0 d B' (by simp)
  obtain ⟨c₁, p₁, l₁⟩ : ∃ c₁, 0 < c₁ ∧ ∀ i, c i ≤ c₁ := ⟨∑ i, c i + 1, Nat.succ_pos _, fun i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)⟩
  refine ⟨c₁ * (c₁ * (c₀ + 1)), ?_⟩
  filter_upwards [eventually_all.2 hc, eventually_gt_atTop 0] with κ hc κ0 J T s L l bd
  obtain ⟨B', le, a₁, a₂⟩ : ∃ B' ≤ B, c₁ * (c₀ + 1) * (s + 1) ≤ κ ^ B' ∧ κ ^ B' ≤ κ * (c₁ * (c₀ + 1) * (s + 1)) := by
    have l' : c₁ * (c₀ + 1) * (s + 1) ≤ κ ^ B := le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ p₁)) l
    have ex : ∃ B', c₁ * (c₀ + 1) * (s + 1) ≤ κ ^ B' := ⟨B, l'⟩
    refine ⟨Nat.find ex, Nat.find_min' _ l', Nat.find_spec ex, ?_⟩
    rcases q : Nat.find ex with _ | i
    · exact Nat.succ_le_of_lt (by positivity)
    · rw [pow_succ']; exact Nat.mul_le_mul_left _ (not_le.1 (Nat.find_min ex (q ▸ i.lt_succ_self))).le
  obtain ⟨w, ⟨N, N0, hN, hw⟩, hG⟩ := hc ⟨B', Nat.lt_succ_of_le le⟩ J _ _ L (le_trans (by rw [mul_assoc]; exact Nat.mul_le_mul (l₁ _) (by nlinarith)) a₁) (h₀ J T s L bd)
  have sz : c ⟨B', Nat.lt_succ_of_le le⟩ * κ ^ B' ≤ c₁ * (c₁ * (c₀ + 1)) * κ * (s + 1) := (Nat.mul_le_mul (l₁ _) a₂).trans_eq (by ring)
  choose G G₁ G₂ using hG
  let e : BoundedExponents₃ n B' ↪ V := ((Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).prodMap (Fin.castLEEmb le))).trans W
  have sb : ∀ u ∉ Set.range W, ¬∃ a, e a = u := fun u m ⟨_, q⟩ => m ⟨_, q⟩
  choose dg pl x x₁ x₂ using hw
  have cf : ∀ a β, (∑ μ ∈ (w a).support, monomial μ (x a μ)).coeff β = x a β := fun a β => by
    rw [coeff_sum, Finset.sum_eq_single β (fun _ _ q => by rw [coeff_monomial, if_neg q]) fun q => by
      rw [show x a β = 0 from RingOfIntegers.ext (by rw [x₂, notMem_support_iff.1 q]; simp)]; simp, coeff_monomial, if_pos rfl]
  refine ⟨N, Function.extend e (fun a => ∑ μ ∈ (w a).support, monomial μ (x a μ)) 0, Function.extend e (fun a => aeval (fun i => .C (y i) + .X i) (w a)) 0,
    fun a => rename (Sum.map id e) (G a), ⟨N0, houseBound_mono₂ hN sz⟩, fun u => ?_, fun a => ?_⟩
  · by_cases q : ∃ a, e a = u
    · obtain ⟨a, rfl⟩ := q
      simp only [e.injective.extend_apply, cf]
      refine ⟨?_, (totalDegree_finsetSum_le fun μ m => (totalDegree_monomial_le _ _).trans (le_totalDegree m)).trans ((dg a).trans sz), fun β => ⟨houseBound_mono₂ (x₁ a β) sz, ?_⟩,
        fun m => (sb _ m ⟨a, rfl⟩).elim⟩
      · rw [← eval₂_map, ← map_smul, show MvPolynomial.map (algebraMap _ K) _ = (N : K) • w a from MvPolynomial.ext _ _ fun β => by rw [coeff_map, cf]; exact x₂ a β]; rfl
      · rw [x₂, map_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left ((pl a β).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)
          (Nat.add_le_add_left ((l₁ _).trans (Nat.le_mul_of_pos_right _ (by positivity))) _))) (norm_nonneg _)
    · simp only [Function.extend_apply' _ _ _ q]
      exact ⟨by simp, by simp, fun β => ⟨fun σ => by simp, by simp; positivity⟩, fun _ => rfl⟩
  · have r := rn_low (Function.injective_id.sumMap e.injective) (G₁ a)
    exact ⟨r.1, fun u m => r.2 _ (by rintro ⟨t | t, q⟩; exacts [Sum.inl_ne_inr q, sb u m ⟨t, Sum.inr.inj q⟩]), jets (G₂ a) fun u => e.injective.extend_apply _ _ _⟩

end TranscendenceDegreeOne.E.SP

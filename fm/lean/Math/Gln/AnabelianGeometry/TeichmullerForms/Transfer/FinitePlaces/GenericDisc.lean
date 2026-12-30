import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.TaylorSeries

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter Topology

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} (C : Coordinates W d)

namespace GenericDisc

theorem sum_le {K ι : Type} [Field K] {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {s : Finset ι}
    {f : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, w (f i) ≤ c) : w (∑ i ∈ s, f i) ≤ c :=
  Finset.sum_induction f (w · ≤ c) (fun _ _ ha hb => (hw _ _).trans (max_le ha hb)) (by simpa using hc) h

theorem apply_natCast {K : Type} [Field K] {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (hℓ : ℓ.Prime) (h : w ℓ = (ℓ : ℝ)⁻¹) {n : ℕ} (hn : n ≠ 0) : w n = (ℓ : ℝ)⁻¹ ^ padicValNat ℓ n := by
  have hZ (m : ℤ) : w m ≤ 1 := hw.apply_intCast_le_one (by simp) (by simp) (by simp)
  have key {m : ℕ} (hm : ℓ.Coprime m) : w m = 1 := by
    refine le_antisymm (by simpa using hZ m) (not_lt.1 fun hlt => ?_)
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hm
    have h₁ : (a : K) * ℓ + b * m = 1 := by simpa using congrArg (Int.cast : ℤ → K) hab
    have h₂ := hw (a * ℓ) (b * m)
    rw [h₁, map_one, map_mul, map_mul] at h₂
    refine h₂.not_gt (max_lt ?_ ((mul_le_of_le_one_left (w.nonneg _) (hZ b)).trans_lt hlt))
    exact (mul_le_of_le_one_left (w.nonneg _) (hZ a)).trans_lt
      (h ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.one_lt))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n ℓ]
  rw [Nat.cast_mul, map_mul, key (Nat.coprime_ordCompl hℓ hn), mul_one, Nat.cast_pow, map_pow, h,
    Nat.factorization_def _ hℓ]

variable {w : AbsoluteValue W ℝ} {r r' : ℝ} {b : W}

variable {C} in
theorem hasRadius_of_le (h : HasRadius C w r b) (h₀ : 0 ≤ r') (hr : r' ≤ r) : HasRadius C w r' b :=
  h.imp fun _ hM α => le_trans (by gcongr) (hM α)

theorem exists_dominant (h : HasRadius C w r b) (hb : b ≠ 0) (h₀ : 0 < r') (hr : r' < r) :
    ∃ α, ∀ β, toLex (w (taylorCoeff C β b) * r' ^ β.degree, toLex β) ≤
      toLex (w (taylorCoeff C α b) * r' ^ α.degree, toLex α) := by
  obtain ⟨M, hM⟩ := h
  have hr₀ := h₀.trans hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h₀ hr₀).le ((div_lt_one hr₀).2 hr)).const_mul M
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (w.pos hb))
  obtain ⟨α, -, hα⟩ := Set.exists_max_image _
    (fun β => toLex (w (taylorCoeff C β b) * r' ^ β.degree, toLex β))
    (Finsupp.finite_of_degree_le (σ := Fin d) N) ⟨0, by simp⟩
  refine ⟨α, fun β => (le_total β.degree N).elim (hα β) fun hβ => le_trans ?_ (hα 0 (by simp))⟩
  refine Prod.Lex.toLex_le_toLex.2 (.inl ?_)
  simp only [taylorCoeff_zero, map_zero, pow_zero, mul_one]
  refine lt_of_le_of_lt ?_ (hN _ hβ)
  calc _ = w (taylorCoeff C β b) * r ^ β.degree * (r' / r) ^ β.degree := by rw [div_pow]; field_simp
    _ ≤ _ := by gcongr; exact hM β

theorem le_of_lt_radius (hw : IsNonarchimedean w) (h : HasRadius C w r b) (h' : HasRadius C w r b⁻¹)
    (hb : b ≠ 0) (h₀ : 0 < r') (hr : r' < r) (γ : Fin d →₀ ℕ) :
    w (taylorCoeff C γ b) * r' ^ γ.degree ≤ w b := by
  obtain ⟨α, hα⟩ := exists_dominant C h hb h₀ hr
  obtain ⟨β, hβ⟩ := exists_dominant C h' (inv_ne_zero hb) h₀ hr
  simp only [Prod.Lex.toLex_le_toLex'] at hα hβ
  have pα : 0 < w (taylorCoeff C α b) * r' ^ α.degree :=
    lt_of_lt_of_le (by simpa [taylorCoeff_zero] using hb) (hα 0).1
  have pβ : 0 < w (taylorCoeff C β b⁻¹) * r' ^ β.degree :=
    lt_of_lt_of_le (by simpa [taylorCoeff_zero] using hb) (hβ 0).1
  have key := MvPowerSeries.antidiagonal_dominant w (taylor C b) (taylor C b⁻¹) α β hw w.map_mul
    (by simp) (by
      rintro ⟨α', β'⟩ he hne
      have he : α' + β' = α + β := by simpa using he
      simp only [coeff_taylor, map_mul]
      by_contra! hle
      have hle := mul_le_mul_of_nonneg_right hle (pow_pos h₀ (α + β).degree).le
      conv_rhs at hle => rw [← he]
      simp only [map_add, pow_add, mul_mul_mul_comm (w _) (w _)] at hle
      obtain ⟨e₁, e₂⟩ : w (taylorCoeff C α' b) * r' ^ α'.degree = w (taylorCoeff C α b) * r' ^ α.degree ∧
          w (taylorCoeff C β' b⁻¹) * r' ^ β'.degree = w (taylorCoeff C β b⁻¹) * r' ^ β.degree :=
        ⟨(hα α').1.antisymm (le_of_mul_le_mul_right
          (hle.trans (mul_le_mul_of_nonneg_left (hβ β').1 (by positivity))) pβ),
        (hβ β').1.antisymm (le_of_mul_le_mul_left
          (hle.trans (mul_le_mul_of_nonneg_right (hα α').1 (by positivity))) pα)⟩
      have := (add_eq_add_iff_eq_and_eq ((hα α').2 e₁) ((hβ β').2 e₂)).1 (congrArg toLex he)
      exact hne (Prod.ext (toLex.injective this.1) (toLex.injective this.2)))
  rw [← map_mul (taylor C), mul_inv_cancel₀ hb, map_one, MvPowerSeries.coeff_one] at key
  split_ifs at key with h0
  · simpa [(add_eq_zero.1 h0).1, taylorCoeff_zero] using (hα γ).1
  · rw [map_zero, map_mul] at key
    exact (mul_ne_zero (left_ne_zero_of_mul pα.ne') (left_ne_zero_of_mul pβ.ne') key.symm).elim

def subalgebra (hw : IsNonarchimedean w) (hr : 0 < r) : Subalgebra Qbar W where
  carrier := {b | HasRadius C w r b}
  algebraMap_mem' c := ⟨w (algebraMap Qbar W c), fun α => by
    rw [← coeff_taylor, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    split_ifs with h <;> simp [h]⟩
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, fun α => le_trans ?_ (add_le_add (hM α) (hN α))⟩
    rw [← add_mul, ← coeff_taylor, map_add, map_add]
    gcongr
    exact w.add_le _ _
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    have hM₀ : 0 ≤ M := le_trans (by positivity) (hM 0)
    have hN₀ : 0 ≤ N := le_trans (by positivity) (hN 0)
    refine ⟨M * N, fun α => ?_⟩
    rw [← le_div_iff₀ (by positivity), ← coeff_taylor, map_mul, MvPowerSeries.coeff_mul]
    refine sum_le hw (by positivity) fun q hq => ?_
    obtain rfl : q.1 + q.2 = α := by simpa using hq
    rw [le_div_iff₀ (by positivity), map_add, pow_add, map_mul, mul_mul_mul_comm]
    exact mul_le_mul (hM _) (hN _) (by positivity) hM₀

theorem exists_field (hw : IsNonarchimedean w) (hr : 0 < r) {K : IntermediateField Qbar W}
    (hx : ∀ i, C.x i ∈ K) (hK : ∀ b ∈ K, HasRadius C w r b) :
    ∃ R : IntermediateField Qbar W, ∀ b, b ∈ R ↔ HasRadius C w r b := by
  have hle : IntermediateField.adjoin Qbar (Set.range C.x) ≤ K :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hx)
  let A : Subalgebra (IntermediateField.adjoin Qbar (Set.range C.x)) W :=
    { (subalgebra C hw hr).toSubsemiring with algebraMap_mem' := fun b => hK _ (hle b.2) }
  exact ⟨(subalgebra C hw hr).toIntermediateField fun b hb =>
    A.inv_mem_of_algebraic (x := ⟨b, hb⟩) (C.isAlgebraic.isAlgebraic b), fun _ => Iff.rfl⟩

theorem hasRadius_of_growth (hw : IsNonarchimedean w) (hℓ : ℓ.Prime) (h : w ℓ = (ℓ : ℝ)⁻¹) (hr : 0 < r)
    (P : ℕ → W → Prop) (M : ℝ) (h₀ : P 0 b) (hs : ∀ n f i, P n f → P (n + 1) (C.D i f))
    (hb : ∀ n f, P n f → w f ≤ M * r⁻¹ ^ n) : HasRadius C w (r / ℓ) b := by
  have := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  have := Fact.mk hℓ
  refine ⟨M, fun α => ?_⟩
  have hP : P α.degree ((∏ i, (α i).factorial : ℕ) * taylorCoeff C α b) := by
    induction α using multiIndex_induction with
    | zero => simpa [taylorCoeff_zero] using h₀
    | succ α i ih =>
      have e : ∏ j, ((α + Finsupp.single i 1 : Fin d →₀ ℕ) j).factorial =
          (∏ j, (α j).factorial) * ∏ j, if i = j then α j + 1 else 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h, Nat.factorial_succ, mul_comm]
      have := hs _ _ i ih
      rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero] at this
      rwa [map_add, Finsupp.degree_single, e, Fintype.prod_ite_eq, taylorCoeff_succ, Nat.cast_mul,
        mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
  have hf : (ℓ : ℝ)⁻¹ ^ α.degree ≤ w (∏ i, (α i).factorial : ℕ) := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, Nat.cast_prod, map_prod]
    gcongr with i
    rw [apply_natCast hw hℓ h (Nat.factorial_ne_zero _)]
    exact pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one _) (padicValNat_factorial_le ..)
  have := hb _ _ hP
  rw [inv_pow, le_mul_inv_iff₀ (by positivity), map_mul] at this
  refine le_trans ?_ this
  calc _ = (ℓ : ℝ)⁻¹ ^ α.degree * w (taylorCoeff C α b) * r ^ α.degree := by ring
    _ ≤ _ := by gcongr

theorem hasRadius_of_system (hw : IsNonarchimedean w) (hℓ : ℓ.Prime) (h : w ℓ = (ℓ : ℝ)⁻¹) (hr : 0 < r)
    {K : IntermediateField Qbar W} (hx : ∀ i, C.x i ∈ K) (hK : ∀ b ∈ K, ∀ i, w (C.D i b) ≤ w b * r⁻¹)
    {ι : Type} [Fintype ι] (e : ι → W) (a : Fin d → ι → ι → W) (ha : ∀ i k l, a i k l ∈ K)
    (hwa : ∀ i k l, w (a i k l) ≤ r⁻¹) (he : ∀ i k, C.D i (e k) = ∑ l, a i k l * e l) (c : ι → W)
    (hc : ∀ k, c k ∈ K) : HasRadius C w (r / ℓ) (∑ k, c k * e k) := by
  obtain ⟨M, hM₀, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ k, w (c k) ≤ M :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun k => eventually_ge_atTop (w (c k)))).exists
  refine hasRadius_of_growth C hw hℓ h hr
    (fun n f => ∃ c : ι → W, (∀ k, c k ∈ K) ∧ (∀ k, w (c k) ≤ M * r⁻¹ ^ n) ∧ f = ∑ k, c k * e k)
    (M * ∑ k, w (e k)) ⟨c, hc, by simpa using hM, rfl⟩ ?_ ?_
  · rintro n _ i ⟨c, hc, hM, rfl⟩
    refine ⟨fun l => ∑ k, c k * a i k l + C.D i (c l),
      fun l => add_mem (sum_mem fun k _ => mul_mem (hc k) (ha i k l)) (C.D_mem hx i (hc l)),
      fun l => ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      refine (hw _ _).trans (max_le (sum_le hw (by positivity) fun k _ => ?_) ?_)
      · rw [map_mul]
        exact mul_le_mul (hM k) (hwa i k l) (w.nonneg _) (by positivity)
      · exact (hK _ (hc l) i).trans (mul_le_mul_of_nonneg_right (hM l) (by positivity))
    · simp only [map_sum, Derivation.leibniz, smul_eq_mul, he, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm (e _)]
      rw [Finset.sum_comm]
  · rintro n _ ⟨c, -, hM, rfl⟩
    rw [mul_right_comm, Finset.mul_sum]
    refine (w.sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_mul]
    exact mul_le_mul_of_nonneg_right (hM k) (w.nonneg _)

end GenericDisc

theorem HasRadius.le {w : AbsoluteValue W ℝ} (hw : IsNonarchimedean w) {r : ℝ} (hr : 0 < r) {b : W}
    (h : HasRadius C w r b) (h' : HasRadius C w r b⁻¹) (α : Fin d →₀ ℕ) :
    w (taylorCoeff C α b) * r ^ α.degree ≤ w b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [← coeff_taylor]
  have hc : Continuous fun r : ℝ => w (taylorCoeff C α b) * r ^ α.degree := by fun_prop
  refine le_of_tendsto (x := 𝓝[<] r) hc.continuousWithinAt ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with r' hr'
  exact GenericDisc.le_of_lt_radius C hw h h' hb hr'.1 hr'.2 α

theorem hasRadius_sup {w : AbsoluteValue W ℝ} (hw : IsNonarchimedean w) {r : ℝ} (hr : 0 < r)
    {K L : IntermediateField Qbar W} (hx : ∀ i, C.x i ∈ K) (hK : ∀ b ∈ K, HasRadius C w r b)
    (hL : ∀ b ∈ L, HasRadius C w r b) : ∀ b ∈ K ⊔ L, HasRadius C w r b := by
  obtain ⟨R, hR⟩ := GenericDisc.exists_field C hw hr hx hK
  simp only [← hR] at hK hL ⊢
  exact sup_le (c := R) hK hL

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch

import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CellDecomposition
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.Cv.RayClassCharacters
open B2
theorem small {X : Type} (dg : X → ℕ) (T : ℕ → Finset X) (hT : ∀ n, ∀ x ∈ T n, dg x ∣ n) (q C : ℕ) (hq : 1 < q)
    (hC : ∀ n, {x | dg x = n}.Finite ∧ {x | dg x = n}.ncard ≤ C * q ^ n) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∑ x ∈ T n with dg x ≠ n, (dg x : ℝ) ≤ δ * (q : ℝ) ^ n := by
  have q1 : (1 : ℝ) < q := by exact_mod_cast hq
  have r1 : 1 < √(q : ℝ) := Real.lt_sqrt_of_sq_lt (by simpa)
  have r2 : √(q : ℝ) ^ 2 = q := Real.sq_sqrt (by positivity)
  set r := √(q : ℝ)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt 2 r1).const_mul (C : ℝ)).eventually (ge_mem_nhds (show (C : ℝ) * 0 < δ by simpa))
  filter_upwards [this, eventually_ge_atTop 1] with n h n1
  have s : (T n).filter (dg · ≠ n) ⊆ ((Finset.range n).filter (2 * · ≤ n)).biUnion fun d => (hC d).1.toFinset := fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
    obtain ⟨c, hc⟩ := hT n x a
    have : 2 * dg x ≤ n := by
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
    simp [this]; omega
  have c : (((T n).filter (dg · ≠ n)).card : ℝ) ≤ n * (C * r ^ n) := by
    refine (Nat.cast_le.2 ((Finset.card_le_card s).trans Finset.card_biUnion_le)).trans ?_
    push_cast
    refine (Finset.sum_le_card_nsmul _ _ (C * r ^ n) fun d hd => ?_).trans ?_
    · rw [← Set.ncard_eq_toFinset_card _ (hC d).1]
      refine (Nat.cast_le.2 (hC d).2).trans ?_
      push_cast
      rw [← r2, ← pow_mul]
      gcongr
      exacts [r1.le, (Finset.mem_filter.1 hd).2]
    · rw [nsmul_eq_mul]; gcongr
      exact (Finset.card_filter_le _ _).trans (by simp)
  refine (Finset.sum_le_card_nsmul _ _ (n : ℝ) fun x hx => Nat.cast_le.2 (Nat.le_of_dvd n1 (hT n x (Finset.mem_filter.1 hx).1))).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [nsmul_eq_mul, ← r2, ← pow_mul, mul_comm 2, pow_mul]
  calc _ ≤ n * (C * r ^ n) * n := by gcongr
    _ = (C * n ^ 2) * r ^ n := by ring
    _ ≤ δ * r ^ n * r ^ n := by gcongr
    _ = _ := by ring
theorem count {G X : Type} [CommGroup G] [Finite G] (dg : X → ℕ) (T : ℕ → Finset X) (g : X → G) (q : ℝ) (hq : 0 < q) (B B' : (G →* ℂˣ) → Multiset ℂ)
    (h1 : ∀ χ n, 1 ≤ n → ∑ x ∈ T n, (dg x : ℂ) * χ (g x ^ (n / dg x)) = psm (B' χ) n - psm (B χ) n) (h2 : ∀ χ, ∀ b ∈ B χ, ‖b‖ < q) (h3 : B' 1 ≠ 0)
    (h4 : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∑ x ∈ T n with dg x ≠ n, (dg x : ℝ) ≤ δ * q ^ n) :
    ∀ᶠ n in atTop, ∀ y, (∀ χ, ∀ b ∈ B' χ, b ^ n = q ^ n * χ y) → ∃ x ∈ T n, dg x = n ∧ g x = y := by
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  have := finite_monoidHom_units (G := G) (Om := ℂ)
  have := Fintype.ofFinite (G →* ℂˣ)
  set c : ℝ := (Fintype.card (G →* ℂˣ) : ℝ) with hc
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have nm := norm_map_character_eq_one (G := G) (RingHom.id ℂ)
  simp only [RingHom.id_apply] at nm
  have orth : ∀ a : G, a ≠ 1 → ∑ χ : G →* ℂˣ, (χ a : ℂ) = 0 := fun a ha => by
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ ha
    let f : (G →* ℂˣ) →* ℂ := ⟨⟨fun χ => (χ a), by simp⟩, by intro x y; simp⟩
    exact sum_hom_units_eq_zero f fun hf => hφ (by simpa [f] using DFunLike.congr_fun hf φ)
  filter_upwards [h4 (1 / (3 * c)) (by positivity), eventually_ge_atTop 1,
    eventually_all.2 fun χ => eventually_norm_powerSum_le_mul_pow (B χ) q hq (h2 χ) (1 / (3 * c)) (by positivity)] with n a n1 b y hy
  by_contra! hn
  have key : (q : ℂ) ^ n * (∑ χ, (B' χ).card : ℕ) = ∑ x ∈ T n with dg x ≠ n, (dg x : ℂ) * ∑ χ : G →* ℂˣ, (χ (g x ^ (n / dg x) * y⁻¹) : ℂ) +
      ∑ χ : G →* ℂˣ, χ y⁻¹ * psm (B χ) n := by
    rw [Finset.sum_filter_of_ne]
    swap
    · exact fun x hx e e' => e (by rw [orth _ (by rw [e', Nat.div_self n1, pow_one, Ne, mul_inv_eq_one]; exact hn x hx e'), mul_zero])
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    simp_rw [map_mul, Units.val_mul, ← mul_assoc, ← Finset.sum_mul]
    rw [h1 χ n n1, psm, Multiset.map_congr rfl (hy χ)]
    simp; field_simp; ring
  have k1 : q ^ n ≤ ‖(q : ℂ) ^ n * (∑ χ, (B' χ).card : ℕ)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hq.le]
    refine le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 ?_)
    exact le_trans (Multiset.card_pos.2 h3) (Finset.single_le_sum (f := fun χ => (B' χ).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1))
  rw [key] at k1
  have k2 := k1.trans ((norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ (n := fun x => (dg x : ℝ) * c) fun x _ => by
    rw [norm_mul, Complex.norm_natCast]; gcongr
    exact (norm_sum_le _ _).trans (by simp only [nm]; simp [hc])) (norm_sum_le_of_le _ (n := fun _ => 1 / (3 * c) * q ^ n) fun χ _ => by
    rw [norm_mul, nm, one_mul]; exact b χ)))
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc] at k2
  have k3 := mul_le_mul_of_nonneg_right a c0.le
  have : 0 < q ^ n := by positivity
  have e : 1 / (3 * c) * q ^ n * c = q ^ n / 3 := by field_simp
  nlinarith
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
theorem fin_int (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (a : K) : {V : P ka K | a ∉ V.1}.Finite := by
  by_cases h : a = 0
  · simp [h]
  obtain ⟨D, hD⟩ := hB.2.2.2.2.1 a h
  refine D.support.finite_toSet.subset fun V hV => by_contra fun e => hV ?_
  obtain ⟨t, ht⟩ := hB.1 V
  rw [← V.1.valuation_le_one_iff, hD V t ht, Finsupp.notMem_support_iff.1 e, zpow_zero]
theorem ad_cst (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (γ : GL (Fin k) K) : IsAdelicFamily (cst γ : Fam ka K k) :=
  (Set.finite_iUnion fun a : Fin k × Fin k => (fin_int hB (γ.val a.1 a.2)).union (fin_int hB (γ⁻¹.val a.1 a.2))).subset fun V hV => by
    by_contra e
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at e
    exact hV (WhittakerUnfolding.mem_Kg_iff_integral_and_inv_integral.2 ⟨fun a b => (e (a, b)).1, fun a b => (e (a, b)).2⟩)
theorem eigAt_const_one_rank_one (sq : Om) (V : P ka K) : EigAt sq (fun _ : Fam ka K 1 => 1) V {1} := by
  refine ⟨rfl, fun n t ht g _ => ?_⟩
  have t0 := B.Voc_unif_ne_zero V ht
  let π := Units.mk0 t fun h => t0 (by simp [h])
  have d : V.1.valuation (Lo.pw π fun _ : Fin 1 => n).val.det = V.1.valuation t ^ n := by rw [WhittakerUnfolding.det_pw_eq_zpow_sum]; simp [π]
  have i : ∀ c : GL (Fin 1) K, V.1.valuation c.val.det ≤ 1 → Lo.Int V.1 c := fun c h a b => by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, ← V.1.valuation_le_one_iff]; simpa using h
  rw [finsum_eq_single _ ((Lo.pw π fun _ : Fin 1 => n : GL (Fin 1) K) : GL (Fin 1) K ⧸ Kx 1 V) fun c hc => ?_]
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Kx 1 V) (Lo.pw π fun _ : Fin 1 => n)
    have e : V.1.valuation (Lo.pw π (fun _ : Fin 1 => n) * u).val.det = V.1.valuation t ^ n := by
      rw [Units.val_mul, Matrix.det_mul, map_mul, d, WhittakerUnfolding.valuation_det_eq_one_of_mem_Kg u.2, mul_one]
    rw [hu, finsum_eq_if, if_pos ⟨i _ (e ▸ pow_le_one₀ zero_le ht.1.le), e⟩]
    simp [FunctionFieldLFunctionRoots.hC]
  · rw [finsum_eq_if, if_neg fun h => hc ?_]
    rw [← c.out_eq]
    have e : V.1.valuation (c.out⁻¹ * Lo.pw π (fun _ : Fin 1 => n)).val.det = 1 := by
      rw [Units.val_mul, Matrix.det_mul, map_mul, d, ← h.2, ← map_mul, ← Matrix.det_mul, Units.inv_mul]; simp
    exact QuotientGroup.eq.2 (WhittakerUnfolding.mem_maximalCompact_of_valuation_det_eq_one (i _ e.le) e)
theorem cusp_one_chS_of_isOfFinOrder (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (sq : Om) {pi : P ka K → Kˣ} (hp : ∀ V, B.IsUnif V (pi V : K)) {N : B.HDiv ka K} (hN : 0 ≤ N) {χ : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ}
    (hR : IsRayClassHom N χ) (ho : IsOfFinOrder χ) {S : ValuationSubringSet K} (hS : ∀ V : P ka K, V.1 ∉ S → N V = 0) : Cusp 1 sq S (chS pi χ) := by
  refine ⟨le_rfl, _, _, isCuspForm_twist_character (N₀ := 0) (φ := fun _ => 1) ⟨le_rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ⟨1, le_rfl, fun _ _ _ _ _ => rfl⟩, fun j _ _ => by omega⟩
    hN (ad_cst hB) hR ho, ⟨_, ad_cst hB 1, by simp [CharacterOfDet, detFamily_mem_ideles (ad_cst hB (1 : GL (Fin 1) K))]⟩, fun V hV => ⟨by simp [hS V hV], ?_⟩⟩
  simpa [chS] using eigAt_characterOfDet_mul hR (hp V) (hS V hV) (eigAt_const_one_rank_one sq V)
end PadicSections.G.FunctionFieldLanglands.Cv.RayClassCharacters

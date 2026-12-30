import Gln.Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {Λ : 𝔣.Lam} {b0 : ℝ}

theorem card_pairs (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]
theorem poly_le (μ : Fin n → ℤ) (h : Antitone μ) : ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ i : ℝ) - μ j) ≤
    (1 + ∑ i, |(μ i : ℝ)|) ^ (n * (n - 1) / 2) := by
  have p : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ 1 + (μ i : ℝ) - μ j := fun i j hj => by
    have : (μ j : ℝ) ≤ μ i := by exact_mod_cast h (Finset.mem_Ioi.1 hj).le
    linarith
  rw [← card_pairs, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (p i)) fun i _ => ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (p i) fun j hj => ?_
  have : ∑ a ∈ {i, j}, |(μ a : ℝ)| ≤ ∑ i, |(μ i : ℝ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  rw [Finset.sum_pair (Finset.mem_Ioi.1 hj).ne] at this
  linarith [le_abs_self (μ i : ℝ), neg_abs_le (μ j : ℝ)]
theorem WBd_of_isCasselmanShalika (hB : InSchurBd n) {y : Fin n → ℂ} {W} (h : IsCasselmanShalika ψ y W) (x : Fin n → ℝ)
    (hy : ∀ i, ‖y i‖ = qv v ^ (-x i)) (hx : ∀ i, |x i| ≤ b0) : WhittakerSupportBound₂ v b0 1 0 (n * (n - 1) / 2) W := by
  intro μ k hk
  have e := h 1 μ k hk UniT.one
  have q := residueCard_pos₃ v
  have d := δnh_pos (v := v) μ
  simp only [one_mul, Units.val_one, superdiagonalSum_one, AddChar.map_zero_eq_one, Circle.coe_one] at e
  rw [e]
  split_ifs with a
  · refine ⟨fun _ i j e => by simpa using a (show i ≤ j by rw [Fin.le_def]; omega), ?_⟩
    obtain ⟨π, hπ⟩ := hB μ y a fun i => norm_pos_iff.1 (by rw [hy]; positivity)
    have e1 : ∏ i, ‖y (π i)‖ ^ μ i = qv v ^ (-∑ i, μ i * x (π i)) := by
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos q]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hy, ← Real.rpow_intCast, ← Real.rpow_mul q.le]; congr 1; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hπ.trans ?_) d.le
    rw [e1, mul_comm]
    exact mul_le_mul (exp_le μ _ fun i => hx _) (poly_le μ a) (Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun j hj => by
        have : (μ j : ℝ) ≤ μ i := by exact_mod_cast a (Finset.mem_Ioi.1 hj).le
        linarith) (by positivity)
  · exact ⟨fun h => (h rfl).elim, by rw [norm_zero]; positivity⟩
theorem near_prod {ι : Type} (s : Finset ι) (u : ι → ℂ) {C ε : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ∀ i ∈ s, ‖u i - 1‖ ≤ C * ε) : ‖∏ i ∈ s, u i - 1‖ ≤ ((1 + C) ^ s.card - 1) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self _ _)
    have K : 0 ≤ (1 + C) ^ s.card - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    set P := ∏ i ∈ s, u i
    set k := (1 + C) ^ s.card
    have e : u a * P - 1 = (u a - 1) * (P - 1) + (u a - 1) + (P - 1) := by ring
    have h4 : ‖(u a - 1) * (P - 1)‖ ≤ C * ε * ((k - 1) * 1) := by
      rw [norm_mul]
      exact mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h1 K)) (norm_nonneg _) (by positivity)
    rw [e]
    refine (norm_add₃_le).trans ?_
    nlinarith
theorem near_prod' (s : Finset (Fin n)) (u : Fin n → ℂ) {C ε : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ∀ i ∈ s, ‖u i - 1‖ ≤ C * ε) : ‖∏ i ∈ s, u i - 1‖ ≤ (1 + C) ^ n * ε := by
  refine (near_prod s u hC h0 h1 h).trans (mul_le_mul_of_nonneg_right ?_ h0)
  have : (1 + C) ^ s.card ≤ (1 + C) ^ n :=
    pow_le_pow_right₀ (by linarith) (by simpa using Finset.card_le_univ s)
  linarith
theorem iSym_near {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ ≤ (qv v)⁻¹) : (iSym y (qv v : ℂ)⁻¹)⁻¹ ≠ 0 ∧
    ‖(iSym y (qv v : ℂ)⁻¹)⁻¹ - 1‖ ≤ (1 + (1 + 1) ^ n) ^ n * qv v ^ (-2 : ℝ) := by
  have q := two_le_residueCard₃ v
  have q0 := residueCard_pos₃ v
  have e : qv v ^ (-2 : ℝ) = (qv v)⁻¹ * (qv v)⁻¹ := by
    rw [Real.rpow_neg q0.le, Real.rpow_two, ← mul_inv, sq]
  have h2 : (qv v)⁻¹ ≤ 1 / 2 := by rw [← one_div]; exact one_div_le_one_div_of_le two_pos q
  have h0 : 0 < (qv v)⁻¹ := inv_pos.2 q0
  have b : ∀ i j, ‖y i * y j * (qv v : ℂ)⁻¹‖ ≤ (qv v)⁻¹ * (qv v)⁻¹ * (1 / 2) := fun i j => by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg q0.le]
    gcongr <;> exact hy _
  have l : ∀ i j, 1 / 2 ≤ ‖1 - y i * y j * (qv v : ℂ)⁻¹‖ := fun i j => by
    have := norm_sub_norm_le 1 (y i * y j * (qv v : ℂ)⁻¹)
    rw [norm_one] at this
    nlinarith [b i j]
  have ne : ∀ i j, 1 - y i * y j * (qv v : ℂ)⁻¹ ≠ 0 := fun i j => norm_pos_iff.1 (by linarith [l i j])
  refine ⟨inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ne i j), ?_⟩
  simp only [iSym, ← Finset.prod_inv_distrib, e]
  have h1 : (qv v)⁻¹ * (qv v)⁻¹ ≤ 1 := by nlinarith
  refine near_prod' _ _ (by positivity) (by positivity) h1 fun i _ =>
    near_prod' _ _ zero_le_one (by positivity) h1 fun j _ => ?_
  have : (1 - y i * y j * (qv v : ℂ)⁻¹)⁻¹ - 1 = y i * y j * (qv v : ℂ)⁻¹ / (1 - y i * y j * (qv v : ℂ)⁻¹) := by
    rw [eq_div_iff (ne i j), sub_mul, inv_mul_cancel₀ (ne i j)]; ring
  rw [this, norm_div, div_le_iff₀ (by linarith [l i j]), one_mul]
  exact (b i j).trans (mul_le_mul_of_nonneg_left (l i j) (by positivity))
theorem norm_y {χ : 𝔣.Z} (hχ : ∀ i, ‖χ i‖ = 1) (z : 𝔣.Z) (i) :
    ‖𝔣.y χ z i‖ = qv v ^ (-(z (𝔣.β.blk i)).re) := by
  rw [Fam.y, norm_mul, hχ, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Complex.neg_re]
theorem y_ne {χ : 𝔣.Z} (hχ : ∀ i, ‖χ i‖ = 1) (z : 𝔣.Z) (i) : 𝔣.y χ z i ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_y hχ]; exact Real.rpow_pos_of_pos (residueCard_pos₃ v) _)
theorem y_diff (χ z : 𝔣.Z) (i) : Differentiable ℂ fun s => 𝔣.y χ (fun i => z i + s) i := by
  have : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  exact (Differentiable.const_cpow (by fun_prop) (Or.inl this)).const_mul _
theorem iSym_diff {y : ℂ → Fin n → ℂ} (h : ∀ i, Differentiable ℂ fun s => y s i) (X : ℂ) :
    Differentiable ℂ fun s => iSym (y s) X :=
  Differentiable.fun_finsetProd fun i _ => Differentiable.fun_finsetProd fun j _ =>
    (((h i).mul (h j)).mul_const X).const_sub 1
theorem cs_ne {χ : 𝔣.Z} (hχ : ∀ i, ‖χ i‖ = 1) {z : 𝔣.Z} (hz : Antitone fun i => (z i).re) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (1 - 𝔣.y χ z i / 𝔣.y χ z j / (qv v : ℂ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj h => ?_
  have q := one_lt_residueCard₇ v
  have e := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_div, norm_div, norm_y hχ, norm_y hχ, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le,
    ← Real.rpow_sub (residueCard_pos₃ v), eq_div_iff (residueCard_ne_zero₄ v), one_mul] at e
  have := Real.rpow_le_one_of_one_le_of_nonpos q.le (z := -(z (𝔣.β.blk i)).re - -(z (𝔣.β.blk j)).re)
    (by linarith [hz (𝔣.β.mono (Finset.mem_Ioi.1 hj).le)])
  linarith
theorem avg {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X] [Module ℂ X]
    (K : Subgroup H) [CompactSpace K] {f : H → X} (hf : FSmooth f) :
    ∃ (m : ℕ) (t : Fin (m + 1) → K), ∀ k ∈ K, rt k (∑ i, rt (t i).1 f) = ∑ i, rt (t i).1 f := by
  let U := (stab f).subgroupOf K
  have : Finite (K ⧸ U) := Subgroup.quotient_finite_of_isOpen U
    ((iff_stab.1 hf).preimage continuous_subtype_val)
  have := Fintype.ofFinite (K ⧸ U)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := K ⧸ U))
  let e := Fintype.equivFinOfCardEq hm
  refine ⟨m, fun i => (e.symm i).out, fun k hk => ?_⟩
  rw [e.symm.sum_comp fun c => rt (c.out : K).1 f, rightTranslate_sum,
    ← Equiv.sum_comp (MulAction.toPerm (⟨k, hk⟩ : K)) fun c : K ⧸ U => rt (c.out : K).1 f]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : ((⟨k, hk⟩ : K) * c.out)⁻¹ * ((⟨k, hk⟩ : K) • c).out ∈ U := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  have h2 := mem_stab.1 (Subgroup.mem_subgroupOf.1 this)
  rw [MulAction.toPerm_apply, rightTranslate_rightTranslate]
  conv_lhs => rw [← h2, rightTranslate_rightTranslate]
  congr 1
  simp [mul_assoc]
theorem sph_line (hΛ : 𝔣.Jac ψ Λ) {z : 𝔣.Z} {ξ : 𝔣.Fn}
    (h : ∀ η ∈ 𝔣.InducedFamilySpace z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k η = η) → ∃ c : ℂ, η = c • ξ) {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z)
    (hs : IsNormalizedSphericalGL W) : ∃ c : ℂ, ∀ a, W a = c * Λ z (rt a ξ) := by
  obtain ⟨η, hη, rfl⟩ := (mem_whittakerModel_iff hΛ).1 hW
  obtain ⟨m, t, ht⟩ := avg (IntegralGLSubgroup v (Fin n)) (Fam.smooth_of_mem_inducedFamilySpace hη)
  obtain ⟨c, hc⟩ := h _ (Submodule.sum_mem _ fun i _ => 𝔣.isRightInvariantSpace_inducedFamilySpace z _ η hη) ht
  refine ⟨c / (m + 1), fun a => ?_⟩
  have e := congrArg (fun η => Λ z (rt a η)) hc
  simp only [rightTranslate_sum, map_sum, rightTranslate_smul, map_smul, rightTranslate_rightTranslate, smul_eq_mul] at e
  have h3 : ∀ i, Λ z (rt (a * (t i).1) η) = Λ z (rt a η) := fun i => congrFun (hs.2 _ (t i).2) a
  simp only [h3] at e
  have : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at e
  show Λ z (rt a η) = _
  field_simp
  rw [← e]; ring
end SymplecticTransfer.LF

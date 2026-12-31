import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.BoundedLaurentPolynomials
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs

theorem eval_hsymm_smul {n : ℕ} (c : ℂ) (y : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval (fun i => c * y i) (MvPolynomial.hsymm (Fin n) ℂ k) =
      c ^ k * MvPolynomial.eval y (MvPolynomial.hsymm (Fin n) ℂ k) := by
  simp only [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  exact congrArg (fun m => c ^ m * _) s.2

theorem prod_zpow_sum {ι : Type} (s : Finset ι) (c : ℂ) (hc : c ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, c ^ f i = c ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

theorem prod_zpow_eq_zpow_sum_real {ι : Type} (s : Finset ι) (c : ℝ) (hc : c ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, c ^ f i = c ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

theorem hc_smul {n : ℕ} (c : ℂ) (hc : c ≠ 0) (y : Fin n → ℂ) (k : ℤ) :
    SymplecticTransfer.hc (fun i => c * y i) k = c ^ k * SymplecticTransfer.hc y k := by
  unfold SymplecticTransfer.hc
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk, eval_hsymm_smul]
    congr 1
    rw [← zpow_natCast]; congr 1; omega
  · rw [if_neg hk, if_neg hk, mul_zero]

theorem schur_smul {n : ℕ} (μ : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) (y : Fin n → ℂ) :
    SymplecticTransfer.schur μ (fun i => c * y i) = c ^ (∑ i, μ i) * SymplecticTransfer.schur μ y := by
  unfold SymplecticTransfer.schur
  set L := SymplecticTransfer.lastZ μ
  set H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => SymplecticTransfer.hc y (μ i - L - i + j) with hH
  set M2 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => c ^ (j.val : ℤ) * H i j with hM2
  have e : (Matrix.of fun i j : Fin n => SymplecticTransfer.hc (fun i => c * y i) (μ i - L - i + j)) =
      Matrix.of fun i j : Fin n => c ^ (μ i - L - i) * M2 i j := by
    ext i j
    simp only [Matrix.of_apply, hc_smul c hc, hM2, hH]
    rw [← mul_assoc, ← zpow_add₀ hc]
    try ring_nf
  have d1 : (Matrix.of fun i j : Fin n => c ^ (μ i - L - i) * M2 i j).det =
      (∏ i : Fin n, c ^ (μ i - L - i)) * M2.det := Matrix.det_mul_column _ _
  have d2 : M2.det = (∏ j : Fin n, c ^ (j.val : ℤ)) * H.det := Matrix.det_mul_row _ _
  rw [e, d1, d2, Finset.prod_mul_distrib, mul_zpow]
  rw [show (∏ i : Fin n, c) = c ^ n by simp]
  have hz : (c ^ n) ^ L = c ^ ((n : ℤ) * L) := by rw [← zpow_natCast, ← _root_.zpow_mul]
  rw [hz, prod_zpow_sum _ c hc, prod_zpow_sum _ c hc]
  have hs : (∑ i : Fin n, (μ i - L - (i.val : ℤ))) + ∑ j : Fin n, (j.val : ℤ) = ∑ i, μ i - n * L := by
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_cancel, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have key : c ^ ((n : ℤ) * L) * (c ^ (∑ i : Fin n, (μ i - L - (i.val : ℤ))) * c ^ (∑ j : Fin n, (j.val : ℤ))) =
      c ^ (∑ i, μ i) := by
    rw [← zpow_add₀ hc, ← zpow_add₀ hc, hs]; congr 1; ring
  rw [← key]; ring

theorem schur_bound (n : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (μ : UnitaryLift.Dom n) (Y : ℝ), 0 < Y → ∀ y : Fin n → ℂ,
    (∀ i, ‖y i‖ ≤ Y) → ‖SymplecticTransfer.schur μ.1 y‖ ≤ C₀ * (2 * Y) ^ (∑ i, μ.1 i) := by
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bd_y n (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
  refine ⟨C₀, C₀0, fun μ Y hY y hy => ?_⟩
  set c : ℂ := ((2 * Y : ℝ) : ℂ) with hcdef
  have hc : c ≠ 0 := by rw [hcdef]; exact_mod_cast (by positivity : (2 * Y : ℝ) ≠ 0)
  have hcn : ‖c‖ = 2 * Y := by rw [hcdef, norm_real, Real.norm_of_nonneg (by positivity)]
  set y' : Fin n → ℂ := fun i => c⁻¹ * y i with hy'
  have hyy : y = fun i => c * y' i := by funext i; simp only [hy']; field_simp
  have hb : ∀ i, ‖y' i‖ ≤ 1 / 2 := fun i => by
    simp only [hy', norm_mul, norm_inv, hcn]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith [hy i]
  rw [hyy, schur_smul _ c hc, norm_mul, norm_zpow, hcn, mul_comm]
  have := hC₀ μ y' hb
  simp only [_root_.one_zpow, Finset.prod_const_one, mul_one] at this
  exact mul_le_mul_of_nonneg_right this (zpow_nonneg (by positivity) _)

theorem eval_diff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun y : Fin n → ℂ => MvPolynomial.eval y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add]; exact this
  | mul_X p i hp =>
    have := hp.mul (differentiable_apply i)
    simp only [map_mul, MvPolynomial.eval_X]; exact this

theorem diff_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) : Differentiable ℂ fun y => ∏ i ∈ s, g i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem diff_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i ∈ s, Differentiable ℂ (g i)) : Differentiable ℂ fun y => ∑ i ∈ s, g i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self _ _)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem schur_diff {n : ℕ} (μ : UnitaryLift.Dom n) : Differentiable ℂ fun y : Fin n → ℂ => SymplecticTransfer.schur μ.1 y := by
  unfold SymplecticTransfer.schur
  have hL : 0 ≤ SymplecticTransfer.lastZ μ.1 := μ.2.2
  have e : ∀ y : Fin n → ℂ, (∏ i, y i) ^ SymplecticTransfer.lastZ μ.1 = (∏ i, y i) ^ (SymplecticTransfer.lastZ μ.1).toNat := fun y => by
    rw [← zpow_natCast, Int.toNat_of_nonneg hL]
  simp only [e]
  refine (Differentiable.pow (diff_prod _ _ fun i _ => differentiable_apply i) _).mul ?_
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine diff_sum _ _ fun σ _ => Differentiable.const_mul (diff_prod _ _ fun i _ => ?_) _
  simp only [Matrix.of_apply, SymplecticTransfer.hc]
  split_ifs
  · exact eval_diff _
  · exact differentiable_const _

theorem box_fin (n : ℕ) (L : ℤ) : {p : UnitaryLift.Dom n × UnitaryLift.Dom n | ∑ i, p.1.1 i + ∑ i, p.2.1 i ≤ L}.Finite := by
  have hB : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℤ) L).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ((hB.prod hB).preimage (f := fun p : UnitaryLift.Dom n × UnitaryLift.Dom n => (p.1.1, p.2.1))
    (fun a _ b _ h => ?_)).subset fun p hp => ?_
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · simp only [Set.mem_ofPred_eq] at hp
    have h1 : ∀ i, 0 ≤ p.1.1 i := WhittakerFunctionals.Dom.nonneg p.1
    have h2 : ∀ i, 0 ≤ p.2.1 i := WhittakerFunctionals.Dom.nonneg p.2
    have s1 : ∀ i, p.1.1 i ≤ ∑ j, p.1.1 j := fun i =>
      Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
    have s2 : ∀ i, p.2.1 i ≤ ∑ j, p.2.1 j := fun i =>
      Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ i)
    have t1 : 0 ≤ ∑ j, p.1.1 j := Finset.sum_nonneg fun j _ => h1 j
    have t2 : 0 ≤ ∑ j, p.2.1 j := Finset.sum_nonneg fun j _ => h2 j
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact ⟨fun i => ⟨h1 i, by linarith [s1 i]⟩, fun i => ⟨h2 i, by linarith [s2 i]⟩⟩

theorem finite_dominantWeights_sum_le (n : ℕ) (L : ℤ) : {μ : UnitaryLift.Dom n | ∑ i, μ.1 i ≤ L}.Finite := by
  have hB : (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℤ) L).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hB.preimage (f := fun μ : UnitaryLift.Dom n => μ.1) (fun a _ b _ h => Subtype.ext h)).subset fun μ hμ => ?_
  simp only [Set.mem_ofPred_eq] at hμ
  have h1 : ∀ i, 0 ≤ μ.1 i := WhittakerFunctionals.Dom.nonneg μ
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun i => ⟨h1 i, by linarith [Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i) (f := fun j => μ.1 j)]⟩

theorem summable_half_pow_sum_add_sum (n : ℕ) : Summable fun p : UnitaryLift.Dom n × UnitaryLift.Dom n => (1 / 2 : ℝ) ^ (∑ i, p.1.1 i + ∑ i, p.2.1 i) := by
  have s := summable_dom n (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have e : ∀ μ : UnitaryLift.Dom n, ∏ i, (1 / 2 : ℝ) ^ μ.1 i = (1 / 2 : ℝ) ^ (∑ i, μ.1 i) := fun μ =>
    prod_zpow_eq_zpow_sum_real _ _ (by norm_num) _
  simp only [e] at s
  refine (s.mul_of_nonneg s (fun _ => by positivity) (fun _ => by positivity)).congr fun p => ?_
  rw [zpow_add₀ (by norm_num)]

theorem summable_half_pow_sum (n : ℕ) : Summable fun μ : UnitaryLift.Dom n => (1 / 2 : ℝ) ^ (∑ i, μ.1 i) := by
  have s := summable_dom n (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine s.congr fun μ => prod_zpow_eq_zpow_sum_real _ _ (by norm_num) _

end ArtinGaloisProofs.a12_l7n_triv7

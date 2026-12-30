import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticProduct.TermPairExponents
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents
open Matrix ArtinAllFields.EF.Op ArtinAllFieldsProofs.DistributionProduct.ReferenceLeadingMinors
open _root_.ArtinAllFields _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

section
variable {R : Type} [CommRing R]

theorem det_tri {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (y : Matrix (Fin a) (Fin b) R) :
    (tri (A, B) y).det = A.det * B.det := by
  unfold tri blk
  rw [coe_reindexAlgEquiv, det_reindex_self, det_fromBlocks_zero₂₁]

theorem tri_smul {a b : ℕ} (c : R) (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    tri (c • A, c • B) 0 = c • tri (A, B) 0 := by
  unfold tri
  rw [← map_smul, fromBlocks_smul]
  simp
end

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem coe_primePowScalar (n k : ℕ) : ((pc n k : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = ((p : K) ^ k) • (1 : Matrix (Fin n) (Fin n) K) := by
  unfold pc
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

theorem primePowScalar_mul_radical_mul_levi {N M : ℕ} (k : ℕ) (m : Matrix (Fin N) (Fin M) K) (l : GL (Fin N) K × GL (Fin M) K) :
    pc (N + M) k * (rad m * levi l) = rad m * levi (pc N k * l.1, pc M k * l.2) := by
  ext1
  simp only [Units.val_mul, coe_primePowScalar, smul_mul, one_mul, rad, levi, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [tri_smul, mul_smul_comm]

theorem norm_sum_le_one {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem norm_det_le_one {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (h : ∀ r c, ‖X r c‖ ≤ 1) : ‖X.det‖ ≤ 1 := by
  rw [det_apply]
  refine norm_sum_le_one _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : K)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  exact mul_le_one₀ hs (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _)

theorem norm_mul_entry_le_one {a b c : ℕ} (X : Matrix (Fin a) (Fin b) K) (Y : Matrix (Fin b) (Fin c) K)
    (hX : ∀ r c, ‖X r c‖ ≤ 1) (hY : ∀ r c, ‖Y r c‖ ≤ 1) (r : Fin a) (t : Fin c) : ‖(X * Y) r t‖ ≤ 1 := by
  rw [mul_apply]
  exact norm_sum_le_one _ _ fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hX _ _) (norm_nonneg _) (hY _ _)

theorem mem_iw' {n : ℕ} (g : GL (Fin n) K) :
    g ∈ iwahoriSubgroup₈ K n ↔ (∀ r c, ‖(g : Matrix (Fin n) (Fin n) K) r c‖ ≤ 1) ∧ ‖((g : Matrix (Fin n) (Fin n) K)).det‖ = 1 ∧
      ∀ i j : Fin n, j < i → ‖(g : Matrix (Fin n) (Fin n) K) i j‖ < 1 := by
  rw [mem_iwahori_iff₆]
  simp only [Vec.cpt, Set.mem_ofPred_eq, Matrix.GeneralLinearGroup.val_det_apply, and_assoc]

theorem mem_iwahori_blockTriangular_iff {N M : ℕ} (h1 : GL (Fin N) K) (h2 : GL (Fin M) K) (y : Matrix (Fin N) (Fin M) K)
    (g : GL (Fin (N + M)) K) (hg : (g : Matrix (Fin (N + M)) (Fin (N + M)) K) = tri ((h1 : Matrix (Fin N) (Fin N) K), h2) y) :
    g ∈ iwahoriSubgroup₈ K (N + M) ↔ h1 ∈ iwahoriSubgroup₈ K N ∧ h2 ∈ iwahoriSubgroup₈ K M ∧ ∀ r c, ‖y r c‖ ≤ 1 := by
  simp only [mem_iw', hg, det_tri]
  constructor
  · rintro ⟨he, hd, hl⟩
    have e1 : ∀ r c, ‖(h1 : Matrix (Fin N) (Fin N) K) r c‖ ≤ 1 := fun r c => by
      simpa [tri_apply] using he (Fin.castAdd M r) (Fin.castAdd M c)
    have e2 : ∀ r c, ‖(h2 : Matrix (Fin M) (Fin M) K) r c‖ ≤ 1 := fun r c => by
      simpa [tri_apply] using he (Fin.natAdd N r) (Fin.natAdd N c)
    have d1 := norm_det_le_one _ e1
    have d2 := norm_det_le_one _ e2
    rw [norm_mul] at hd
    have n1 : ‖(h1 : Matrix (Fin N) (Fin N) K).det‖ = 1 := by nlinarith [norm_nonneg (h1 : Matrix (Fin N) (Fin N) K).det, norm_nonneg (h2 : Matrix (Fin M) (Fin M) K).det]
    have n2 : ‖(h2 : Matrix (Fin M) (Fin M) K).det‖ = 1 := by nlinarith [norm_nonneg (h1 : Matrix (Fin N) (Fin N) K).det, norm_nonneg (h2 : Matrix (Fin M) (Fin M) K).det]
    refine ⟨⟨e1, n1, fun i j h => ?_⟩, ⟨e2, n2, fun i j h => ?_⟩, fun r c => ?_⟩
    · simpa [tri_apply] using hl (Fin.castAdd M i) (Fin.castAdd M j) (show Fin.castAdd M j < Fin.castAdd M i from h)
    · simpa [tri_apply] using hl (Fin.natAdd N i) (Fin.natAdd N j) (show Fin.natAdd N j < Fin.natAdd N i from Nat.add_lt_add_left h N)
    · simpa [tri_apply] using he (Fin.castAdd M r) (Fin.natAdd N c)
  · rintro ⟨⟨e1, n1, l1⟩, ⟨e2, n2, l2⟩, hy⟩
    refine ⟨fun r c => ?_, by rw [norm_mul, n1, n2, one_mul], fun i j h => ?_⟩
    · rw [tri_apply]
      split_ifs
      · exact e1 _ _
      · exact hy _ _
      · simp
      · exact e2 _ _
    · rw [tri_apply]
      rw [Fin.lt_def] at h
      split_ifs with hi hj hj
      · exact l1 _ _ (Fin.lt_def.2 (by simpa using h))
      · omega
      · simp
      · exact l2 _ _ (Fin.lt_def.2 (by simp; omega))

theorem mem_radInt_closure {N M : ℕ} (y : Matrix (Fin N) (Fin M) K) (hy : y ∈ AddSubgroup.closure (radInt K N M)) :
    y ∈ radInt K N M := by
  induction hy using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => intro r c; simp
  | add x y _ _ hx hy =>
    intro r c
    simp only [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx r c) (hy r c))
  | neg x _ hx => intro r c; simpa using hx r c

theorem val_rad_levi {N M : ℕ} (m : Matrix (Fin N) (Fin M) K) (h1 : GL (Fin N) K) (h2 : GL (Fin M) K) :
    ((rad m * levi (h1, h2) : GL (Fin (N + M)) K) : Matrix (Fin (N + M)) (Fin (N + M)) K) =
      tri ((h1 : Matrix (Fin N) (Fin N) K), h2) (m * (h2 : Matrix (Fin M) (Fin M) K)) := by
  simp [rad, levi, tri_mul]

theorem radical_mul_levi_mem_iwahori_iff {N M : ℕ} (m : Matrix (Fin N) (Fin M) K) (h1 : GL (Fin N) K) (h2 : GL (Fin M) K) :
    rad m * levi (h1, h2) ∈ iwahoriSubgroup₈ K (N + M) ↔ h1 ∈ iwahoriSubgroup₈ K N ∧ h2 ∈ iwahoriSubgroup₈ K M ∧ m ∈ radInt K N M := by
  rw [mem_iwahori_blockTriangular_iff h1 h2 _ _ (val_rad_levi m h1 h2)]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨a, b, fun r t => ?_⟩
    have hi := (iwahoriSubgroup₈ K M).inv_mem b
    have e : m = (m * (h2 : Matrix (Fin M) (Fin M) K)) * ((h2⁻¹ : GL (Fin M) K) : Matrix (Fin M) (Fin M) K) := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [e]
    exact norm_mul_entry_le_one _ _ c ((mem_iw' _).1 hi).1 r t
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, norm_mul_entry_le_one _ _ c ((mem_iw' _).1 b).1⟩

theorem det_rad_levi {N M : ℕ} (m : Matrix (Fin N) (Fin M) K) (h1 : GL (Fin N) K) (h2 : GL (Fin M) K) :
    Matrix.GeneralLinearGroup.det (rad m * levi (h1, h2)) =
      Matrix.GeneralLinearGroup.det h1 * Matrix.GeneralLinearGroup.det h2 := by
  ext
  rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.val_det_apply, val_rad_levi, det_tri]

open Classical in
theorem psi_rad_levi {N M : ℕ} (V : Fin (N + M) → ℤ) (x : Vec.Pt K) (m : Matrix (Fin N) (Fin M) K)
    (l : GL (Fin N) K × GL (Fin M) K) :
    Psi V x (rad m * levi l) = if pc N (x.n / 2) * l.1 ∈ iwahoriSubgroup₈ K N ∧ pc M (x.n / 2) * l.2 ∈ iwahoriSubgroup₈ K M ∧ m ∈ radInt K N M then
      WeightPowerConstant V x * ((sm x.χ (Matrix.GeneralLinearGroup.det (pc N (x.n / 2) * l.1)) : ℂ_[p]))⁻¹ *
        ((sm x.χ (Matrix.GeneralLinearGroup.det (pc M (x.n / 2) * l.2)) : ℂ_[p]))⁻¹ else 0 := by
  unfold Psi
  rw [primePowScalar_mul_radical_mul_levi, radical_mul_levi_mem_iwahori_iff]
  split_ifs
  · rw [det_rad_levi, map_mul, Units.val_mul, mul_inv, mul_assoc]
  · rfl

open Classical in
theorem cosetSum_psi {N M : ℕ} (V : Fin (N + M) → ℤ) (x : Vec.Pt K) (l : GL (Fin N) K × GL (Fin M) K) :
    cosetSum (radInt K N M) (fun m => Psi V x (rad m * levi l)) =
      if pc N (x.n / 2) * l.1 ∈ iwahoriSubgroup₈ K N ∧ pc M (x.n / 2) * l.2 ∈ iwahoriSubgroup₈ K M then
      WeightPowerConstant V x * ((sm x.χ (Matrix.GeneralLinearGroup.det (pc N (x.n / 2) * l.1)) : ℂ_[p]))⁻¹ *
        ((sm x.χ (Matrix.GeneralLinearGroup.det (pc M (x.n / 2) * l.2)) : ℂ_[p]))⁻¹ else 0 := by
  unfold cosetSum
  rw [finsum_eq_single _ (0 : Matrix (Fin N) (Fin M) K ⧸ AddSubgroup.closure (radInt K N M)) (fun y hy => ?_)]
  · have h0 : (Quotient.out (0 : Matrix (Fin N) (Fin M) K ⧸ AddSubgroup.closure (radInt K N M))) ∈ radInt K N M := by
      apply mem_radInt_closure
      exact (QuotientAddGroup.eq_zero_iff _).1 (Quotient.out_eq _)
    beta_reduce
    rw [psi_rad_levi]
    by_cases h : pc N (x.n / 2) * l.1 ∈ iwahoriSubgroup₈ K N ∧ pc M (x.n / 2) * l.2 ∈ iwahoriSubgroup₈ K M
    · rw [if_pos ⟨h.1, h.2, h0⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
  · beta_reduce
    rw [psi_rad_levi, if_neg]
    rintro ⟨-, -, hm⟩
    apply hy
    have e : ((Quotient.out y : Matrix (Fin N) (Fin M) K) : Matrix (Fin N) (Fin M) K ⧸ AddSubgroup.closure (radInt K N M)) = y :=
      Quotient.out_eq y
    rw [← e]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hm)

theorem norm_algNorm (a : K) : ‖Algebra.norm ℚ_[p] a‖ = ‖a‖ ^ Module.finrank ℚ_[p] K := by
  rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod, ← AlgHom.card ℚ_[p] K (PadicAlgCl p)]
  exact Finset.prod_eq_pow_card fun σ _ => congrArg spectralValue
    ((minpoly.algHom_eq σ σ.injective a).trans (minpoly.algHom_eq K.val K.val.injective a).symm)

theorem card_emb : Fintype.card (Emb p K) = Module.finrank ℚ_[p] K := by
  unfold Emb
  convert AlgHom.card ℚ_[p] K (PadicAlgCl p)

theorem val_algNorm_of_norm_one (u : K) (hu : ‖u‖ = 1) : (Algebra.norm ℚ_[p] u).valuation = 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h0 : Algebra.norm ℚ_[p] u ≠ 0 := (Algebra.norm_ne_zero_iff).2 hu0
  have hn : ‖Algebra.norm ℚ_[p] u‖ = 1 := by rw [norm_algNorm, hu, one_pow]
  rw [Padic.norm_eq_zpow_neg_valuation h0] at hn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have := (zpow_right_injective₀ (by linarith : (0 : ℝ) < p) (ne_of_gt hp)) (hn.trans (zpow_zero _).symm)
  omega

theorem valuation_norm_det_of_primePowScalar_mul_mem {M : ℕ} (k : ℕ) (l : GL (Fin M) K) (h : pc M k * l ∈ iwahoriSubgroup₈ K M) :
    (Algebra.norm ℚ_[p] (l : Matrix (Fin M) (Fin M) K).det).valuation = -((k : ℤ) * M * Module.finrank ℚ_[p] K) := by
  have hd := ((mem_iw' _).1 h).2.1
  rw [Units.val_mul, coe_primePowScalar, smul_mul, one_mul, det_smul] at hd
  have hv := val_algNorm_of_norm_one _ hd
  have hl : (l : Matrix (Fin M) (Fin M) K).det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det l).ne_zero
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
  have e : ((p : K) ^ k) ^ Fintype.card (Fin M) = algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ (k * M)) := by
    rw [map_pow, map_natCast, Fintype.card_fin, pow_mul]
  rw [e, map_mul, Algebra.norm_algebraMap, Padic.valuation_mul (by simp [(Fact.out : p.Prime).ne_zero])
    ((Algebra.norm_ne_zero_iff).2 hl), ← pow_mul, Padic.valuation_pow, Padic.valuation_p] at hv
  push_cast at hv
  linarith

theorem sum_shiftedWeight_append {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) :
    ∑ j, av (Fin.append w w') j = ∑ j, av w j + ∑ j, av w' j + N * M := by
  rw [Fin.sum_univ_add]
  simp only [shiftedWeight_append_castAdd, shiftedWeight_append_natAdd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem CV_append_mul_pow_eq_mul {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (x : Vec.Pt K) :
    WeightPowerConstant (Fin.append w w') x * (p : ℂ_[p]) ^ (((x.n / 2 : ℕ) : ℤ) * N * M * Fintype.card (Emb p K)) = WeightPowerConstant w x * WeightPowerConstant w' x := by
  unfold WeightPowerConstant
  have hp : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_shiftedWeight_append, ← _root_.zpow_neg, ← _root_.zpow_neg, ← _root_.zpow_neg, ← zpow_add₀ hp, ← zpow_add₀ hp]
  congr 1
  push_cast
  ring

theorem psi_term {N M : ℕ} (w : Fin N → ℤ) (w' : Fin M → ℤ) (x : Vec.Pt K) (l : GL (Fin N) K × GL (Fin M) K) :
    (cosetSum (radInt K N M) fun m => Psi (Fin.append w w') x (rad m * levi l)) /
        (p : ℂ_[p]) ^ (N * (Algebra.norm ℚ_[p] l.2.val.det).valuation) = Psi w x l.1 * Psi w' x l.2 := by
  rw [cosetSum_psi]
  by_cases h : pc N (x.n / 2) * l.1 ∈ iwahoriSubgroup₈ K N ∧ pc M (x.n / 2) * l.2 ∈ iwahoriSubgroup₈ K M
  · rw [if_pos h, valuation_norm_det_of_primePowScalar_mul_mem _ _ h.2]
    unfold Psi
    rw [if_pos h.1, if_pos h.2]
    have hc := CV_append_mul_pow_eq_mul w w' x
    rw [card_emb] at hc
    rw [div_eq_mul_inv, ← _root_.zpow_neg]
    have e : -((N : ℤ) * -(((x.n / 2 : ℕ) : ℤ) * M * Module.finrank ℚ_[p] K)) =
        ((x.n / 2 : ℕ) : ℤ) * N * M * Module.finrank ℚ_[p] K := by ring
    rw [e]
    set a := ((sm x.χ (Matrix.GeneralLinearGroup.det (pc N (x.n / 2) * l.1)) : ℂ_[p]))⁻¹
    set b := ((sm x.χ (Matrix.GeneralLinearGroup.det (pc M (x.n / 2) * l.2)) : ℂ_[p]))⁻¹
    linear_combination (a * b) * hc
  · rw [if_neg h, zero_div]
    unfold Psi
    by_cases h1 : pc N (x.n / 2) * l.1 ∈ iwahoriSubgroup₈ K N
    · rw [if_neg (fun h2 => h ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem det_rad {N M : ℕ} (m : Matrix (Fin N) (Fin M) K) : Matrix.GeneralLinearGroup.det (rad m) = 1 := by
  have := det_rad_levi m 1 1
  rw [Prod.mk_one_one, map_one, mul_one] at this
  simpa using this

theorem radical_mem_iwahori {N M : ℕ} (m : Matrix (Fin N) (Fin M) K) (hm : m ∈ radInt K N M) : rad m ∈ iwahoriSubgroup₈ K (N + M) := by
  have := (radical_mul_levi_mem_iwahori_iff m 1 1).2 ⟨one_mem _, one_mem _, hm⟩
  rwa [Prod.mk_one_one, map_one, mul_one] at this

theorem pc_mul_comm (n k : ℕ) (g : GL (Fin n) K) : pc n k * g = g * pc n k := by
  ext1
  rw [Units.val_mul, Units.val_mul, coe_primePowScalar, smul_mul, one_mul, mul_smul_comm, mul_one]

open Classical in
theorem psi_radInv {N M : ℕ} (V : Fin (N + M) → ℤ) (x : Vec.Pt K) : RadInv (Psi V x) := by
  intro m hm g
  unfold Psi
  have hc : pc (N + M) (x.n / 2) * (rad m * g) = rad m * (pc (N + M) (x.n / 2) * g) := by
    rw [← mul_assoc, ← mul_assoc, pc_mul_comm]
  rw [hc, Subgroup.mul_mem_cancel_left _ (radical_mem_iwahori m hm), map_mul, det_rad, one_mul]

end ArtinAllFieldsProofs.DistributionProduct.WeightPolyExponents

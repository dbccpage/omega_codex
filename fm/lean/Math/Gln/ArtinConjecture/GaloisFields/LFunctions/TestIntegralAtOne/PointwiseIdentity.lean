import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.UnitDeterminant
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_one
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {m n : ℕ}
local instance instBorelSpaceK_artinConjecture_4 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture_1 : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

theorem vol_one (D : LocalCorrespondence.Ms x) {s : x.K} (hs : s ≠ 0) :
    (D.dx.real (closedBall (0 : x.K) ‖s‖) : ℂ) * (D.dx.real (Ann D.ψ s) : ℂ) = 1 := by
  have := D.haar
  have hb : (fun a => s⁻¹ * a) ⁻¹' closedBall (0 : x.K) 1 = closedBall 0 ‖s‖ := by
    ext a
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ (norm_pos_iff.2 hs)]
  have ha : (fun a => s * a) ⁻¹' Ann D.ψ 1 = Ann D.ψ s := by
    ext a
    constructor
    · intro h c hc
      have := h (s⁻¹ * c) (by rw [norm_mul, norm_inv, norm_one, inv_mul_le_one₀ (norm_pos_iff.2 hs)]; exact hc)
      rwa [show s * a * (s⁻¹ * c) = a * c by field_simp] at this
    · intro h c hc
      show D.ψ (s * a * c) = 1
      rw [mul_comm s a, mul_assoc]
      exact h _ (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hc.trans norm_one.le))
  have e1 := real_mul D.dx (inv_ne_zero hs) (S := closedBall (0 : x.K) 1) measurableSet_closedBall
  have e2 := real_mul D.dx hs (S := Ann D.ψ 1) (Ann_closed D.cont 1).measurableSet
  rw [hb, norm_inv, inv_inv] at e1
  rw [ha] at e2
  have hA : Ann D.ψ 1 = {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
    ext b; simp only [Ann, norm_one, Set.mem_setOf_eq]
    exact forall₂_congr fun a _ => by rw [mul_comm]
  have hB : closedBall (0 : x.K) 1 = {a : x.K | ‖a‖ ≤ 1} := by ext a; simp
  have h : D.dx.real (closedBall (0 : x.K) 1) * D.dx.real (Ann D.ψ 1) = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, hA, hB, D.self, ENNReal.toReal_one]
  rw [← Complex.ofReal_mul, e1, e2, show ‖s‖ * D.dx.real (closedBall (0 : x.K) 1) * (‖s‖⁻¹ * D.dx.real (Ann D.ψ 1))
    = (‖s‖ * ‖s‖⁻¹) * (D.dx.real (closedBall (0 : x.K) 1) * D.dx.real (Ann D.ψ 1)) by ring, h,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hs), one_mul, Complex.ofReal_one]

theorem tA_mul_apply (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) (k : x.G m) (i j : Fin m) :
    (tA D a * k).val i j = (D.ϖ ^ a i).val * k.val i j :=
  (diagonal_mul _ _ _ _ : (diagonal (fun i => (D.ϖ ^ a i).val) * k.val) i j = _)

theorem last_zero (D : LocalCorrespondence.Ms x) (a : Fin (m + 1) → ℤ) (k : RamanujanSelberg.KO x.v (m + 1))
    (h : ∀ j, ‖(tA D a * k.1).val (Fin.last m) j -
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j‖ < 1) : a (Fin.last m) = 0 := by
  simp only [tA_mul_apply] at h
  set b := a (Fin.last m)
  set q := (qv x.v)⁻¹
  have hq0 : 0 < q := inv_pos.2 (residueCard_pos₃ x.v)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v)
  by_contra hb
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · have hs : ∀ j, ‖k.1.val (Fin.last m) j‖ < 1 := fun j => by
      have h1 : ‖(D.ϖ ^ b).val * k.1.val (Fin.last m) j‖ ≤ 1 := by
        have := (IsUltrametricDist.norm_add_le_max ((D.ϖ ^ b).val * k.1.val (Fin.last m) j -
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j) ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j)).trans
          (max_le (h j).le (IsIntegralMatrix₃.one (v := x.v) _ _))
        rwa [sub_add_cancel] at this
      rw [norm_mul, norm_uniformizer_zpow_eq_inv_zpow] at h1
      have h2 : 1 < q ^ b := one_lt_zpow_of_neg₀ hq0 hq1 hneg
      nlinarith [norm_nonneg (k.1.val (Fin.last m) j)]
    have e : (k.1.val * (k.1⁻¹).val) (Fin.last m) (Fin.last m) = 1 := by rw [Units.mul_inv, one_apply_eq]
    rw [Matrix.mul_apply] at e
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset (Fin (m + 1)))
      (fun j => k.1.val (Fin.last m) j * (k.1⁻¹).val j (Fin.last m))
    rw [e, norm_one, norm_mul] at hj
    nlinarith [hs j, (integral_and_inv_integral_of_maximalCompact k).2 j (Fin.last m), norm_nonneg (k.1.val (Fin.last m) j)]
  · have h1 := h (Fin.last m)
    rw [one_apply_eq] at h1
    have h2 : ‖(D.ϖ ^ b).val * k.1.val (Fin.last m) (Fin.last m)‖ < 1 := by
      rw [norm_mul, norm_uniformizer_zpow_eq_inv_zpow]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (zpow_nonneg hq0.le _) ((integral_and_inv_integral_of_maximalCompact k).1 _ _)) ?_
      calc q ^ b ≤ q ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hpos
        _ < 1 := by rwa [zpow_one]
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (D.ϖ ^ b).val * k.1.val (Fin.last m) (Fin.last m))
      (y := (-1 : x.K)) (by rw [norm_neg, norm_one]; exact h2.ne)
    rw [← sub_eq_add_neg, norm_neg, norm_one, max_eq_right h2.le] at this
    linarith

theorem tA_snoc_zero_eq_Mb (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) : tA D (Fin.snoc a 0 : Fin (m + 1) → ℤ) = MirabolicElement₂ (tA D a) 0 := by
  refine Units.ext ?_
  rw [Mb_val_eq_B4]
  show diagonal _ = B4 (diagonal fun i => (D.ϖ ^ a i).val) 0 0 1
  refine Matrix.ext fun i j => ?_
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [diagonal_apply, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

theorem weight (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) :
    (∏ i : Fin (m + 1), (x.q : ℂ) ^ ((((m + 1 : ℕ) : ℤ) - 1 - 2 * i) * (Fin.snoc a 0 : Fin (m + 1) → ℤ) i)) =
      (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i) * a i)) * ((‖(tA D a).val.det‖ : ℂ))⁻¹ := by
  have hq : (x.q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← residueCard_real_eq_natCast]; exact Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne'
  have h : ∀ S : Finset (Fin m), ∏ i ∈ S, (x.q : ℂ) ^ a i = (x.q : ℂ) ^ (∑ i ∈ S, a i) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_zero, zpow_zero, mul_one, norm_det_tA, _root_.inv_zpow', _root_.zpow_neg,
    Complex.ofReal_inv, inv_inv, Complex.ofReal_zpow, residueCard_real_eq_natCast, Complex.ofReal_natCast, ← h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.snoc_castSucc, ← zpow_add₀ hq, Fin.val_castSucc]
  congr 1
  push_cast
  ring

theorem continuous_Au (h : m ≤ n) : Continuous (UpperLeftBlockUnit (x := x) h) := by
  refine (a5_avg.emb).continuous_iff.2 ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun a : x.G m => upperLeftBlockEmbed n a.val i j
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp
      (Units.continuous_val (M := Matrix (Fin m) (Fin m) x.K)))
  · exact continuous_const
  · exact continuous_const

theorem pointwise (D : LocalCorrespondence.Ms x) {V : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)} (hc : IsCompact V)
    (hmul : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) {W' : x.G (m + 1) → ℂ} (hW' : Good D.ψ⁻¹ W') (hS : SpecialD D V W')
    (hn : m + 1 ≤ n) {W : x.G n → ℂ} (hW : Good D.ψ W) (h1 : W 1 = 1)
    (hP : ∀ (g p : x.G n), (∃ p' : x.G (m + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last m) i = if i = Fin.last m then 1 else 0) ∧ p.val = upperLeftBlockEmbed n p'.val) → W (g * p) = W g)
    (z : ℂ) (h : x.G m) :
    W (UpperLeftBlockUnit hn (MirabolicElement₂ h 0)) * W' (MirabolicElement₂ h 0) * ((‖h.val.det‖ : ℂ)) ^ z * ((‖h.val.det‖ : ℂ))⁻¹ =
      (conj (W' 1))⁻¹ * (W' (MirabolicElement₂ h 0) * conj (W' (MirabolicElement₂ h 0))) := by
  by_cases h0 : W' (MirabolicElement₂ h 0) = 0
  · simp [h0]
  have hS' := hS
  obtain ⟨hsupp, hval, hW1, -⟩ := hS
  obtain ⟨u, p, hu, hpV, e⟩ := hsupp h 0 (by rw [mirab_eq, ← Mb_val_eq_B4, ev_val]; exact h0)
  rw [mirab_eq, ← Mb_val_eq_B4] at e
  set p' : x.G (m + 1) := u⁻¹ * MirabolicElement₂ h 0 with hp'
  have hp : p'.val = p := by rw [hp', Units.val_mul, e, Units.inv_mul_cancel_left]
  have huu : IsUnitriangularElement u := hu
  have hrow : ∀ j, p (Fin.last m) j = if j = Fin.last m then 1 else 0 := fun j => by
    have := congrFun (congrFun e (Fin.last m)) j
    have hz : ∀ b : Fin (m + 1), b ≠ Fin.last m → u.val (Fin.last m) b * p b j = 0 := fun b hb =>
      mul_eq_zero_of_left (hu.1 (show b < Fin.last m from lt_of_le_of_ne (Fin.le_last b) hb)) _
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last m) (fun b _ hb => hz b hb) (by simp), hu.2, one_mul] at this
    rw [← this, Mb_val_eq_B4]
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [(Fin.castSucc_lt_last _).ne]
  obtain ⟨A, c, r, d, eB⟩ := exists_eq_borderedMatrix p
  have hd : d = 1 := by simpa [eB] using hrow (Fin.last m)
  have hr : r = 0 := funext fun j => by simpa [eB, (Fin.castSucc_lt_last j).ne] using hrow j.castSucc
  subst hd hr
  have hA : A.det ≠ 0 := by
    have := GeneralLinearGroup.det_ne_zero p'
    rwa [hp, eB, det_mirabolicBlock] at this
  set h' : x.G m := GeneralLinearGroup.mkOfDetNeZero A hA
  have hp2 : p' = MirabolicElement₂ h' c := Units.ext (hp.trans eB)
  have hd1 : ‖h'.val.det‖ = 1 := unit_det D hc hmul hW' hS' h' c (by rw [← hp2, hp]; exact hpV)
  have hdet : h.val.det = h'.val.det := by
    have := congrArg Matrix.det e
    rwa [det_mul, det_of_upperTriangular hu.1, Finset.prod_congr rfl fun i _ => hu.2 i, Finset.prod_const_one,
      one_mul, eB, Mb_val_eq_B4, det_mirabolicBlock, det_mirabolicBlock] at this
  have hMb : MirabolicElement₂ h 0 = u * p' := by rw [hp', mul_inv_cancel_left]
  have hWp : W' p' = W' 1 := by
    have := hval h' c (by rw [mirab_eq, ← Mb_val_eq_B4, ← hp2, hp]; exact hpV)
    rwa [mirab_eq, ← Mb_val_eq_B4, ev_val, ← hp2] at this
  have hWA : W (UpperLeftBlockUnit hn p') = 1 := by
    rw [← h1, ← hP 1 (UpperLeftBlockUnit hn p') ⟨p', by rw [hp]; exact hpV, by rw [hp]; exact hrow, rfl⟩, one_mul]
  rw [hdet, hd1, Complex.ofReal_one, Complex.one_cpow, inv_one, mul_one, mul_one, hMb, apply_embed_unitriangular_mul hW hn huu,
    Good.left hW' huu, hWA, hWp, inv_chi, map_mul, Complex.conj_conj, mul_one]
  have h2 := chi_conj D.ψ (su u.val)
  field_simp [(map_ne_zero _).2 hW1]

end ArtinGaloisProofs.a5x_one

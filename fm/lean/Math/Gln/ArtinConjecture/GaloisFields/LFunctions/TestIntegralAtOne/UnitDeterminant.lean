import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.LastRowSlice
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_one
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {m : ℕ}
local instance instBorelSpaceK_artinConjecture_3 : BorelSpace x.K := ⟨rfl⟩
local instance instBorelSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO_artinConjecture : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

theorem residueCard_real_eq_natCast (x : LocalCorrespondence.LF) : qv x.v = (x.q : ℝ) := rfl

theorem norm_uniformizer_zpow_eq_inv_zpow (D : LocalCorrespondence.Ms x) (a : ℤ) : ‖(D.ϖ ^ a).val‖ = (qv x.v)⁻¹ ^ a := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, LocalCorrespondence.LocalFunctionalEquation.norm_pi]

def tA (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) : x.G m :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => (D.ϖ ^ a i).val) (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _)

theorem norm_det_tA (D : LocalCorrespondence.Ms x) (a : Fin m → ℤ) : ‖(tA D a).val.det‖ = (qv x.v)⁻¹ ^ (∑ i, a i) := by
  show ‖(diagonal fun i => (D.ϖ ^ a i).val).det‖ = _
  rw [det_diagonal, norm_prod]
  simp only [norm_uniformizer_zpow_eq_inv_zpow]
  have h : ∀ S : Finset (Fin m), ∏ i ∈ S, (qv x.v)⁻¹ ^ a i = (qv x.v)⁻¹ ^ (∑ i ∈ S, a i) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (inv_ne_zero (residueCard_pos₃ x.v).ne')]
  exact h _

theorem ev_t (D : LocalCorrespondence.Ms x) (f : x.G m → ℂ) (a : Fin m → ℤ) (k : x.G m) :
    LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.val) = f (tA D a * k) :=
  ev_val f (tA D a * k)

theorem exists_iwasawa_unitriangular_torus_compact (D : LocalCorrespondence.Ms x) (g : x.G m) : ∃ (u : x.G m) (a : Fin m → ℤ) (κ : RamanujanSelberg.KO x.v m),
    IsUnitriangularElement u ∧ g = u * tA D a * κ.1 := by
  obtain ⟨u, a, k, hk, hu, e⟩ := iwasawa_GL g
  obtain ⟨w, hw, ew⟩ := LocalCorrespondence.LocalFunctionalEquation.exists_unit_diagonal_uniformizer_pow D a
  have ht : tA D a = tμ m x.v a * dg w := Units.ext ew
  have hd : dg w ∈ IntegralGLSubgroup x.v (Fin m) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    rw [diagonalGL_val, diagonal_apply]; split_ifs
    · exact (hw i).le
    · simp, by rw [diagonalGL_val, det_diagonal, norm_prod, Finset.prod_eq_one fun i _ => hw i]⟩
  refine ⟨u, a, ⟨(dg w)⁻¹ * k, (LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL x m).symm ▸ mul_mem (inv_mem hd) hk⟩, UU_of_UT_val hu, ?_⟩
  rw [ht, e]; group

theorem near_Mb_zero_of_near {M : x.G m} {ε : ℝ} (h0 : 0 ≤ ε) (h : a5_avg.Near M ε) : a5_avg.Near (MirabolicElement₂ M 0) ε := by
  intro i j
  rw [Matrix.sub_apply, Mb_val_eq_B4, ← borderedMatrix_one (K := x.K) (n := m)]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp only [borderedMatrix_last_last, borderedMatrix_last_castSucc, borderedMatrix_castSucc_last, borderedMatrix_castSucc_castSucc, Pi.zero_apply, sub_self, norm_zero, h0]
  exact h i' j'

theorem norm_chi (ψ : AddChar x.K Circle) (a : x.K) : ‖(ψ a : ℂ)‖ = 1 := Circle.norm_coe _

theorem su_Mb_zero_eq (u : x.G m) : su (MirabolicElement₂ u 0).val = su u.val := by
  rw [Mb_val_eq_B4]
  unfold su
  rw [Fin.sum_univ_castSucc]
  have e1 : (∑ j : Fin (m + 1), if (Fin.last m).val + 1 = j.val then B4 u.val 0 0 1 (Fin.last m) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by rw [Fin.val_last]; omega)
  rw [e1, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp

theorem gauge (D : LocalCorrespondence.Ms x) {W : x.G (m + 1) → ℂ} (hW : Good D.ψ⁻¹ W) {ε : ℝ} (ε0 : 0 < ε)
    (hε : a5_avg.Inv W ε) : ∃ c : ℕ, ∀ (a : Fin m → ℤ) (κ : RamanujanSelberg.KO x.v m), W (MirabolicElement₂ (tA D a * κ.1) 0) ≠ 0 →
      ∀ i j : Fin m, i.val + 1 = j.val → -(c : ℤ) ≤ a i - a j := by
  obtain ⟨c0, h0⟩ := AddChar.ne_one_iff.1 D.ne
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (div_pos ε0 (by positivity : (0 : ℝ) < ‖c0‖ + 1))
    (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ x.v))
  refine ⟨c, fun a κ hne i j hij => ?_⟩
  by_contra hcon; push Not at hcon
  have hne' : i ≠ j := fun e => by rw [e] at hij; omega
  set t : x.K := (D.ϖ ^ (a j - a i)).val * (-c0)
  have ht : ‖t‖ ≤ ε := by
    rw [norm_mul, norm_uniformizer_zpow_eq_inv_zpow, norm_neg]
    calc (qv x.v)⁻¹ ^ (a j - a i) * ‖c0‖ ≤ (qv x.v)⁻¹ ^ (c : ℤ) * ‖c0‖ := mul_le_mul_of_nonneg_right
          (zpow_le_zpow_right_of_le_one₀ (inv_pos.2 (residueCard_pos₃ x.v)) (inv_le_one_of_one_le₀ (one_lt_residueCard₇ x.v).le) (by omega))
          (norm_nonneg _)
      _ ≤ ε := by
        rw [zpow_natCast]
        refine (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg c0]
  have sq : ∀ t : x.K, Matrix.single i j t * Matrix.single i j t = 0 := fun t => by
    rw [Matrix.single_mul_single_of_ne]
    exact Ne.symm hne'
  set u : x.G m := u1 (Matrix.single i j t) (sq _)
  set u' : x.G m := u1 (Matrix.single i j (-c0)) (sq _)
  have hcomm : tA D a * u = u' * tA D a := by
    refine Units.ext ?_
    show diagonal (fun i => (D.ϖ ^ a i).val) * (1 + Matrix.single i j t) =
      (1 + Matrix.single i j (-c0)) * diagonal (fun i => (D.ϖ ^ a i).val)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    refine Matrix.ext fun r s => ?_
    rw [diagonal_mul, mul_diagonal]
    by_cases h : i = r ∧ j = s
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.single_apply_same, Matrix.single_apply_same, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add,
        add_sub_cancel, mul_comm]
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ h, Matrix.single_apply_of_ne _ _ _ _ _ h, mul_zero, zero_mul]
  have hM : a5_avg.Near (κ.1⁻¹ * u * κ.1) ε := by
    have hb : a5_avg.Bd (Matrix.single i j t : Matrix (Fin m) (Fin m) x.K) ε := fun r s => by
      rw [Matrix.single_apply]; split_ifs
      · exact ht
      · simpa using ε0.le
    have := ((a5_avg.Bd.mul (a := 1) (integral_and_inv_integral_of_maximalCompact κ).2 hb zero_le_one ε0.le).mul (b := 1) (integral_and_inv_integral_of_maximalCompact κ).1
      (by positivity) zero_le_one).mono (b := ε) (by simp)
    unfold a5_avg.Near
    rw [show (κ.1⁻¹ * u * κ.1).val - 1 = (κ.1⁻¹).val * Matrix.single i j t * κ.1.val from by
      rw [Units.val_mul, Units.val_mul, show u.val = 1 + Matrix.single i j t from rfl, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_one, Units.inv_mul, add_sub_cancel_left]]
    exact this
  have hu' : IsUnitriangularElement u' := by
    refine UU_of_UT_val fun r s hrs => ?_
    show (1 + Matrix.single i j (-c0) : Matrix (Fin m) (Fin m) x.K) r s = _
    rw [Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _ (fun h => by
      obtain ⟨rfl, rfl⟩ := h; have : j.val ≤ i.val := hrs; omega), add_zero]
  have hsu : su u'.val = -c0 := by
    unfold su
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [if_pos hij]
      show (1 + Matrix.single i j (-c0) : Matrix (Fin m) (Fin m) x.K) i j = _
      simp [one_apply_ne hne']
    · intro s _ hs; rw [if_neg]; exact fun e => hs (Fin.ext (by omega))
    · simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with e
      · show (1 + Matrix.single i j (-c0) : Matrix (Fin m) (Fin m) x.K) r s = 0
        rw [Matrix.add_apply, Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hr h.1.symm),
          one_apply_ne (fun h => by rw [h] at e; omega), add_zero]
      · rfl
    · simp
  have key : W (MirabolicElement₂ (tA D a * κ.1) 0) = ((D.ψ⁻¹) (-c0) : ℂ) * W (MirabolicElement₂ (tA D a * κ.1) 0) := by
    conv_lhs => rw [← hε _ _ (near_Mb_zero_of_near ε0.le hM)]
    rw [mirabolicElement_mul, Matrix.mulVec_zero, add_zero,
      show tA D a * κ.1 * (κ.1⁻¹ * u * κ.1) = tA D a * u * κ.1 by group, hcomm, mul_assoc]
    rw [show MirabolicElement₂ (u' * (tA D a * κ.1)) 0 = MirabolicElement₂ u' 0 * MirabolicElement₂ (tA D a * κ.1) 0 by rw [mirabolicElement_mul, Matrix.mulVec_zero, add_zero],
      Good.left hW (UU_Mb_of_UU hu' 0), su_Mb_zero_eq, hsu]
  have := (mul_eq_right₀ hne).1 key.symm
  rw [AddChar.inv_apply, neg_neg, Circle.coe_eq_one] at this
  exact h0 this

theorem neg_mul_le_sum_modulus_exponent {c : ℕ} {a : Fin m → ℤ} (h : ∀ i j : Fin m, i.val + 1 = j.val → -(c : ℤ) ≤ a i - a j) :
    -((m : ℤ) * ((m * m * c : ℕ) : ℤ)) ≤ ∑ i : Fin m, ((m : ℤ) - 1 - 2 * i) * a i := by
  have hd : ∀ (d : ℕ) (i j : Fin m), i.val + d = j.val → -((d * c : ℕ) : ℤ) ≤ a i - a j := by
    intro d
    induction d with
    | zero => intro i j e; rw [show i = j from Fin.ext (by omega)]; simp
    | succ d ih =>
      intro i j e
      have h1 := ih i ⟨i.val + d, by omega⟩ rfl
      have h2 := h ⟨i.val + d, by omega⟩ j (by simp; omega)
      push_cast at h1 h2 ⊢
      linarith
  have hr : ∀ i : Fin m, (i.rev.val : ℤ) = (m : ℤ) - 1 - i := fun i => by
    rw [Fin.val_rev]; omega
  have e : ∑ i : Fin m, ((m : ℤ) - 1 - 2 * i) * a i = ∑ i : Fin m, -((m : ℤ) - 1 - 2 * i) * a i.rev := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.revPerm_apply, hr]; ring
  have hb : ∀ i : Fin m, -((m * m * c : ℕ) : ℤ) ≤ ((m : ℤ) - 1 - 2 * i) * (a i - a i.rev) := fun i => by
    have hi := i.isLt
    have hc : (0 : ℤ) ≤ c := by positivity
    rcases le_total i.val i.rev.val with hle | hle
    · have := hd (i.rev.val - i.val) i i.rev (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hle, hr] at this
      have h1 : (0 : ℤ) ≤ (m : ℤ) - 1 - 2 * i := by have := hr i; omega
      have h2 : ((m : ℤ) - 1 - 2 * i) ≤ m := by omega
      push_cast
      nlinarith [mul_le_mul h2 h2 h1 (by positivity), mul_le_mul_of_nonneg_left this h1]
    · have := hd (i.val - i.rev.val) i.rev i (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hle, hr] at this
      have h1 : (0 : ℤ) ≤ -((m : ℤ) - 1 - 2 * i) := by have := hr i; omega
      have h2 : -((m : ℤ) - 1 - 2 * i) ≤ m := by omega
      push_cast
      nlinarith [mul_le_mul h2 h2 h1 (by positivity), mul_le_mul_of_nonneg_left this h1]
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hb i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_sub, Finset.sum_sub_distrib] at this
  simp only [neg_mul, Finset.sum_neg_distrib] at e
  rw [nsmul_eq_mul] at this
  nlinarith [Int.natCast_nonneg (m * (m * m * c))]

theorem mirab_pow (h : x.G m) (c : Fin m → x.K) : ∀ k : ℕ, ∃ c', (MirabolicElement₂ h c) ^ (k + 1) = MirabolicElement₂ (h ^ (k + 1)) c'
  | 0 => ⟨c, by simp⟩
  | k + 1 => by
    obtain ⟨c', e⟩ := mirab_pow h c k
    exact ⟨_, by rw [pow_succ, e, mirabolicElement_mul, ← pow_succ]⟩

theorem unit_det (D : LocalCorrespondence.Ms x) {V : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)} (hc : IsCompact V)
    (hmul : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) {W : x.G (m + 1) → ℂ} (hW : Good D.ψ⁻¹ W) (hS : SpecialD D V W)
    (h : x.G m) (c : Fin m → x.K) (hp : (MirabolicElement₂ h c).val ∈ V) : ‖h.val.det‖ = 1 := by
  obtain ⟨-, hval, hW1, hkir⟩ := hS
  have hpow : ∀ k, ∃ c', (MirabolicElement₂ (h ^ (k + 1)) c').val ∈ V := fun k => by
    obtain ⟨c', e⟩ := mirab_pow h c k
    refine ⟨c', e ▸ ?_⟩
    clear e
    induction k with
    | zero => simpa using hp
    | succ k ih => rw [pow_succ, Units.val_mul]; exact hmul _ ih _ hp
  have hdpos : 0 < ‖h.val.det‖ := norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero h)
  rcases lt_trichotomy ‖h.val.det‖ 1 with hlt | heq | hgt
  rotate_left
  · exact heq
  · exfalso
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
      (f := fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K => M.det) (continuous_id.matrix_det.continuousOn)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hgt
    obtain ⟨c', hc'⟩ := hpow k
    have := hB _ hc'
    rw [Mb_val_eq_B4, det_mirabolicBlock, Units.val_pow_eq_pow_val, det_pow, norm_pow] at this
    have := pow_le_pow_right₀ hgt.le (Nat.le_add_right k 1)
    linarith
  exfalso
  have := D.haar
  have := D.haarK m
  have := compactSpace_maximalCompact₂ x m
  obtain ⟨U, hU, hU1, hUW⟩ := hW.2
  obtain ⟨ε, ε0, hε⟩ := a5_avg.radius hU hU1
  have hI : a5_avg.Inv W ε := fun g k hk => hUW g k (hε k hk)
  obtain ⟨C, hC⟩ := gauge D hW ε0 hI
  choose c' hc' using hpow
  have hn : ∀ k, ‖W (MirabolicElement₂ (h ^ (k + 1)) 0)‖ = ‖W 1‖ := fun k => by
    have hv := hval (h ^ (k + 1)) (c' k) (by rw [mirab_eq]; exact hc' k)
    rw [mirab_eq, ← Mb_val_eq_B4, ev_val, Mb_eq_Mb_one_mul_Mb_zero, Good.left hW (UU_Mb_of_UU isUnitriangularElement_one _)] at hv
    rw [← hv, norm_mul, norm_chi, one_mul]
  choose u a κ hu he using fun k => exists_iwasawa_unitriangular_torus_compact D (h ^ (k + 1))
  have hn' : ∀ k, ‖W (MirabolicElement₂ (tA D (a k) * (κ k).1) 0)‖ = ‖W 1‖ := fun k => by
    rw [← hn k, he k, mul_assoc (u k), show MirabolicElement₂ (u k * (tA D (a k) * (κ k).1)) 0 =
      MirabolicElement₂ (u k) 0 * MirabolicElement₂ (tA D (a k) * (κ k).1) 0 by rw [mirabolicElement_mul, Matrix.mulVec_zero, add_zero],
      Good.left hW (UU_Mb_of_UU (hu k) 0), norm_mul, norm_chi, one_mul]
  have hdet : ∀ k, ‖h.val.det‖ ^ (k + 1) = (qv x.v)⁻¹ ^ (∑ i, a k i) := fun k => by
    have := congrArg (fun g : x.G m => ‖g.val.det‖) (he k)
    have hu1 : (u k).val.det = 1 := by
      rw [det_of_upperTriangular (hu k).1]; simp [(hu k).2]
    simpa only [Units.val_pow_eq_pow_val, det_pow, norm_pow, Units.val_mul, det_mul, norm_mul, hu1, norm_one,
      one_mul, norm_det_tA, norm_det_eq_one_of_integral, mul_one] using this
  have hinj : Function.Injective a := fun k l e => by
    have := (hdet k).trans (by rw [e]) |>.trans (hdet l).symm
    exact Nat.succ_injective ((pow_right_injective₀ hdpos hlt.ne) this)
  set f : (Fin m → ℤ) → ℂ := fun a => (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i) * a i)) *
    ∫ k, LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val)))
      (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m with hf
  have hsum : Summable f := by
    by_contra hns
    exact hW1 (by
      have h0 : kirillovInnerProduct D W W = 0 := tsum_eq_zero_of_not_summable hns
      rw [h0] at hkir
      simpa using hkir.symm)
  have hWc : Continuous W := Good.cont hW
  set N : Set (RamanujanSelberg.KO x.v m) := {k | a5_avg.Near k.1 ε}
  have hNo : IsOpen N := by
    simp only [N, a5_avg.Near, a5_avg.Bd, Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hc : Continuous fun k : RamanujanSelberg.KO x.v m => k.1.val i j - (1 : Matrix (Fin m) (Fin m) x.K) i j :=
      ((continuous_apply j).comp ((continuous_apply i).comp vf_cont)).sub continuous_const
    simpa [Set.preimage, closedBall, dist_eq_norm] using (IsUltrametricDist.isOpen_closedBall (0 : x.K) ε0.ne').preimage hc
  have hN1 : (1 : RamanujanSelberg.KO x.v m) ∈ N := fun i j => by simpa using ε0.le
  have hNpos : 0 < (D.dk m).real N := ENNReal.toReal_pos (hNo.measure_pos _ ⟨1, hN1⟩).ne' (measure_ne_top _ _)
  set E : ℝ := (qv x.v) ^ (-((m : ℤ) * ((m * m * C : ℕ) : ℤ))) * (Complex.normSq (W 1) * (D.dk m).real N)
  have hE : 0 < E := mul_pos (zpow_pos (residueCard_pos₃ x.v) _) (mul_pos (Complex.normSq_pos.2 hW1) hNpos)
  have hlow : ∀ k, E ≤ ‖f (a k)‖ := fun k => by
    set g : RamanujanSelberg.KO x.v m → ℝ := fun z => Complex.normSq (W (MirabolicElement₂ (tA D (a k) * z.1) 0)) with hg
    have hgc : Continuous g := Complex.continuous_normSq.comp
      (hWc.comp (continuous_Mb_zero.comp (continuous_const.mul continuous_subtype_val)))
    have hgi : Integrable g (D.dk m) := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hge : Complex.normSq (W 1) * (D.dk m).real N ≤ ∫ z, g z ∂D.dk m := by
      set N' : Set (RamanujanSelberg.KO x.v m) := (fun z => (κ k)⁻¹ * z) ⁻¹' N
      have hN' : MeasurableSet N' := (hNo.preimage (continuous_const_mul _)).measurableSet
      calc Complex.normSq (W 1) * (D.dk m).real N = ∫ z in N', Complex.normSq (W 1) ∂D.dk m := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, measureReal_def, measure_preimage_mul]
        _ = ∫ z in N', g z ∂D.dk m := setIntegral_congr_fun hN' fun z hz => by
            show _ = g z
            have h1 : MirabolicElement₂ (tA D (a k) * z.1) 0 = MirabolicElement₂ (tA D (a k) * (κ k).1) 0 * MirabolicElement₂ ((κ k).1⁻¹ * z.1) 0 := by
              rw [mirabolicElement_mul, Matrix.mulVec_zero, add_zero]; group
            simp only [g]
            rw [h1, hI _ _ (near_Mb_zero_of_near ε0.le (show a5_avg.Near ((κ k).1⁻¹ * z.1) ε from hz)),
              Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn']
        _ ≤ _ := setIntegral_le_integral hgi (ae_of_all _ fun z => Complex.normSq_nonneg _)
    have hfe : f (a k) = (((qv x.v) ^ (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i) * a k i) * ∫ z, g z ∂D.dk m : ℝ) : ℂ) := by
      rw [hf]
      simp only [ev_t, ev_d1_eq_apply_Mb, Complex.mul_conj]
      rw [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_zpow, residueCard_real_eq_natCast, Complex.ofReal_natCast]
      congr 1
      have hq : (x.q : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← residueCard_real_eq_natCast]; exact Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne'
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hq, ih]
    rw [hfe, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have hW0 : W (MirabolicElement₂ (tA D (a k) * (κ k).1) 0) ≠ 0 := fun e0 => by
      have := hn' k; rw [e0, norm_zero] at this; exact hW1 (norm_eq_zero.1 this.symm)
    refine mul_le_mul ?_ hge (mul_nonneg (Complex.normSq_nonneg _) hNpos.le) (zpow_nonneg (residueCard_pos₃ x.v).le _)
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ x.v).le (neg_mul_le_sum_modulus_exponent (hC _ _ hW0))
  have ht := (hsum.tendsto_cofinite_zero.comp (hinj.tendsto_cofinite)).norm
  rw [Nat.cofinite_eq_atTop, norm_zero] at ht
  exact absurd (ge_of_tendsto ht (Eventually.of_forall hlow)) (not_le.2 hE)

end ArtinGaloisProofs.a5x_one

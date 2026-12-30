import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.IwasawaBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer Matrix
open scoped BigOperators
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_LineContract
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {w : Pl E}

def clr (k : Matrix (Fin N) (Fin N) (Fv E w)) : Matrix (Fin N) (Fin N) (Fv E w) :=
  fun i j => if h : (j : ℕ) < (i : ℕ) then
    (((k.submatrix (Fin.castLE i.2.le) (Fin.castLE i.2.le)).det)⁻¹ •
      ((fun l => k i (Fin.castLE i.2.le l)) ᵥ* (k.submatrix (Fin.castLE i.2.le) (Fin.castLE i.2.le)).adjugate)) ⟨j, h⟩
  else 0

theorem clr_mul_of_leading_minors {k : Matrix (Fin N) (Fin N) (Fv E w)}
    (h : ∀ i hi, ‖(k.submatrix (Fin.castLE (n := i) hi) (Fin.castLE hi)).det‖ = 1) {i l : Fin N} (hli : l < i) :
    (clr k * k) i l = k i l := by
  have hi := i.2.le
  set B := k.submatrix (Fin.castLE hi) (Fin.castLE hi) with hB
  set row : Fin (i : ℕ) → Fv E w := fun l => k i (Fin.castLE hi l) with hr
  set c := B.det⁻¹ • (row ᵥ* B.adjugate) with hc
  have h1 : (clr k * k) i l = ∑ m : Fin (i : ℕ), c m * B m ⟨l, hli⟩ := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective (Fin.castLE hi) (Fin.castLE_injective _) _ _ (fun x hx => ?_) fun m => ?_).symm
    · have : ¬ (x : ℕ) < (i : ℕ) := fun hlt => hx ⟨⟨x, hlt⟩, Fin.ext rfl⟩
      simp [clr, this]
    · have hm : ((Fin.castLE hi m : Fin N) : ℕ) < (i : ℕ) := m.2
      simp only [clr, dif_pos hm]; rfl
  rw [h1]
  show (c ᵥ* B) ⟨l, hli⟩ = _
  have hd : B.det ≠ 0 := norm_ne_zero_iff.1 (by rw [hB, h _ hi]; exact one_ne_zero)
  rw [hc, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one,
    smul_smul, inv_mul_cancel₀ hd, one_smul]
  rfl

theorem clr_le_of_leading_minors {k : Matrix (Fin N) (Fin N) (Fv E w)} (hk : IsIntegralMatrix₃ w k)
    (h : ∀ i hi, ‖(k.submatrix (Fin.castLE (n := i) hi) (Fin.castLE hi)).det‖ = 1) : IsIntegralMatrix₃ w (clr k) := fun i j => by
  unfold clr
  split_ifs with hlt
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, h _ i.2.le, inv_one, one_mul]
    refine norm_sum_le_of_le_local _ _ zero_le_one fun m _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hk _ _) (norm_nonneg _) (IsIntegralMatrix₃.adjugate (fun a b => hk _ _) _ _)
  · simp

theorem dominance_of_unit_leading_minors {G r H : ℕ} (hG : r ≤ G) (hH : r ≤ H) {k : GL (Fin N) (Fv E w)} (hk : k ∈ IntegralGLSubgroup w (Fin N))
    (h : ∀ i hi, ‖(k.val.submatrix (Fin.castLE (n := i) hi) (Fin.castLE hi)).det‖ = 1) :
    ∃ j1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r, ∃ d : Fin N → (Fv E w)ˣ, (∀ i, ‖(d i).val‖ = 1) ∧ ∃ j2 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r,
      tμ N w (ap G) * k * tμ N w (ap H) = j1 * dg d * tμ N w (ap G + ap H) * j2 := by
  let L : Matrix (Fin N) (Fin N) (Fv E w) := 1 - clr k.val
  have hC : ∀ i j, i ≤ j → clr k.val i j = 0 := fun i j hij => by
    have : ¬ (j : ℕ) < (i : ℕ) := not_lt.2 hij
    simp [clr, this]
  have hL : L.det = 1 := by
    rw [det_of_lowerTriangular]
    · exact Finset.prod_eq_one fun i _ => by simp [L, hC i i le_rfl]
    · intro a b hab
      have hab' : a < b := hab
      simp [L, hC a b hab'.le, one_apply_ne hab'.ne]
  let l : GL (Fin N) (Fv E w) := GeneralLinearGroup.mkOfDetNeZero L (by rw [hL]; exact one_ne_zero)
  have lv : l.val = L := rfl
  have hLI : IsIntegralMatrix₃ w L := by
    rw [show L = 1 + -clr k.val from sub_eq_add_neg _ _]; exact IsIntegralMatrix₃.one.add (clr_le_of_leading_minors (mem_integralGLSubgroup.1 hk).1 h).neg
  have hl : l ∈ IntegralGLSubgroup w (Fin N) := mem_integralGL_iff_norm_det.2 ⟨by rw [lv]; exact hLI, by rw [lv, hL, norm_one]⟩
  have hb : l * k ∈ IntegralGLSubgroup w (Fin N) := mul_mem hl hk
  have hbI := (mem_integralGLSubgroup.1 hb).1
  have hup : ∀ i j, j < i → (l * k).val i j = 0 := fun i j hji => by
    rw [Units.val_mul, lv, show L = 1 - clr k.val from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
      clr_mul_of_leading_minors h hji, sub_self]
  have hdiag : ∀ i, ‖(l * k).val i i‖ = 1 := fun i => by
    have e := norm_det_K hb
    rw [det_of_upperTriangular (fun a b hab => hup a b hab), norm_prod] at e
    refine le_antisymm (hbI i i) ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at e
    rw [← e]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hbI a a)
  let d : Fin N → (Fv E w)ˣ := fun i => Units.mk0 _ (norm_ne_zero_iff.1 (by rw [hdiag i]; exact one_ne_zero))
  have hd : dg d ∈ IntegralGLSubgroup w (Fin N) := diagonal_mem_integralGL_iff.2 hdiag
  let u := (dg d)⁻¹ * (l * k)
  have hu : u ∈ IntegralGLSubgroup w (Fin N) := mul_mem (inv_mem hd) hb
  have huv : ∀ a b, u.val a b = ((l * k).val a a)⁻¹ * (l * k).val a b := fun a b => by
    have e : ((dg d)⁻¹).val = diagonal fun i => ((d i)⁻¹).val := rfl
    simp only [u]
    rw [Units.val_mul, e, diagonal_mul, Units.val_inv_eq_inv_val]
    rfl
  have huT : UniT u := fun a b hab => by
    rw [huv]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hdiag]; exact one_ne_zero)), one_apply_eq]
    · rw [hup a b hlt, mul_zero, one_apply_ne hlt.ne']
  have hj1 : tμ N w (ap G) * l * (tμ N w (ap G))⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r := by
    refine mem_principalCongruence_of_det_eq_one ?_ fun a b => ?_
    · rw [Units.val_mul, Units.val_mul, det_mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_mul, lv, hL]
    · rcases eq_or_ne a b with rfl | hne
      · have : (tμ N w (ap G) * l * (tμ N w (ap G))⁻¹).val a a = 1 := by
          rw [tμ, diagonalGL_conj_val, lv]; simp [L, hC a a le_rfl]
          exact mul_inv_cancel₀ (zpow_ne_zero _ (unif w).ne_zero)
        rw [Matrix.sub_apply, this, one_apply_eq, sub_self, norm_zero]
        exact pow_nonneg (inv_nonneg.2 (residueCard_pos₃ w).le) _
      · rw [Matrix.sub_apply, one_apply_ne hne, sub_zero, norm_tμ_conj, qv_inv_pow]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [lv]; simp [L, hC a b hlt.le, one_apply_ne hne]; exact pow_nonneg (residueCard_pos₃ w).le _
        · refine (mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ w) _).le (hLI a b)).trans
            (zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le ?_)
          have h3 : G * (b : ℕ) + G ≤ G * (a : ℕ) := (Nat.mul_succ G b).symm.le.trans (Nat.mul_le_mul_left G hlt)
          have : ((G * (b : ℕ) + G : ℕ) : ℤ) ≤ ((G * (a : ℕ) : ℕ) : ℤ) := by exact_mod_cast h3
          simp only [ap]
          push_cast at this
          omega
  have hj2 : (tμ N w (ap H))⁻¹ * u * tμ N w (ap H) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N r := by
    have h' := norm_tμ_conj (v := w) (-ap H) u
    have h0 := huT.conj_diagonalGL (fun l => unif w ^ (-ap H : Fin N → ℤ) l)
    rw [tμ_neg, inv_inv] at h'
    rw [← tμ, tμ_neg, inv_inv] at h0
    refine mem_principalCongruence_of_det_eq_one h0.det fun a b => ?_
    rcases le_or_gt b a with hba | hab
    · rw [Matrix.sub_apply, h0 a b hba, sub_self, norm_zero]
      exact pow_nonneg (inv_nonneg.2 (residueCard_pos₃ w).le) _
    · rw [Matrix.sub_apply, one_apply_ne hab.ne, sub_zero, h', qv_inv_pow]
      refine (mul_le_of_le_one_right (zpow_pos (residueCard_pos₃ w) _).le ((mem_integralGLSubgroup.1 hu).1 a b)).trans
        (zpow_le_zpow_right₀ (one_lt_residueCard₇ w).le ?_)
      have h3 : H * (a : ℕ) + H ≤ H * (b : ℕ) := (Nat.mul_succ H a).symm.le.trans (Nat.mul_le_mul_left H hab)
      have : ((H * (a : ℕ) + H : ℕ) : ℤ) ≤ ((H * (b : ℕ) : ℕ) : ℤ) := by exact_mod_cast h3
      simp only [Pi.neg_apply, ap]
      push_cast at this
      omega
  refine ⟨_, inv_mem hj1, d, hdiag, _, hj2, ?_⟩
  have hc : dg d * tμ N w (ap G) = tμ N w (ap G) * dg d := by
    rw [tμ, ← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]
  have ek : k = l⁻¹ * (dg d * u) := by simp only [u]; group
  calc tμ N w (ap G) * k * tμ N w (ap H)
      = (tμ N w (ap G) * l * (tμ N w (ap G))⁻¹)⁻¹ * (tμ N w (ap G) * dg d) * u * tμ N w (ap H) := by
        conv_lhs => rw [ek]
        group
    _ = _ := by rw [← hc, tμ_add]; group

theorem abel {n : ℕ} : ∀ (d : Fin n → ℤ) (a : Fin n → ℝ) (c : ℝ), StrictMono a →
    (∀ i hi, 0 ≤ ps d i hi) → (∀ i, a i < c) →
    ∑ i, (d i : ℝ) * a i ≤ (ps d n le_rfl : ℝ) * c ∧ (d ≠ 0 → ∑ i, (d i : ℝ) * a i < (ps d n le_rfl : ℝ) * c) := by
  induction n with
  | zero => intro d a c _ _ _; exact ⟨by simp [ps], fun h => absurd (funext fun i => i.elim0) h⟩
  | succ n ih =>
    intro d a c ha hd hc
    let d' : Fin n → ℤ := fun i => d i.castSucc
    let a' : Fin n → ℝ := fun i => a i.castSucc
    have e : ps d (n + 1) le_rfl = ps d' n le_rfl + d (Fin.last n) := by
      simp [ps, Fin.sum_univ_castSucc, d']
    obtain ⟨h1, h2⟩ := ih d' a' (a (Fin.last n)) (fun i j h => ha (Fin.castSucc_lt_castSucc_iff.2 h))
      (fun i hi => hd i (hi.trans n.le_succ)) (fun i => ha (Fin.castSucc_lt_last i))
    have h3 : (0 : ℝ) ≤ (ps d (n + 1) le_rfl : ℝ) := by exact_mod_cast hd _ le_rfl
    have h4 := mul_le_mul_of_nonneg_left (hc (Fin.last n)).le h3
    have e' : (ps d (n + 1) le_rfl : ℝ) = (ps d' n le_rfl : ℝ) + (d (Fin.last n) : ℝ) := by exact_mod_cast e
    rw [Fin.sum_univ_castSucc]
    rw [e'] at h3 h4 ⊢
    rw [add_mul] at h4
    refine ⟨le_trans (add_le_add_left h1 _) h4 |>.trans le_rfl, fun hne => ?_⟩
    by_cases h0 : d' = 0
    · have hl : d (Fin.last n) ≠ 0 := fun hz => hne (funext fun i => by
        induction i using Fin.lastCases with
        | last => exact hz
        | cast i => exact congrFun h0 i)
      have hd0 : ∀ i : Fin n, d i.castSucc = 0 := congrFun h0
      have hp : ps d' n le_rfl = 0 := by simp [ps, h0]
      simp only [hp, hd0, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add] at h3 ⊢
      exact mul_lt_mul_of_pos_left (hc _) (lt_of_le_of_ne h3 (by exact_mod_cast hl.symm))
    · exact lt_of_lt_of_le (add_lt_add_left (h2 h0) _) h4

theorem prod_zpow_lt {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) (h0 : ∀ i, 0 < a i) {f e : Fin n → ℤ}
    (hd : ∀ i hi, ps e i hi ≤ ps f i hi) (hs : ∑ l, f l = ∑ l, e l) :
    ∏ i, a i ^ f i ≤ ∏ i, a i ^ e i ∧ (f ≠ e → ∏ i, a i ^ f i < ∏ i, a i ^ e i) := by
  have hp : ∀ g : Fin n → ℤ, 0 < ∏ i, a i ^ g i := fun g => Finset.prod_pos fun i _ => zpow_pos (h0 i) _
  have hl : ∀ g : Fin n → ℤ, Real.log (∏ i, a i ^ g i) = ∑ i, (g i : ℝ) * Real.log (a i) := fun g => by
    rw [Real.log_prod (fun i _ => (zpow_pos (h0 i) _).ne')]; simp [Real.log_zpow]
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => Real.log (a i)).bddAbove
  obtain ⟨h1, h2⟩ := abel (f - e) (fun i => Real.log (a i)) (c + 1)
    (fun i j h => Real.log_lt_log (h0 i) (ha h))
    (fun i hi => by have := hd i hi; simp only [ps, Pi.sub_apply, Finset.sum_sub_distrib] at this ⊢; omega)
    (fun i => lt_of_le_of_lt (hc ⟨i, rfl⟩) (lt_add_one c))
  have hz : ps (f - e) n le_rfl = 0 := by simp [ps, Finset.sum_sub_distrib, hs]
  simp only [hz, Int.cast_zero, zero_mul, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_nonpos,
    sub_neg, ← hl] at h1 h2
  exact ⟨(Real.log_le_log_iff (hp f) (hp e)).1 h1,
    fun hne => (Real.log_lt_log_iff (hp f) (hp e)).1 (h2 (sub_ne_zero.2 hne))⟩

end ArtinAllFieldsLemmas.JO3_d11_LineContract

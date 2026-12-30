import Mathlib
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open Finset
variable {n : ℕ}
def wtS (S : Finset (Fin n × Fin n)) (c : Fin n) : ℤ :=
  ∑ x ∈ S, ((if x.1 = c then 1 else 0) - (if x.2 = c then 1 else 0))
theorem pair_wt (κ : Fin n → ℤ) (S : Finset (Fin n × Fin n)) : ∑ x ∈ S, (κ x.1 - κ x.2) = ∑ c, κ c * wtS S c := by
  simp only [wtS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_sub, Finset.sum_ite_eq]
def positivePairs (κ : Fin n → ℤ) : Finset (Fin n × Fin n) := univ.filter fun x => κ x.2 < κ x.1
theorem wt_pos (κ : Fin n → ℤ) (c) : wtS (positivePairs κ) c =
    ((univ.filter fun b => κ b < κ c).card : ℤ) - ((univ.filter fun b => κ c < κ b).card : ℤ) := by
  have e1 : ∑ x ∈ positivePairs κ, (if x.1 = c then (1 : ℤ) else 0) = ((univ.filter fun b => κ b < κ c).card : ℤ) := by
    rw [positivePairs, Finset.sum_filter, Fintype.sum_prod_type, Finset.card_filter, Nat.cast_sum, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : κ b < κ c <;> simp [h]
    · intro a _ ha; simp [ha]
    · simp
  have e2 : ∑ x ∈ positivePairs κ, (if x.2 = c then (1 : ℤ) else 0) = ((univ.filter fun b => κ c < κ b).card : ℤ) := by
    rw [positivePairs, Finset.sum_filter, Fintype.sum_prod_type_right, Finset.card_filter, Nat.cast_sum, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : κ c < κ b <;> simp [h]
    · intro a _ ha; simp [ha]
    · simp
  rw [wtS, Finset.sum_sub_distrib, e1, e2]
def offDiagonalPart (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := S.filter fun x => x.1 ≠ x.2
theorem wt_off (S : Finset (Fin n × Fin n)) (c) : wtS (offDiagonalPart S) c = wtS S c := by
  rw [wtS, wtS, offDiagonalPart, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x.1 = x.2
  · simp [h]
  · simp [h]
theorem off_eq {κ : Fin n → ℤ} (hi : Function.Injective κ) (hc : ∀ c, κ c = wtS (positivePairs κ) c) {S : Finset (Fin n × Fin n)}
    (h : ∀ c, wtS S c = κ c) : offDiagonalPart S = positivePairs κ := by
  set g : Fin n × Fin n → ℤ := fun x => κ x.1 - κ x.2
  have e : ∑ x ∈ offDiagonalPart S, g x = ∑ x ∈ positivePairs κ, g x := by
    simp only [g]
    rw [pair_wt, pair_wt]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [wt_off, h, ← hc]
  have e' := Finset.sum_sdiff_sub_sum_sdiff (s₁ := positivePairs κ) (s₂ := offDiagonalPart S) (f := g)
  rw [e, sub_self] at e'
  have a1 : ∀ x ∈ positivePairs κ \ offDiagonalPart S, 0 < g x := fun x hx => by
    have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
    simp only [g]; omega
  have a2 : ∀ x ∈ offDiagonalPart S \ positivePairs κ, 0 < -g x := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    have h3 : κ x.1 ≠ κ x.2 := fun q => (Finset.mem_filter.1 h1).2 (hi q)
    have h4 : ¬ κ x.2 < κ x.1 := fun q => h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, q⟩)
    simp only [g]; omega
  have b1 : positivePairs κ \ offDiagonalPart S = ∅ := by
    by_contra q
    have p1 := Finset.sum_pos a1 (Finset.nonempty_iff_ne_empty.2 q)
    have p2 : 0 ≤ ∑ x ∈ offDiagonalPart S \ positivePairs κ, -g x := Finset.sum_nonneg fun x hx => (a2 x hx).le
    rw [Finset.sum_neg_distrib] at p2
    omega
  have b2 : offDiagonalPart S \ positivePairs κ = ∅ := by
    by_contra q
    have p1 := Finset.sum_pos a2 (Finset.nonempty_iff_ne_empty.2 q)
    have p2 : 0 ≤ ∑ x ∈ positivePairs κ \ offDiagonalPart S, g x := Finset.sum_nonneg fun x hx => (a1 x hx).le
    rw [Finset.sum_neg_distrib] at p1
    omega
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 b2) (Finset.sdiff_eq_empty_iff_subset.1 b1)
def dgS (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := S.filter fun x => x.1 = x.2
theorem offDiagonalPart_union_diagonalPart (S : Finset (Fin n × Fin n)) : offDiagonalPart S ∪ dgS S = S := by
  ext x; simp only [offDiagonalPart, dgS, Finset.mem_union, Finset.mem_filter]; tauto
theorem card_le {κ : Fin n → ℤ} (hi : Function.Injective κ) (hc : ∀ c, κ c = wtS (positivePairs κ) c) (𝒮 : Finset (Finset (Fin n × Fin n)))
    (h : ∀ S ∈ 𝒮, ∀ c, wtS S c = κ c) : 𝒮.card ≤ 2 ^ n := by
  have : (univ.image fun a : Fin n => (a, a)).powerset.card ≤ 2 ^ n := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) (Finset.card_image_le.trans (by simp))
  refine le_trans (Finset.card_le_card_of_injOn dgS (fun S _ => ?_) fun S hS S' hS' e => ?_) this
  · refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => ?_)
    have := (Finset.mem_filter.1 hx).2
    exact Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, Prod.ext rfl this⟩
  · rw [← offDiagonalPart_union_diagonalPart S, ← offDiagonalPart_union_diagonalPart S', off_eq hi hc (h S hS), off_eq hi hc (h S' hS'), e]
def twoRhoArrangement (π : Equiv.Perm (Fin n)) (a : Fin n) : ℤ := (n : ℤ) - 1 - 2 * ((π a : ℕ) : ℤ)
theorem twoRhoArrangement_inj (π : Equiv.Perm (Fin n)) : Function.Injective (twoRhoArrangement π) := fun a b e => by
  have : ((π a : ℕ) : ℤ) = ((π b : ℕ) : ℤ) := by simp only [twoRhoArrangement] at e; omega
  exact π.injective (Fin.ext (by exact_mod_cast this))
theorem card_perm (π : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun b => P (π b)).card = (univ.filter P).card := by
  simp only [Finset.card_filter]
  exact Equiv.sum_comp π fun j => if P j then 1 else 0
theorem twoRhoArrangement_wt (π : Equiv.Perm (Fin n)) (c) : twoRhoArrangement π c = wtS (positivePairs (twoRhoArrangement π)) c := by
  rw [wt_pos]
  have e1 : (univ.filter fun b => twoRhoArrangement π b < twoRhoArrangement π c).card = (univ.filter fun j => π c < j).card := by
    refine Eq.trans ?_ (card_perm π fun j => π c < j)
    refine congrArg Finset.card (Finset.filter_congr fun b _ => ?_)
    simp only [twoRhoArrangement, Fin.lt_def]; omega
  have e2 : (univ.filter fun b => twoRhoArrangement π c < twoRhoArrangement π b).card = (univ.filter fun j => j < π c).card := by
    refine Eq.trans ?_ (card_perm π fun j => j < π c)
    refine congrArg Finset.card (Finset.filter_congr fun b _ => ?_)
    simp only [twoRhoArrangement, Fin.lt_def]; omega
  rw [e1, e2, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio, twoRhoArrangement]
  have := (π c).2
  omega
end UnitaryBaseChange.ExteriorWeightCohomology
end
end
section
open Matrix Complex Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange.Sy UnitaryBaseChange.Wt UnitaryBaseChange.ExteriorMultiplicationMatrices
section lam
variable {ι R : Type} [Fintype ι] [LinearOrder ι] [CommRing R]
theorem Lam_diag (d : ι → R) : Lam (diagonal d) = diagonal fun P => ∏ i ∈ P, d i := by
  refine ext_eps' _ _ (fun j => d j • eps R j) (fun j => ?_) (fun j => ?_) (fun P => ?_)
  · rw [Lam_eps']
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [diagonal_apply, hb]
    · simp
  · ext S T
    rw [mul_eps_apply, smul_mul_assoc, Matrix.smul_apply, eps_mul_apply]
    by_cases hT : j ∈ T
    · rw [if_neg (not_not.2 hT)]
      split_ifs with hS
      · simp only [diagonal_apply, smul_eq_mul]
        rw [if_neg, mul_zero, mul_zero]
        rintro rfl
        exact Finset.notMem_erase j S hT
      · simp
    · rw [if_pos hT]
      by_cases hS : S = insert j T
      · subst hS
        rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hT, diagonal_apply_eq, diagonal_apply_eq,
          Finset.prod_insert hT, Finset.filter_insert, if_neg (lt_irrefl j), smul_eq_mul]
        ring
      · rw [diagonal_apply_ne _ hS, zero_mul]
        split_ifs with hj
        · rw [diagonal_apply_ne, mul_zero, smul_zero]
          rintro rfl
          exact hS (Finset.insert_erase hj).symm
        · simp
  · rw [Lam_col, diagonal_apply]
    by_cases h : P = ∅ <;> simp [h, eq_comm]
end lam
theorem prod_wt {n : ℕ} (z : Fin n → ℂ) (hz : ∀ c, z c ≠ 0) (S : Finset (Fin n × Fin n)) :
    ∏ x ∈ S, (z x.1 * (z x.2)⁻¹) = ∏ c, z c ^ wtS S c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wtS]
  | insert x S hx ih =>
    have e : ∀ c, wtS (insert x S) c = ((if x.1 = c then 1 else 0) - (if x.2 = c then 1 else 0)) + wtS S c := fun c => by
      simp only [wtS]; rw [Finset.sum_insert hx]
    have s : ∀ y : Fin n, ∏ c, z c ^ (if y = c then (1 : ℤ) else 0) = z y := fun y => by
      rw [Finset.prod_eq_single y]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [Finset.prod_insert hx, ih]
    simp only [e, zpow_add₀ (hz _), zpow_sub₀ (hz _), Finset.prod_mul_distrib, Finset.prod_div_distrib, s]
    rw [div_eq_mul_inv]
theorem eq_zero_of_prod_zpow_eq_one {n : ℕ} (m : Fin n → ℤ) (h : ∀ z : Fin n → ℂ, (∀ c, ‖z c‖ = 1) → ∏ c, z c ^ m c = 1) : m = 0 := by
  funext c
  by_contra hc
  have hc' : m c ≠ 0 := hc
  set r : ℝ := |(m c : ℝ)| + 1
  have hr : 0 < r := by positivity
  set w : ℂ := Complex.exp (((2 * Real.pi / r : ℝ) : ℂ) * I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have := h (Function.update 1 c w) fun b => by
    by_cases e : b = c
    · subst e; simpa using hw
    · simp [Function.update_of_ne e]
  rw [Finset.prod_eq_single c (fun b _ hb => by simp [Function.update_of_ne hb]) (by simp)] at this
  rw [Function.update_self, ← Complex.exp_int_mul] at this
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 this
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have e1 : ((m c : ℝ) / r : ℝ) = l := by
    have : (((m c : ℝ) / r : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * I) = (l : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      rw [← hl]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hp this
  have hb : |(m c : ℝ) / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]; simp [r]
  rw [e1] at hb
  have hl0 : l = 0 := by
    have : |l| < 1 := by exact_mod_cast hb
    exact Int.abs_lt_one_iff.1 this
  rw [hl0] at e1
  have : (m c : ℝ) = 0 := by
    have e2 : (m c : ℝ) / r = 0 := by simpa using e1
    rcases div_eq_zero_iff.1 e2 with q | q
    · exact q
    · exact absurd q hr.ne'
  exact hc' (by exact_mod_cast this)
section torus
variable {n : ℕ}
def Q0 (n : ℕ) : Matrix (Fin n × Fin n) (ιP n) ℂ := of fun x j => HermitianBasisMatrix₂ j x.1 x.2
def R0 (n : ℕ) : Matrix (ιP n) (Fin n × Fin n) ℂ := of fun j x => HermitianBasisMatrix₂ j x.2 x.1
theorem Q0_R0 : Q0 n * R0 n = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have := congrFun (congrFun (Y_sum (n := n) (single y.1 y.2 1)) x.1) x.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, tr_s, smul_eq_mul] at this
  simp only [Q0, R0, of_apply]
  rw [Finset.sum_congr rfl fun j _ => mul_comm _ _, this, single_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg (fun e => h (Prod.ext e.1 e.2)), if_neg fun e => h e.symm]
theorem R0_Q0 : R0 n * Q0 n = 1 := by
  ext j l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have := tr_herm (hermitian_conjTranspose_Yv j) (hermitian_conjTranspose_Yv l)
  rw [ip_Yv_Yv_orthonormal] at this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at this
  simp only [Q0, R0, of_apply]
  rw [Finset.sum_comm, this, Matrix.one_apply]
  by_cases h : j = l <;> simp [h]
theorem card_ι : Fintype.card (Fin n × Fin n) = Fintype.card (ιP n) := Matrix.square_of_invertible _ _ Q0_R0 R0_Q0
def eN (n : ℕ) : ιP n ≃ Fin n × Fin n := (Fintype.equivOfCardEq card_ι).symm
def ReindexedBasisMatrix (n : ℕ) : Matrix (ιP n) (ιP n) ℂ := (Q0 n).submatrix (eN n) id
def ReindexedInverseMatrix (n : ℕ) : Matrix (ιP n) (ιP n) ℂ := (R0 n).submatrix id (eN n)
theorem R_Q : ReindexedInverseMatrix n * ReindexedBasisMatrix n = 1 := by
  ext i j
  simp only [ReindexedInverseMatrix, ReindexedBasisMatrix, Matrix.mul_apply, submatrix_apply, id]
  rw [Equiv.sum_comp (eN n) fun x => R0 n i x * Q0 n x j, ← Matrix.mul_apply, R0_Q0]
theorem Qm_mul_adp_eq_diagonal_mul {t : GL (Fin n) ℂ} {z : Fin n → ℂ} (ht : t ∈ UnitaryMaximalCompact ℂ (Fin n)) (hz : t.val = diagonal z) (hu : ∀ a, z a * star (z a) = 1) :
    ReindexedBasisMatrix n * (adp t).map Complex.ofReal = diagonal (fun i => z (eN n i).1 * star (z (eN n i).2)) * ReindexedBasisMatrix n := by
  ext i j
  have := congrFun (congrFun (mul_hermitianBasis_eq_adjoint ht j) (eN n i).1) (eN n i).2
  rw [hz, diagonal_mul, mul_diagonal, Matrix.sum_apply] at this
  simp only [Matrix.smul_apply] at this
  rw [Matrix.mul_apply, diagonal_mul]
  simp only [ReindexedBasisMatrix, Q0, submatrix_apply, id, of_apply, Matrix.map_apply]
  have e : ∑ l, HermitianBasisMatrix₂ l (eN n i).1 (eN n i).2 * ((adp t l j : ℝ) : ℂ) = ∑ l, adp t l j • HermitianBasisMatrix₂ l (eN n i).1 (eN n i).2 :=
    Finset.sum_congr rfl fun l _ => by rw [Complex.real_smul, mul_comm]
  rw [show (∑ l, HermitianBasisMatrix₂ l (eN n i).1 (eN n i).2 * Complex.ofReal (adp t l j)) = ∑ l, adp t l j • HermitianBasisMatrix₂ l (eN n i).1 (eN n i).2 from e]
  calc _ = (∑ l, adp t l j • HermitianBasisMatrix₂ l (eN n i).1 (eN n i).2) * (z (eN n i).2 * star (z (eN n i).2)) := by rw [hu, mul_one]
    _ = _ := by rw [← mul_assoc, ← this]; ring
theorem Lam_Qm_mul_Lam_adp_eq_diagonal_mul {t : GL (Fin n) ℂ} {z : Fin n → ℂ} (ht : t ∈ UnitaryMaximalCompact ℂ (Fin n)) (hz : t.val = diagonal z) (hu : ∀ a, z a * star (z a) = 1) :
    Lam (ReindexedBasisMatrix n) * (Lam (adp t)).map Complex.ofReal =
      diagonal (fun P => ∏ i ∈ P, z (eN n i).1 * star (z (eN n i).2)) * Lam (ReindexedBasisMatrix n) := by
  have : (Lam (adp t)).map Complex.ofReal = Lam ((adp t).map Complex.ofReal) := Lam_map' Complex.ofRealHom _
  rw [this, ← Lam_mul', Qm_mul_adp_eq_diagonal_mul ht hz hu, Lam_mul', Lam_diag]
end torus
section bound
variable {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem zu {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
def tz (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ = 1) : GL (Fin n) ℂ :=
  ⟨diagonal z, diagonal (star z), by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun a => zu (hz a)), by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun a => by rw [mul_comm]; exact zu (hz a))⟩
theorem diagonalUnit_val₄ (z : Fin n → ℂ) (hz) : (tz z hz).val = diagonal z := rfl
theorem tz_mem_KU (z : Fin n → ℂ) (hz) : tz z hz ∈ UnitaryMaximalCompact ℂ (Fin n) := mem_unitaryMaximalCompact.2 (by
  rw [diagonalUnit_val₄, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun a => by rw [mul_comm]; exact zu (hz a)))
theorem wt_key {k : Fin n → ℤ} {vp : Finset (ιP n) → ℂ}
    (hV : ∀ z (hz : ∀ a, ‖z a‖ = 1), ∀ P, (∏ c, z c ^ k c) * ∑ R, ((Lam (adp (tz z hz)) P R : ℝ) : ℂ) * vp R = vp P)
    {P} (h : (Lam (ReindexedBasisMatrix n) *ᵥ vp) P ≠ 0) : ∀ c, wtS (P.map (eN n).toEmbedding) c = -k c := by
  have : (fun c => k c + wtS (P.map (eN n).toEmbedding) c) = 0 := eq_zero_of_prod_zpow_eq_one _ fun z hz => by
    have hu := fun a => zu (hz a)
    have h0 : ∀ c, z c ≠ 0 := fun c e => by simpa [e] using hz c
    set χ := ∏ c, z c ^ k c
    have e1 : vp = χ • ((Lam (adp (tz z hz))).map Complex.ofReal *ᵥ vp) := funext fun Q => by
      rw [← hV z hz Q]
      simp [mulVec, dotProduct, χ]
    have e2 := congrFun (congrArg (Lam (ReindexedBasisMatrix n) *ᵥ ·) e1) P
    rw [mulVec_smul, mulVec_mulVec, Lam_Qm_mul_Lam_adp_eq_diagonal_mul (tz_mem_KU z hz) rfl hu, ← mulVec_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at e2
    have e3 : (∏ i ∈ P, z (eN n i).1 * star (z (eN n i).2)) = ∏ c, z c ^ wtS (P.map (eN n).toEmbedding) c := by
      rw [← prod_wt z h0, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eq_inv_of_mul_eq_one_right (hu _)]
      rfl
    rw [e3] at e2
    have e4 : χ * ∏ c, z c ^ wtS (P.map (eN n).toEmbedding) c = 1 := by
      have : (χ * ∏ c, z c ^ wtS (P.map (eN n).toEmbedding) c) * (Lam (ReindexedBasisMatrix n) *ᵥ vp) P = 1 * (Lam (ReindexedBasisMatrix n) *ᵥ vp) P := by
        rw [one_mul, mul_assoc]; exact e2.symm
      exact mul_right_cancel₀ h this
    simp only [zpow_add₀ (h0 _), Finset.prod_mul_distrib]
    exact e4
  intro c
  have := congrFun this c
  simp only [Pi.zero_apply] at this
  omega
theorem wt_bound (k : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (hk : ∀ c, -k c = twoRhoArrangement π c) (V : Submodule ℂ (Finset (ιP n) × δ → ℂ))
    (hV : ∀ v ∈ V, ∀ z (hz : ∀ a, ‖z a‖ = 1), ∀ P p,
      (∏ c, z c ^ k c) * ∑ R, ((Lam (adp (tz z hz)) P R : ℝ) : ℂ) * v (R, p) = v (P, p)) :
    finrank ℂ V ≤ 2 ^ n * Fintype.card δ := by
  classical
  set 𝒮 : Finset (Finset (ιP n)) := Finset.univ.filter fun P => ∀ c, wtS (P.map (eN n).toEmbedding) c = -k c
  let Φ : V →ₗ[ℂ] (𝒮 × δ → ℂ) :=
    { toFun := fun v x => (Lam (ReindexedBasisMatrix n) *ᵥ fun R => v.1 (R, x.2)) x.1.1
      map_add' := fun v v' => funext fun x => by simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => funext fun x => by
        simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun v h0 => by
    have hA : ∀ p, (Lam (ReindexedBasisMatrix n) *ᵥ fun R => v.1 (R, p)) = 0 := fun p => funext fun P => by
      by_contra hne
      have m : P ∈ 𝒮 := Finset.mem_filter.2 ⟨Finset.mem_univ _, wt_key (fun z hz Q => hV v.1 v.2 z hz Q p) hne⟩
      exact hne (congrFun h0 (⟨P, m⟩, p))
    refine Subtype.ext (funext fun ⟨P, p⟩ => ?_)
    have e : (Lam (ReindexedInverseMatrix n) * Lam (ReindexedBasisMatrix n)) = 1 := by rw [← Lam_mul', R_Q, Lam_one']
    have := congrArg (Lam (ReindexedInverseMatrix n) *ᵥ ·) (hA p)
    simp only [mulVec_mulVec, e, one_mulVec, mulVec_zero] at this
    exact congrFun this P
  have c1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe] at c1
  refine c1.trans (Nat.mul_le_mul_right _ ?_)
  have c2 := card_le (twoRhoArrangement_inj π) (twoRhoArrangement_wt π) (𝒮.image fun P => P.map (eN n).toEmbedding) fun S hS c => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hS
    rw [(Finset.mem_filter.1 hP).2 c, hk]
  rwa [Finset.card_image_of_injective _ (Finset.map_injective _)] at c2
end bound
end UnitaryBaseChange.ExteriorWeightCohomology
end
end
section
open Matrix Complex Module
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.ExteriorWeightCohomology
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr UnitaryBaseChange.Wt
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem F_adj (h : Wt.Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) (a b : Fin n) : (MatrixUnitDerivativeMatrix ξ a b)ᴴ = MatrixUnitDerivativeMatrix ξ b a := by
  have := conjTranspose_dX h hu (single a b 1)
  rw [conjTranspose_single, star_one] at this
  exact this
theorem lieOperator_commutator₂ (h : Wt.Alg ξ) (a b : Fin n) (e : a ≠ b) : MatrixUnitDerivativeMatrix ξ a b * MatrixUnitDerivativeMatrix ξ b a - MatrixUnitDerivativeMatrix ξ b a * MatrixUnitDerivativeMatrix ξ a b = MatrixUnitDerivativeMatrix ξ a a - MatrixUnitDerivativeMatrix ξ b b := by
  have := lie_dX_commutator h (single a b 1) (single b a 1)
  simp only [MatrixUnitDerivativeMatrix, of_apply]
  rw [← this]
  obtain ⟨L, hL⟩ := h.lin
  rw [← hL, ← hL, ← hL, ← map_sub]
  congr 1
  simp [single_mul_single_same]
theorem L_sum {L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    L Z = ∑ a, ∑ b, Z a b • L (single a b 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
variable {v : Fin d → ℂ}
theorem lieOperator_mulVec_eq_zero_of_weight_zero (h : Wt.Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1)
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ (0 : Fin n → ℤ) i) • v) (x y : Fin n) :
    MatrixUnitDerivativeMatrix ξ x y *ᵥ v = 0 := by
  have dg : ∀ x, MatrixUnitDerivativeMatrix ξ x x *ᵥ v = 0 := fun x => by simpa using Fm_diag_mulVec_highestWeightVector h hv x
  rcases lt_trichotomy x y with e | e | e
  · exact matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt h hv e
  · subst e; exact dg x
  · have o := matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt h hv e
    have b := lieOperator_commutator₂ h y x e.ne
    have : star (MatrixUnitDerivativeMatrix ξ x y *ᵥ v) ⬝ᵥ (MatrixUnitDerivativeMatrix ξ x y *ᵥ v) = 0 := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, F_adj h hu,
        show MatrixUnitDerivativeMatrix ξ y x * MatrixUnitDerivativeMatrix ξ x y = MatrixUnitDerivativeMatrix ξ y y - MatrixUnitDerivativeMatrix ξ x x + MatrixUnitDerivativeMatrix ξ x y * MatrixUnitDerivativeMatrix ξ y x by rw [← b]; abel,
        add_mulVec, sub_mulVec, dg, dg, ← mulVec_mulVec, o]
      simp
    exact dotProduct_star_self_eq_zero.1 this
theorem dX_mulVec_eq_zero (h : Wt.Alg ξ) (F : ∀ x y, MatrixUnitDerivativeMatrix ξ x y *ᵥ v = 0) (Z) : dX ξ Z *ᵥ v = 0 := by
  obtain ⟨L, hL⟩ := h.lin
  rw [← hL, L_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [sum_mulVec]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [smul_mulVec, hL, show dX ξ (single a b 1) = MatrixUnitDerivativeMatrix ξ a b from rfl, F, smul_zero]
theorem exp_v (h : Wt.Alg ξ) (D : ∀ Z, dX ξ Z *ᵥ v = 0) (Z) (t : ℝ) : ξ (matrixExpGL Z t) *ᵥ v = v := by
  set g : ℝ → Fin d → ℂ := fun t => ξ (matrixExpGL Z t) *ᵥ v with hg
  have d0 : ∀ l, HasDerivAt (fun t => g t l) 0 0 := fun l => by
    have : HasDerivAt (fun t => ∑ j, ξ (matrixExpGL Z t) l j * v j) (∑ j, dX ξ Z l j * v j) 0 :=
      HasDerivAt.fun_sum fun j _ => (h.has Z l j).mul_const (v j)
    have e := congrFun (D Z) l
    simp only [mulVec, dotProduct, Pi.zero_apply] at e
    rw [e] at this
    exact this
  have ds : ∀ i s, HasDerivAt (fun t => g t i) 0 s := fun i s => by
    have e : ∀ τ, g (s + τ) i = ∑ l, ξ (matrixExpGL Z s) i l * g τ l := fun τ => by
      simp only [hg]
      rw [expG_add, map_mul, ← mulVec_mulVec]
      rfl
    have c : HasDerivAt (fun τ => g (s + τ) i) 0 0 := by
      have : HasDerivAt (fun τ => ∑ l, ξ (matrixExpGL Z s) i l * g τ l) (∑ l, ξ (matrixExpGL Z s) i l * 0) 0 :=
        HasDerivAt.fun_sum fun l _ => (d0 l).const_mul _
      simp only [mul_zero, Finset.sum_const_zero] at this
      exact this.congr_of_eventuallyEq (.of_forall e)
    rw [← sub_self s] at c
    have := c.comp_sub_const s s
    simpa using this
  funext i
  have := is_const_of_deriv_eq_zero (f := fun t => g t i) (fun s => (ds i s).differentiableAt) (fun s => (ds i s).deriv) t 0
  simpa [hg, expG_zero] using this
theorem hw0 (h : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin n → ℤ) ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) : d = 1 ∧ ∀ g, ξ g = 1 := by
  obtain ⟨hA, hI, v, v0, hv⟩ := h
  have D := dX_mulVec_eq_zero hA (lieOperator_mulVec_eq_zero_of_weight_zero hA hu hv)
  have E := exp_v hA D
  have fix : ∀ g, ξ g *ᵥ v = v := LocalHarmonicAnalysis.NumberFieldFlath.gl_gen (𝕜 := ℂ) (fun k hk => by
      obtain ⟨Z₁, Z₂, -, -, e⟩ := Sy.unitary_eq_exp_mul_exp_skewHermitian hk
      rw [e, map_mul, ← mulVec_mulVec, E, E]) (fun X => E X 1) fun a b ha hb => by
    rw [map_mul, ← mulVec_mulVec, hb, ha]
  have top : Submodule.span ℂ {v} = ⊤ := by
    refine (hI.2 _ fun g u hu => ?_).resolve_left fun e => v0 ((Submodule.span_singleton_eq_bot).1 e)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [mulVec_smul, fix]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨?_, fun g => ?_⟩
  · have := finrank_span_singleton (K := ℂ) v0
    rw [top, finrank_top] at this
    simpa using this
  · refine Matrix.mulVec_injective (funext fun x => ?_)
    have hx : x ∈ Submodule.span ℂ {v} := top ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [mulVec_smul, fix, one_mulVec]
end UnitaryBaseChange.ExteriorWeightCohomology
end
end

import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
set_option autoImplicit false
open scoped Matrix Polynomial
open Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.DworkFrobeniusLimit
open PadicHodge

section formal
variable {T : Type} [CommRing T] {N : ℕ}
def DworkCompanionMatrix (a : Fin N → T) : Matrix (Fin N) (Fin N) T :=
  Matrix.of fun i j => if i.val = 0 then a j else if i.val = j.val + 1 then 1 else 0
def Dlx (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) : Matrix (Fin N) (Fin N) T :=
  x₀ • Matrix.diagonal (fun i => y ^ l₀ i) + x₁ • Matrix.diagonal (fun i => y ^ l₁ i)
def Acx (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) : Matrix (Fin N) (Fin N) T :=
  (x₀ • DworkCompanionMatrix a + x₁ • (1 : Matrix (Fin N) (Fin N) T)) * Dlx x₀ x₁ y l₀ l₁

theorem map_Cmx {S : Type} [CommRing S] (f : T →+* S) (a : Fin N → T) :
    (DworkCompanionMatrix a).map f = DworkCompanionMatrix fun i => f (a i) := by
  ext i j
  simp only [DworkCompanionMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp
theorem map_Dlx {S : Type} [CommRing S] (f : T →+* S) (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    (Dlx x₀ x₁ y l₀ l₁).map f = Dlx (f x₀) (f x₁) (f y) l₀ l₁ := by
  ext i j
  by_cases h : i = j <;> simp [Dlx, Matrix.diagonal, h]
theorem map_Acx {S : Type} [CommRing S] (f : T →+* S) (x₀ x₁ y : T) (a : Fin N → T) (l₀ l₁ : Fin N → ℕ) :
    (Acx x₀ x₁ y a l₀ l₁).map f = Acx (f x₀) (f x₁) (f y) (fun i => f (a i)) l₀ l₁ := by
  rw [Acx, Acx, Matrix.map_mul, map_Dlx, ← map_Cmx f a]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem orth_mul (x₀ x₁ : T) (h0 : x₀ * x₀ = x₀) (h1 : x₁ = 1 - x₀) (M₀ M₁ N₀ N₁ : Matrix (Fin N) (Fin N) T) :
    (x₀ • M₀ + x₁ • M₁) * (x₀ • N₀ + x₁ • N₁) = x₀ • (M₀ * N₀) + x₁ • (M₁ * N₁) := by
  subst h1
  have a : x₀ * (1 - x₀) = 0 := by linear_combination -h0
  have b : (1 - x₀) * x₀ = 0 := by linear_combination -h0
  have c : (1 - x₀) * (1 - x₀) = 1 - x₀ := by linear_combination h0
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, h0, a, b, c,
    zero_smul, add_zero, zero_add]

theorem Dlx_inv (x₀ x₁ y y' : T) (h0 : x₀ * x₀ = x₀) (h1 : x₁ = 1 - x₀) (hy : y * y' = 1) (l₀ l₁ : Fin N → ℕ) :
    Dlx x₀ x₁ y l₀ l₁ * Dlx x₀ x₁ y' l₀ l₁ = 1 := by
  rw [Dlx, Dlx, orth_mul x₀ x₁ h0 h1]
  simp [Matrix.diagonal_mul_diagonal, ← mul_pow, hy, ← add_smul, h1]

def CompanionMatrixInverse {n : ℕ} (a : Fin (n + 1) → T) (b : T) : Matrix (Fin (n + 1)) (Fin (n + 1)) T :=
  Matrix.of fun i j => Fin.lastCases (Fin.cases b (fun k => -(b * a k.castSucc)) j)
    (fun k => if j = k.succ then 1 else 0) i

theorem Cmx_inv {n : ℕ} (a : Fin (n + 1) → T) (b : T) (hb : a (Fin.last n) * b = 1) : DworkCompanionMatrix a * CompanionMatrixInverse a b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [DworkCompanionMatrix, CompanionMatrixInverse, hb, (Fin.succ_ne_zero _).symm]
    | succ j =>
      simp [DworkCompanionMatrix, CompanionMatrixInverse, ← mul_assoc, hb, Matrix.one_apply, (Fin.succ_ne_zero j).symm, Finset.sum_ite_eq, eq_comm]
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [DworkCompanionMatrix, CompanionMatrixInverse, Matrix.one_apply, (Nat.ne_of_lt i.isLt), eq_comm]
    · intro x _ hx
      simp [DworkCompanionMatrix, CompanionMatrixInverse, Fin.val_inj, Ne.symm hx]
    · simp

def PP (φ : T →+* T) (U : Matrix (Fin N) (Fin N) T) (k : ℕ) : Matrix (Fin N) (Fin N) T :=
  ((List.range k).map fun j => U.map ⇑(φ ^ j : T →+* T)).prod

theorem frobeniusProduct_succ (φ : T →+* T) (U : Matrix (Fin N) (Fin N) T) (k : ℕ) :
    PP φ U (k + 1) = U * (PP φ U k).map φ := by
  have e : (PP φ U k).map φ = ((List.range k).map fun j => (U.map ⇑(φ ^ j : T →+* T)).map φ).prod := by
    show φ.mapMatrix _ = _
    rw [PP, map_list_prod, List.map_map]
    rfl
  rw [e, PP, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun j _ => ?_
    ext i l
    simp [RingHom.coe_pow, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

def XX (φ : T →+* T) (U V' : Matrix (Fin N) (Fin N) T) : ℕ → Matrix (Fin N) (Fin N) T
  | 0 => 1
  | k + 1 => U * (XX φ U V' k).map φ * V'

theorem XX_mul_XX_eq_one (φ : T →+* T) (U U' V V' : Matrix (Fin N) (Fin N) T) (hU : U * U' = 1) (hV : V' * V = 1) (k : ℕ) :
    XX φ U V' k * XX φ V U' k = 1 := by
  induction k with
  | zero => simp [XX]
  | succ k ih =>
    have e : (XX φ U V' k).map φ * (XX φ V U' k).map φ = 1 := by
      rw [← Matrix.map_mul, ih, Matrix.map_one _ (map_zero φ) (map_one φ)]
    simp only [XX, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V' V, hV, Matrix.one_mul, ← Matrix.mul_assoc ((XX φ U V' k).map φ), e, Matrix.one_mul, hU]

theorem frobeniusProduct_mul_inv (φ : T →+* T) (U V V' : Matrix (Fin N) (Fin N) T) (hV : V * V' = 1) (k : ℕ) :
    PP φ U k * (PP φ V k)⁻¹ = XX φ U V' k := by
  suffices h : ∃ R, PP φ V k * R = 1 ∧ PP φ U k * R = XX φ U V' k by
    obtain ⟨R, h1, h2⟩ := h
    rw [Matrix.inv_eq_right_inv h1, h2]
  induction k with
  | zero => exact ⟨1, by simp [PP], by simp [PP, XX]⟩
  | succ k ih =>
    obtain ⟨R, h1, h2⟩ := ih
    refine ⟨R.map φ * V', ?_, ?_⟩
    · rw [frobeniusProduct_succ, Matrix.mul_assoc, ← Matrix.mul_assoc ((PP φ V k).map φ), ← Matrix.map_mul, h1,
        Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mul, hV]
    · rw [frobeniusProduct_succ, XX, Matrix.mul_assoc U, ← Matrix.mul_assoc ((PP φ U k).map φ), ← Matrix.map_mul, h2,
        Matrix.mul_assoc U]
end formal

theorem exp_bound (c : ℕ) : ∃ b, ∀ k, c * k ≤ b + 2 ^ k := by
  refine ⟨c * (4 * c + 1), fun k => ?_⟩
  rcases le_or_gt k (4 * c + 1) with h | h
  · exact (Nat.mul_le_mul_left c h).trans (Nat.le_add_right _ _)
  · have h1 := (Nat.lt_two_pow_self (n := k / 2))
    have h2 := (Nat.lt_two_pow_self (n := k - k / 2))
    have h3 : 2 ^ k = 2 ^ (k / 2) * 2 ^ (k - k / 2) := by rw [← pow_add]; congr 1; omega
    have h4 := Nat.mul_le_mul (show k / 2 + 1 ≤ 2 ^ (k / 2) by omega) (show k - k / 2 + 1 ≤ 2 ^ (k - k / 2) by omega)
    have h5 := Nat.mul_le_mul (show 2 * c ≤ k / 2 + 1 by omega) (show (k + 1) / 2 ≤ k - k / 2 + 1 by omega)
    have h6 : c * k ≤ 2 * c * ((k + 1) / 2) := by
      rw [mul_comm 2 c, mul_assoc]; exact Nat.mul_le_mul_left c (by omega)
    exact (h6.trans (h5.trans (h4.trans h3.ge))).trans (Nat.le_add_left _ _)

section analytic
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def HasEntriesInPowLattice {N : ℕ} (a : ℤ) (X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) : Prop := ∀ i j, X i j ∈ FB p A a

variable {N : ℕ}
theorem HasEntriesInPowLattice.mul {a b : ℤ} {X Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : HasEntriesInPowLattice a X) (hY : HasEntriesInPowLattice b Y) :
    HasEntriesInPowLattice (a + b) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem_scaledAmaxLattice (hX i k) (hY k j)
theorem HasEntriesInPowLattice.mono {a b : ℤ} {X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : HasEntriesInPowLattice b X) (h : a ≤ b) : HasEntriesInPowLattice a X :=
  fun i j => FB_le_FB_of_le h (hX i j)
theorem HasEntriesInPowLattice.φ {a : ℤ} {X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : HasEntriesInPowLattice a X) : HasEntriesInPowLattice a (X.map (mφ p A).B) :=
  fun i j => map_mem_FB_of_mem_FB _ (hX i j)
theorem HasEntriesInPowLattice.add {a : ℤ} {X Y : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : HasEntriesInPowLattice a X) (hY : HasEntriesInPowLattice a Y) : HasEntriesInPowLattice a (X + Y) :=
  fun i j => add_mem (hX i j) (hY i j)
theorem HasEntriesInPowLattice.neg {a : ℤ} {X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hX : HasEntriesInPowLattice a X) : HasEntriesInPowLattice a (-X) :=
  fun i j => neg_mem (hX i j)
theorem HasEntriesInPowLattice.smul {a b : ℤ} {x : BmaxPlusWithCoefficients p A} {X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hx : x ∈ FB p A a) (hX : HasEntriesInPowLattice b X) :
    HasEntriesInPowLattice (a + b) (x • X) := fun i j => mul_mem_scaledAmaxLattice hx (hX i j)
theorem pow_mem_FB {a : ℤ} {x : BmaxPlusWithCoefficients p A} (h : x ∈ FB p A a) (k : ℕ) : x ^ k ∈ FB p A (k * a) := by
  induction k with
  | zero => simpa using algebraMap_mem_FB_zero (1 : AmaxWithCoefficients p A)
  | succ k ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact mul_mem_scaledAmaxLattice ih h
theorem one_mem_periodFiltration_zero : (1 : BmaxPlusWithCoefficients p A) ∈ FB p A 0 := by simpa using algebraMap_mem_FB_zero (1 : AmaxWithCoefficients p A)
theorem MF_zero_one : HasEntriesInPowLattice (0 : ℤ) (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) := fun i j => by
  by_cases h : i = j
  · subst h; simpa using one_mem_periodFiltration_zero
  · simp [h, zero_mem]

def FrobeniusTwistIterate (U V' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) : ℕ → Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A) → Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)
  | 0, Z => Z
  | k + 1, Z => U * (FrobeniusTwistIterate U V' k Z).map (mφ p A).B * V'

theorem MF_It_sub_mul {U V' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} {M : ℕ} (hU : HasEntriesInPowLattice 0 U) (hV : HasEntriesInPowLattice (-(M : ℤ)) V') (k : ℕ)
    {a : ℤ} {Z : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (hZ : HasEntriesInPowLattice a Z) : HasEntriesInPowLattice (a - M * k) (FrobeniusTwistIterate U V' k Z) := by
  induction k with
  | zero => simpa [FrobeniusTwistIterate] using hZ
  | succ k ih =>
    refine HasEntriesInPowLattice.mono ((hU.mul ih.φ).mul hV) ?_
    push_cast; rw [mul_add, mul_one]; omega

theorem It_pow_smul {U V' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} {v : BmaxPlusWithCoefficients p A} (hv : (mφ p A).B v = v ^ p) (k m : ℕ)
    (Z : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)) : FrobeniusTwistIterate U V' k (v ^ m • Z) = v ^ (m * p ^ k) • FrobeniusTwistIterate U V' k Z := by
  induction k with
  | zero => simp [FrobeniusTwistIterate]
  | succ k ih =>
    simp only [FrobeniusTwistIterate]
    rw [ih, Matrix.map_smul' _ _ _ (map_mul _), map_pow, hv, Matrix.mul_smul, Matrix.smul_mul, ← pow_mul]
    congr 2; ring

theorem XX_succ_sub_eq_It {U V' : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} (k : ℕ) :
    XX (mφ p A).B U V' (k + 1) - XX (mφ p A).B U V' k = FrobeniusTwistIterate U V' k (U * V' - 1) := by
  induction k with
  | zero => simp [XX, FrobeniusTwistIterate]
  | succ k ih =>
    show _ = U * (FrobeniusTwistIterate U V' k (U * V' - 1)).map (mφ p A).B * V'
    rw [← ih, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]
    rfl

theorem half (hM : T.AmaxCoefficientProperties p A) {U V V' D : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} {v : BmaxPlusWithCoefficients p A} {M b : ℕ}
    (hU : HasEntriesInPowLattice 0 U) (hV : HasEntriesInPowLattice (-(M : ℤ)) V') (hVV : V * V' = 1) (hv : (mφ p A).B v = v ^ p) (hv1 : v ∈ FB p A 1)
    (hD : HasEntriesInPowLattice 0 D) (e : U - V = v ^ p • D) (hb : ∀ k, (M + 1) * k ≤ b + 2 ^ k) :
    ∃ X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A), ∀ k : ℕ, HasEntriesInPowLattice ((k : ℤ) - b) (X - XX (mφ p A).B U V' k) := by
  have h0 : U * V' - 1 = v ^ p • (D * V') := by rw [← Matrix.smul_mul, ← e, Matrix.sub_mul, hVV]
  have hd : ∀ k : ℕ, HasEntriesInPowLattice ((k : ℤ) - b) (XX (mφ p A).B U V' (k + 1) - XX (mφ p A).B U V' k) := fun k => by
    rw [XX_succ_sub_eq_It, h0, It_pow_smul hv]
    refine HasEntriesInPowLattice.mono (HasEntriesInPowLattice.smul (pow_mem_FB hv1 _) (MF_It_sub_mul hU hV k (hD.mul hV))) ?_
    have h1 := hb (k + 1)
    have h2 : 2 ^ (k + 1) ≤ p * p ^ k := by
      rw [← pow_succ']; exact Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _
    have h3 : ((M : ℤ) + 1) * ((k : ℤ) + 1) ≤ (b : ℤ) + ((p * p ^ k : ℕ) : ℤ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 b)
    rw [add_mul, one_mul, mul_add, mul_one] at h3
    omega
  choose L hL using fun i j => exists_limit_of_sub_mem_FB_add hM (-(b : ℤ)) (fun k => XX (mφ p A).B U V' k i j)
    fun k => by simpa [neg_add_eq_sub] using hd k i j
  exact ⟨Matrix.of L, fun k i j => by simpa [neg_add_eq_sub] using hL i j k⟩

theorem core (hM : T.AmaxCoefficientProperties p A) {U U' V V' D : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p A)} {v : BmaxPlusWithCoefficients p A} {M b : ℕ}
    (hU : HasEntriesInPowLattice 0 U) (hV : HasEntriesInPowLattice 0 V) (hU' : HasEntriesInPowLattice (-(M : ℤ)) U') (hV' : HasEntriesInPowLattice (-(M : ℤ)) V') (hUU : U * U' = 1)
    (hVV : V * V' = 1) (hv : (mφ p A).B v = v ^ p) (hv1 : v ∈ FB p A 1) (hD : HasEntriesInPowLattice 0 D) (e : U - V = v ^ p • D)
    (hb : ∀ k, (M + 1) * k ≤ b + 2 ^ k) :
    ∃ X : GL (Fin N) (BmaxPlusWithCoefficients p A), (∀ k : ℕ, HasEntriesInPowLattice ((k : ℤ) - b) (X.val - XX (mφ p A).B U V' k)) ∧
      U * X.val.map (mφ p A).B = X.val * V ∧ HasEntriesInPowLattice (-(b : ℤ)) X.val ∧ HasEntriesInPowLattice (-(b : ℤ)) (X⁻¹).val := by
  have hVV2 : V' * V = 1 := mul_eq_one_comm.1 hVV
  obtain ⟨X, hX⟩ := half hM hU hV' hVV hv hv1 hD e hb
  obtain ⟨Y, hY⟩ := half hM hV hU' hUU hv hv1 hD.neg (by rw [smul_neg, ← e, neg_sub]) hb
  have bX : HasEntriesInPowLattice (-(b : ℤ)) X := by
    have := (hX 0).add (MF_zero_one.mono (show ((0 : ℕ) : ℤ) - b ≤ 0 by omega))
    simpa [XX] using this
  have bY : HasEntriesInPowLattice (-(b : ℤ)) Y := by
    have := (hY 0).add (MF_zero_one.mono (show ((0 : ℕ) : ℤ) - b ≤ 0 by omega))
    simpa [XX] using this
  have bk : ∀ k : ℕ, HasEntriesInPowLattice (-(b : ℤ)) (XX (mφ p A).B U V' k) := fun k => by
    have := bX.add ((hX k).mono (show -(b : ℤ) ≤ (k : ℤ) - b by omega)).neg
    simpa using this
  have hXY : X * Y = 1 := by
    ext i j
    refine sub_eq_zero.1 (eq_zero_of_forall_mem_FB_add hM (-(2 * b : ℤ)) _ fun k => ?_)
    have e1 : X * Y - 1 = (X - XX (mφ p A).B U V' k) * Y +
        XX (mφ p A).B U V' k * (Y - XX (mφ p A).B V U' k) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, XX_mul_XX_eq_one _ U U' V V' hUU hVV2]; abel
    have := (((hX k).mul bY).mono (show -(2 * b : ℤ) + k ≤ _ by omega)).add
      (((bk k).mul (hY k)).mono (show -(2 * b : ℤ) + k ≤ _ by omega)) i j
    rwa [← e1] at this
  have hF : U * X.map (mφ p A).B * V' = X := by
    ext i j
    refine sub_eq_zero.1 (eq_zero_of_forall_mem_FB_add hM (-(b : ℤ) - M) _ fun k => ?_)
    have e1 : U * X.map (mφ p A).B * V' - X =
        U * (X - XX (mφ p A).B U V' k).map (mφ p A).B * V' + -(X - XX (mφ p A).B U V' (k + 1)) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul, XX]; abel
    have := (((hU.mul (hX k).φ).mul hV').mono (show -(b : ℤ) - M + k ≤ _ by omega)).add
      ((hX (k + 1)).neg.mono (show -(b : ℤ) - M + k ≤ _ by push_cast; omega)) i j
    rwa [← e1] at this
  refine ⟨⟨X, Y, hXY, mul_eq_one_comm.1 hXY⟩, hX, ?_, bX, bY⟩
  show U * X.map (mφ p A).B = X * V
  conv_rhs => rw [← hF]
  rw [Matrix.mul_assoc, hVV2, Matrix.mul_one]

theorem u_div : rB p A (iR p A (tm (pb p))) ∈ FB p A 1 := by
  obtain ⟨w, hw⟩ := IsLocalization.Away.algebraMap_isUnit (S := RP p A) (p : AinfWithCoefficients p A)
  set y : RP p A := (w⁻¹ : _ˣ).val * algebraMap _ _ (iR p A (tm (pb p))) with hy
  have hx : tm (pb p) ∈ J0 p := by
    rw [show tm (pb p) = (p : Ainf p) - xi p by rw [xi, sub_sub_cancel]]
    exact sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (show θ p (xi p) = 0 from θ_xi))
  have hp : (p : RP p A) * y = algebraMap _ _ (iR p A (tm (pb p))) := by
    rw [hy, ← map_natCast (algebraMap (AinfWithCoefficients p A) (RP p A)) p, ← hw, Units.mul_inv_cancel_left]
  have hm : y ∈ M0 p A := Algebra.subset_adjoin ⟨_, hx, hp⟩
  refine ⟨algebraMap (M0 p A) (AmaxWithCoefficients p A) ⟨y, hm⟩, ?_⟩
  have e : algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (iR p A (tm (pb p))) = (p : AmaxWithCoefficients p A) * algebraMap (M0 p A) (AmaxWithCoefficients p A) ⟨y, hm⟩ := by
    rw [← map_natCast (algebraMap (M0 p A) (AmaxWithCoefficients p A)) p, ← map_mul]
    exact congrArg (algebraMap (M0 p A) (AmaxWithCoefficients p A)) (Subtype.ext (by simp [hp]))
  simp [rB, e, unit_p_val_bmaxPlus]

theorem φ_u : (mφ p A).B (rB p A (iR p A (tm (pb p)))) = rB p A (iR p A (tm (pb p))) ^ p := by
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf, ← map_pow, ← map_pow]
  refine congrArg _ (congrArg _ ?_)
  simp [mφ, φA, WittVector.map_teichmuller, frobenius_def, tm]

theorem MF_zero_Cmx {a : Fin N → BmaxPlusWithCoefficients p A} (ha : ∀ i, a i ∈ FB p A 0) : HasEntriesInPowLattice 0 (DworkCompanionMatrix a) := fun i j => by
  simp only [DworkCompanionMatrix, Matrix.of_apply]
  split_ifs <;> first | exact ha j | exact one_mem_periodFiltration_zero | exact zero_mem _
theorem MF_zero_Cix {n : ℕ} {a : Fin (n + 1) → BmaxPlusWithCoefficients p A} {b : BmaxPlusWithCoefficients p A} (ha : ∀ i, a i ∈ FB p A 0) (hb : b ∈ FB p A 0) :
    HasEntriesInPowLattice 0 (CompanionMatrixInverse a b) := fun i j => by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.cases with
    | zero => simpa [CompanionMatrixInverse] using hb
    | succ j => simpa [CompanionMatrixInverse] using mul_mem_scaledAmaxLattice hb (ha j.castSucc)
  | cast i =>
    simp only [CompanionMatrixInverse, Matrix.of_apply, Fin.lastCases_castSucc]
    split_ifs
    · exact one_mem_periodFiltration_zero
    · exact zero_mem _
theorem MF_Dlx_of_le {c : ℤ} {x₀ x₁ y : BmaxPlusWithCoefficients p A} (h0 : x₀ ∈ FB p A 0) (h1 : x₁ ∈ FB p A 0) (hy : y ∈ FB p A c)
    (l₀ l₁ : Fin N → ℕ) {a : ℤ} (g₀ : ∀ i, a ≤ l₀ i * c) (g₁ : ∀ i, a ≤ l₁ i * c) :
    HasEntriesInPowLattice a (Dlx x₀ x₁ y l₀ l₁) := fun i j => by
  by_cases h : i = j
  · subst h
    simp only [Dlx, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    refine add_mem (FB_le_FB_of_le ?_ (mul_mem_scaledAmaxLattice h0 (pow_mem_FB hy _))) (FB_le_FB_of_le ?_ (mul_mem_scaledAmaxLattice h1 (pow_mem_FB hy _)))
    · simpa using g₀ i
    · simpa using g₁ i
  · simp [Dlx, h, zero_mem]

variable (p A) in
def frobeniusPowPolynomial₂ (k : ℕ) (q : (BmaxPlusWithCoefficients p A)[X]) : (BmaxPlusWithCoefficients p A)[X] :=
  Polynomial.expand _ (p ^ k) (q.map ((mφ p A).B ^ k : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A))

theorem eval_frobeniusIterate_polynomial (u : BmaxPlusWithCoefficients p A) (hu : (mφ p A).B u = u ^ p) (k : ℕ) (q : (BmaxPlusWithCoefficients p A)[X]) :
    (frobeniusPowPolynomial₂ p A k q).eval u = ((mφ p A).B ^ k : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) (q.eval u) := by
  have e : ∀ k, ((mφ p A).B ^ k : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) u = u ^ p ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [RingHom.coe_pow] at ih ⊢
      rw [Function.iterate_succ_apply', ih, map_pow, hu, ← pow_mul, pow_succ']
  rw [frobeniusPowPolynomial₂, Polynomial.expand_eval, Polynomial.eval_map, ← e k]
  exact (Polynomial.hom_eval₂ q (RingHom.id _) ((mφ p A).B ^ k : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A) u).symm

theorem dwork (hM : T.AmaxCoefficientProperties p A) {n : ℕ} (l₀ l₁ : Fin (n + 1) → ℕ) (M b : ℕ) (g₀ : ∀ i, l₀ i ≤ M) (g₁ : ∀ i, l₁ i ≤ M)
    (hb : ∀ k, (M + 1) * k ≤ b + 2 ^ k) (e₀ e₁ : AinfWithCoefficients p A) (a : Fin (n + 1) → A) (a' : A)
    (ha : a (Fin.last n) * a' = 1) (hid : e₀ * e₀ = e₀) (hs : e₀ + e₁ = 1) (hφ : (mφ p A).R e₀ = e₁) :
    ∃ Xm : GL (Fin (n + 1)) (BmaxPlusWithCoefficients p A),
      (∀ k : ℕ, HasEntriesInPowLattice ((k : ℤ) - b) (Xm.val -
        (((List.range k).map fun j => (Acx (C (rB p A e₀)) (C (rB p A e₁)) (C (p : BmaxPlusWithCoefficients p A) - X)
            (fun i => C (rB p A (aR p A (a i)))) l₀ l₁).map (frobeniusPowPolynomial₂ p A (j + 1))).prod *
          ((((List.range k).map fun j => (Acx (rB p A e₁) (rB p A e₀) (p : BmaxPlusWithCoefficients p A) (fun i => rB p A (aR p A (a i)))
            l₀ l₁).map ⇑((mφ p A).B ^ j : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A)).prod)⁻¹).map C).map
          (Polynomial.eval (rB p A (iR p A (tm (pb p))))))) ∧
      ((Acx e₀ e₁ (iR p A (xi p)) (fun i => aR p A (a i)) l₀ l₁).map (rB p A)).map (mφ p A).B *
          Xm.val.map (mφ p A).B = Xm.val * Acx (rB p A e₁) (rB p A e₀) (p : BmaxPlusWithCoefficients p A) (fun i => rB p A (aR p A (a i))) l₀ l₁ ∧
      HasEntriesInPowLattice (-(b : ℤ)) Xm.val ∧ HasEntriesInPowLattice (-(b : ℤ)) (Xm⁻¹).val := by
  set φ := (mφ p A).B with hφdef
  set u : BmaxPlusWithCoefficients p A := rB p A (iR p A (tm (pb p))) with hu
  have hu1 : u ∈ FB p A 1 := u_div
  have hup : φ u = u ^ p := φ_u
  set x₀ := rB p A e₀ with hx₀
  set x₁ := rB p A e₁ with hx₁
  set α : Fin (n + 1) → BmaxPlusWithCoefficients p A := fun i => rB p A (aR p A (a i)) with hα
  set β : BmaxPlusWithCoefficients p A := rB p A (aR p A a')
  have int : ∀ r : AinfWithCoefficients p A, rB p A r ∈ FB p A 0 := fun r => by simpa [rB] using algebraMap_mem_FB_zero (algebraMap _ _ r)
  have φ0 : φ x₀ = x₁ := by rw [hφdef, hx₀, hx₁, Mor.morphism_map_toBmax, hφ]
  have xs : x₀ + x₁ = 1 := by rw [← map_add, hs, map_one]
  have φ1 : φ x₁ = x₀ := by
    rw [eq_sub_of_add_eq' xs, map_sub, map_one, φ0]; linear_combination -xs
  have hid' : x₁ * x₁ = x₁ := by
    have : x₀ * x₀ = x₀ := by rw [← map_mul, hid]
    linear_combination this + (x₁ - x₀) * xs
  have hx₀₁ : x₀ = 1 - x₁ := eq_sub_of_add_eq xs
  have φα : ∀ i, φ (α i) = α i := fun i => by rw [hφdef, hα]; simp only [Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  have hαβ : α (Fin.last n) * β = 1 := by simp only [hα, β, ← map_mul, ha, map_one]
  obtain ⟨w, hw⟩ := hM.frobenius_xi_eq_p_mul_unit
  set y : BmaxPlusWithCoefficients p A := (p : BmaxPlusWithCoefficients p A) - u ^ p with hy
  have hxi : φ (rB p A (iR p A (xi p))) = y := by
    rw [xi, map_sub, map_sub, map_natCast, map_natCast, map_sub, map_natCast, ← hu, hup]
  have hyw : y = (primeUnitBmaxPlus p A : BmaxPlusWithCoefficients p A) * algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) w := by
    rw [← hxi, hφdef, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
    show algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) (algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (iR p A (φA (xi p)))) = _
    rw [hw, map_mul, map_natCast, unit_p_val_bmaxPlus]
  set y' : BmaxPlusWithCoefficients p A := (primeUnitBmaxPlus p A ^ (-1 : ℤ) : _ˣ).val * algebraMap (AmaxWithCoefficients p A) (BmaxPlusWithCoefficients p A) (w⁻¹ : _ˣ) with hy'
  have hyy : y * y' = 1 := by
    rw [hyw, hy', mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, mul_one, zpow_neg_one, Units.mul_inv]
  have hy'1 : y' ∈ FB p A (-1) := ⟨_, rfl⟩
  have hp0 : (p : BmaxPlusWithCoefficients p A) ∈ FB p A 0 := by simpa using algebraMap_mem_FB_zero (p : AmaxWithCoefficients p A)
  have hpp : (p : BmaxPlusWithCoefficients p A) * (primeUnitBmaxPlus p A ^ (-1 : ℤ) : _ˣ).val = 1 := by
    rw [← unit_p_val_bmaxPlus, zpow_neg_one, Units.mul_inv]
  have hpi : (primeUnitBmaxPlus p A ^ (-1 : ℤ) : _ˣ).val ∈ FB p A (-1) := ⟨1, by simp⟩
  have hy0 : y ∈ FB p A 0 := sub_mem hp0 (FB_le_FB_of_le (by positivity) (pow_mem_FB hu1 p))
  set G : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p A) := x₁ • DworkCompanionMatrix α + x₀ • 1 with hG
  set G' : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p A) := x₁ • CompanionMatrixInverse α β + x₀ • 1 with hG'
  have iα : ∀ i, α i ∈ FB p A 0 := fun i => int _
  have bG : HasEntriesInPowLattice 0 G := ((HasEntriesInPowLattice.smul (int _) (MF_zero_Cmx iα)).mono (by omega)).add ((HasEntriesInPowLattice.smul (int _) MF_zero_one).mono (by omega))
  have bG' : HasEntriesInPowLattice 0 G' :=
    ((HasEntriesInPowLattice.smul (int _) (MF_zero_Cix iα (int _))).mono (by omega)).add ((HasEntriesInPowLattice.smul (int _) MF_zero_one).mono (by omega))
  have hGG : G * G' = 1 := by
    rw [hG, hG', orth_mul x₁ x₀ hid' hx₀₁, Cmx_inv α β hαβ, Matrix.one_mul, ← add_smul, add_comm x₁, xs, one_smul]
  have inv : ∀ z z' : BmaxPlusWithCoefficients p A, z * z' = 1 → z' ∈ FB p A (-1) →
      Acx x₁ x₀ z α l₀ l₁ * (Dlx x₁ x₀ z' l₀ l₁ * G') = 1 ∧ HasEntriesInPowLattice (-(M : ℤ)) (Dlx x₁ x₀ z' l₀ l₁ * G') := by
    intro z z' hz hz1
    constructor
    · rw [Acx, Matrix.mul_assoc, ← Matrix.mul_assoc (Dlx x₁ x₀ z l₀ l₁), Dlx_inv x₁ x₀ z z' hid' hx₀₁ hz,
        Matrix.one_mul]
      exact hGG
    · refine ((MF_Dlx_of_le (int _) (int _) hz1 l₀ l₁ (a := -(M : ℤ)) (fun i => ?_) fun i => ?_).mul bG').mono (by omega)
      · have := g₀ i; omega
      · have := g₁ i; omega
  have bnd : ∀ z : BmaxPlusWithCoefficients p A, z ∈ FB p A 0 → HasEntriesInPowLattice 0 (Acx x₁ x₀ z α l₀ l₁) := fun z hz =>
    (bG.mul (MF_Dlx_of_le (int _) (int _) hz l₀ l₁ (a := 0) (by simp) (by simp))).mono (by omega)
  obtain ⟨hU, bU'⟩ := inv y y' hyy hy'1
  obtain ⟨hV, bV'⟩ := inv p _ hpp hpi
  have dz : ∀ l : ℕ, ∃ d ∈ FB p A 0, y ^ l - (p : BmaxPlusWithCoefficients p A) ^ l = u ^ p * d := fun l => by
    refine ⟨-∑ i ∈ Finset.range l, y ^ i * (p : BmaxPlusWithCoefficients p A) ^ (l - 1 - i),
      neg_mem (sum_mem fun i _ => ?_), ?_⟩
    · simpa using mul_mem_scaledAmaxLattice (pow_mem_FB hy0 i) (pow_mem_FB hp0 (l - 1 - i))
    · rw [← geom_sum₂_mul y (p : BmaxPlusWithCoefficients p A) l, show y - (p : BmaxPlusWithCoefficients p A) = -u ^ p by rw [hy]; ring]; ring
  choose d hd hd' using dz
  set D : Matrix (Fin (n + 1)) (Fin (n + 1)) (BmaxPlusWithCoefficients p A) :=
    G * (x₁ • Matrix.diagonal (fun i => d (l₀ i)) + x₀ • Matrix.diagonal (fun i => d (l₁ i))) with hDdef
  have bdiag : ∀ l : Fin (n + 1) → ℕ, HasEntriesInPowLattice 0 (Matrix.diagonal fun i => d (l i)) := fun l i j => by
    by_cases h : i = j
    · subst h; simpa using hd _
    · simp [h, zero_mem]
  have bD : HasEntriesInPowLattice 0 D :=
    (bG.mul (((HasEntriesInPowLattice.smul (int _) (bdiag _)).mono (le_of_eq (zero_add 0).symm)).add
      ((HasEntriesInPowLattice.smul (int _) (bdiag _)).mono (le_of_eq (zero_add 0).symm)))).mono (le_of_eq (zero_add 0).symm)
  have hUV : Acx x₁ x₀ y α l₀ l₁ - Acx x₁ x₀ p α l₀ l₁ = u ^ p • D := by
    rw [Acx, Acx, ← Matrix.mul_sub, hDdef, ← Matrix.mul_smul]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Dlx, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      linear_combination x₁ * hd' (l₀ i) + x₀ * hd' (l₁ i)
    · simp [Dlx, h]
  obtain ⟨Xm, c1, c2, c3, c4⟩ := core hM (bnd y hy0) (bnd p hp0) bU' bV' hU hV hup hu1 bD hUV hb
  have eT : ((Acx e₀ e₁ (iR p A (xi p)) (fun i => aR p A (a i)) l₀ l₁).map (rB p A)).map φ =
      Acx x₁ x₀ y α l₀ l₁ := by
    rw [map_Acx, map_Acx, φ0, φ1, hxi]
    congr 1
    exact funext φα
  refine ⟨Xm, fun k => ?_, ?_, c3, c4⟩
  · refine (congrArg (fun Z => HasEntriesInPowLattice ((k : ℤ) - b) (Xm.val - Z)) ?_).mpr (c1 k)
    show (Polynomial.evalRingHom u).mapMatrix _ = _
    rw [map_mul, map_list_prod, List.map_map, ← frobeniusProduct_mul_inv φ _ _ _ hV k]
    congr 1
    · rw [PP]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      ext i l
      simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
      rw [eval_frobeniusIterate_polynomial u hup]
      have e := congrFun (congrFun eT i) l
      rw [← e]
      simp only [Matrix.map_apply]
      rw [RingHom.coe_pow, RingHom.coe_pow, Function.iterate_succ_apply]
      congr 2
      rw [← Polynomial.coe_evalRingHom]
      have f1 := congrFun (congrFun (map_Acx (Polynomial.evalRingHom u) (C x₀) (C x₁) (C (p : BmaxPlusWithCoefficients p A) - X)
        (fun i => C (α i)) l₀ l₁) i) l
      have f2 := congrFun (congrFun (map_Acx (rB p A) e₀ e₁ (iR p A (xi p)) (fun i => aR p A (a i)) l₀ l₁) i) l
      rw [Matrix.map_apply] at f1 f2
      rw [f1, f2]
      simp [xi, hu, x₀, x₁, α]
    · ext i l
      simp [PP, φ]
  · rw [eT]; exact c2
end analytic
end ArtinAllFieldsProofs.DworkFrobeniusLimit

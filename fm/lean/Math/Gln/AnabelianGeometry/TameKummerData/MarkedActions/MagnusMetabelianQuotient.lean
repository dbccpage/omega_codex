import Gln.AnabelianGeometry.TameKummerData.MarkedActions.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroup
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.MagnusCongruences
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime]

def rightLetterPart (f : NoncommPadicPowerSeries p (Fin 2)) (i : Fin 2) : NoncommPadicPowerSeries p (Fin 2) := fun w => f (w ++ [i])

def wordCoeffSum (f : NoncommPadicPowerSeries p (Fin 2)) (n c : ℕ) : ℤ_[p] :=
  ∑ v ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun v => (Finset.univ.filter fun i => v i = 0).card = c), f (List.ofFn v)

theorem coeff_ab (f : NoncommPadicPowerSeries p (Fin 2)) (k : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff k (commutativeImage f) = wordCoeffSum f (k 0 + k 1) (k 0) := rfl

theorem card_snoc {n : ℕ} (u : Fin n → Fin 2) (a : Fin 2) :
    (Finset.univ.filter fun i => Fin.snocEquiv (fun _ => Fin 2) (a, u) i = 0).card
      = (Finset.univ.filter fun i => u i = 0).card + (if a = 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem ofFn_snoc {n : ℕ} (u : Fin n → Fin 2) (a : Fin 2) :
    List.ofFn (Fin.snocEquiv (fun _ => Fin 2) (a, u)) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem wordCoeffSum_succ (f : NoncommPadicPowerSeries p (Fin 2)) (n c : ℕ) :
    wordCoeffSum f (n + 1) c = wordCoeffSum (rightLetterPart f 1) n c +
      (if c = 0 then 0 else wordCoeffSum (rightLetterPart f 0) n (c - 1)) := by
  unfold wordCoeffSum
  rw [Finset.sum_filter, ← (Fin.snocEquiv (fun _ => Fin 2)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp only [card_snoc, ofFn_snoc, Finset.sum_filter, rightLetterPart]
  rcases c with _ | c
  · simp
  · simp only [Fin.isValue, ↓reduceIte, add_zero, Nat.add_right_cancel_iff, Nat.add_one_ne_zero,
      Nat.add_sub_cancel, one_ne_zero]
    rw [add_comm]

theorem wordCoeffSum_zero (f : NoncommPadicPowerSeries p (Fin 2)) (c : ℕ) :
    wordCoeffSum f 0 c = if c = 0 then f [] else 0 := by
  unfold wordCoeffSum
  rw [Finset.sum_filter, Fintype.sum_unique]
  simp [eq_comm]

theorem wordCoeffSum_eq_zero_of_lt (f : NoncommPadicPowerSeries p (Fin 2)) {n c : ℕ} (h : n < c) : wordCoeffSum f n c = 0 := by
  unfold wordCoeffSum
  apply Finset.sum_eq_zero
  intro v hv
  rw [Finset.mem_filter] at hv
  have := Finset.card_le_univ (Finset.univ.filter fun i => v i = 0)
  simp at this
  omega

theorem coeff_X_mul_eq_ite_sub_single (i : Fin 2) (φ : MvPowerSeries (Fin 2) ℤ_[p]) (k : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff k (MvPowerSeries.X i * φ) =
      if 1 ≤ k i then MvPowerSeries.coeff (k - Finsupp.single i 1) φ else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

theorem finsupp_fin_two_eq_zero_iff (k : Fin 2 →₀ ℕ) : k = 0 ↔ k 0 = 0 ∧ k 1 = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

theorem commutativeImage_eq_C_add_rightLetterPart (f : NoncommPadicPowerSeries p (Fin 2)) :
    commutativeImage f = MvPowerSeries.C (f []) + MvPowerSeries.X 0 * commutativeImage (rightLetterPart f 0) +
      MvPowerSeries.X 1 * commutativeImage (rightLetterPart f 1) := by
  ext k
  rw [map_add, map_add, coeff_X_mul_eq_ite_sub_single, coeff_X_mul_eq_ite_sub_single, MvPowerSeries.coeff_C,
    coeff_ab, coeff_ab, coeff_ab]
  simp only [finsupp_fin_two_eq_zero_iff]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Nat.sub_zero]
  generalize k 0 = a
  generalize k 1 = b
  rcases a with _ | a <;> rcases b with _ | b
  · simp [wordCoeffSum_zero]
  · simp [wordCoeffSum_succ]
  · rw [Nat.add_zero, wordCoeffSum_succ, wordCoeffSum_eq_zero_of_lt _ (Nat.lt_succ_self a)]
    simp
  · have e1 : a + 1 + (b + 1) = (a + 1 + b) + 1 := by omega
    have e2 : a + 1 - 1 + (b + 1) = a + 1 + b := by omega
    have e3 : a + 1 + (b + 1 - 1) = a + 1 + b := by omega
    rw [e1, wordCoeffSum_succ, e2, e3]
    simp [add_comm]

theorem commutativeImage_add (f g : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (add f g) = commutativeImage f + commutativeImage g := by
  ext k
  rw [map_add, coeff_ab, coeff_ab, coeff_ab]
  unfold wordCoeffSum
  rw [← Finset.sum_add_distrib]
  rfl

theorem ab_smul (a : ℤ_[p]) (f : NoncommPadicPowerSeries p (Fin 2)) :
    commutativeImage (smul a f) = MvPowerSeries.C a * commutativeImage f := by
  ext k
  rw [MvPowerSeries.coeff_C_mul, coeff_ab, coeff_ab]
  unfold wordCoeffSum
  rw [Finset.mul_sum]
  rfl

theorem commutativeImage_zero : commutativeImage (tZero : NoncommPadicPowerSeries p (Fin 2)) = 0 := by
  ext k
  show wordCoeffSum tZero _ _ = 0
  simp [wordCoeffSum, tZero]

theorem rightLetterPart_mul (f g : NoncommPadicPowerSeries p (Fin 2)) (i : Fin 2) :
    rightLetterPart (mul f g) i = add (mul f (rightLetterPart g i)) (smul (g []) (rightLetterPart f i)) := by
  funext w
  simp only [rightLetterPart, mul, add, smul, List.length_append, List.length_singleton]
  rw [Finset.sum_range_succ, mul_comm (g [])]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]

theorem coeff_X_mul_congr_of_coeff_eq (i : Fin 2) {φ ψ : MvPowerSeries (Fin 2) ℤ_[p]} (k : Fin 2 →₀ ℕ)
    (h : ∀ k' : Fin 2 →₀ ℕ, k' 0 + k' 1 < k 0 + k 1 →
      MvPowerSeries.coeff k' φ = MvPowerSeries.coeff k' ψ) :
    MvPowerSeries.coeff k (MvPowerSeries.X i * φ) = MvPowerSeries.coeff k (MvPowerSeries.X i * ψ) := by
  rw [coeff_X_mul_eq_ite_sub_single, coeff_X_mul_eq_ite_sub_single]
  split_ifs with hk
  · apply h
    fin_cases i <;> simp at hk ⊢ <;> omega
  · rfl

theorem ab_mul_aux (N : ℕ) : ∀ (f g : NoncommPadicPowerSeries p (Fin 2)) (k : Fin 2 →₀ ℕ), k 0 + k 1 = N →
    MvPowerSeries.coeff k (commutativeImage (mul f g)) = MvPowerSeries.coeff k (commutativeImage f * commutativeImage g) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f g k hk
  have ih' : ∀ (f g : NoncommPadicPowerSeries p (Fin 2)) (k' : Fin 2 →₀ ℕ), k' 0 + k' 1 < k 0 + k 1 →
      MvPowerSeries.coeff k' (commutativeImage (mul f g)) = MvPowerSeries.coeff k' (commutativeImage f * commutativeImage g) :=
    fun f g k' hk' => ih _ (hk ▸ hk') f g k' rfl
  have hf := commutativeImage_eq_C_add_rightLetterPart f
  have hg := commutativeImage_eq_C_add_rightLetterPart g
  have e : commutativeImage f * commutativeImage g = MvPowerSeries.C (mul f g []) +
      MvPowerSeries.X 0 * (commutativeImage f * commutativeImage (rightLetterPart g 0) + MvPowerSeries.C (g []) * commutativeImage (rightLetterPart f 0)) +
      MvPowerSeries.X 1 * (commutativeImage f * commutativeImage (rightLetterPart g 1) + MvPowerSeries.C (g []) * commutativeImage (rightLetterPart f 1)) := by
    rw [tr_mul_const, map_mul]
    linear_combination (commutativeImage f) * hg + (MvPowerSeries.C (g [])) * hf
  rw [commutativeImage_eq_C_add_rightLetterPart (mul f g), e, rightLetterPart_mul, rightLetterPart_mul, commutativeImage_add, commutativeImage_add, ab_smul,
    ab_smul]
  simp only [map_add]
  congr 1
  · congr 1
    apply coeff_X_mul_congr_of_coeff_eq
    intro k' hk'
    rw [map_add, map_add, ih' f _ k' hk']
  · apply coeff_X_mul_congr_of_coeff_eq
    intro k' hk'
    rw [map_add, map_add, ih' f _ k' hk']

theorem commutativeImage_mul (f g : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (mul f g) = commutativeImage f * commutativeImage g := by
  ext k
  exact ab_mul_aux _ f g k rfl

theorem constantCoeff_commutativeImage (f : NoncommPadicPowerSeries p (Fin 2)) : MvPowerSeries.constantCoeff (commutativeImage f) = f [] := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ab]
  simp [wordCoeffSum_zero]

theorem rightLetterPart_one (i : Fin 2) : rightLetterPart (one : NoncommPadicPowerSeries p (Fin 2)) i = tZero := by
  funext w
  simp [rightLetterPart, one, tZero]

theorem commutativeImage_one : commutativeImage (one : NoncommPadicPowerSeries p (Fin 2)) = 1 := by
  rw [commutativeImage_eq_C_add_rightLetterPart, rightLetterPart_one, rightLetterPart_one, commutativeImage_zero]
  simp [one]

theorem R_var (c i : Fin 2) :
    rightLetterPart (var c : NoncommPadicPowerSeries p (Fin 2)) i = if i = c then one else tZero := by
  funext w
  by_cases hi : i = c
  · subst hi
    by_cases hw : w = []
    · subst hw
      simp [rightLetterPart, var, one]
    · simp [rightLetterPart, var, one, hw]
  · simp [rightLetterPart, var, tZero, hi]
    intro h
    rcases w with _ | ⟨a, w⟩ <;> simp_all

theorem ab_var (c : Fin 2) : commutativeImage (var c : NoncommPadicPowerSeries p (Fin 2)) = MvPowerSeries.X c := by
  rw [commutativeImage_eq_C_add_rightLetterPart, R_var, R_var]
  fin_cases c <;> simp [var, commutativeImage_one, commutativeImage_zero]

theorem ab_gen (c : Fin 2) : commutativeImage (gen c : NoncommPadicPowerSeries p (Fin 2)) = 1 + MvPowerSeries.X c := by
  rw [gen, commutativeImage_add, commutativeImage_one, ab_var]

theorem R_gen (c i : Fin 2) :
    rightLetterPart (gen c : NoncommPadicPowerSeries p (Fin 2)) i = if i = c then one else tZero := by
  have e : rightLetterPart (gen c : NoncommPadicPowerSeries p (Fin 2)) i = add (rightLetterPart one i) (rightLetterPart (var c) i) := rfl
  rw [e, rightLetterPart_one, R_var]
  split_ifs <;> funext w <;> simp [add, tZero]

def hasConstLogDerivs (P : MvPowerSeries (Fin 2) ℤ_[p]) : Prop :=
  MvPowerSeries.constantCoeff P = 1 ∧ ∀ i : Fin 2, ∃ c : ℤ_[p],
    (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv (R := ℤ_[p]) i P = MvPowerSeries.C c * P

theorem hasConstLogDerivs_one : hasConstLogDerivs (1 : MvPowerSeries (Fin 2) ℤ_[p]) :=
  ⟨map_one _, fun _ => ⟨0, by simp⟩⟩

theorem hasConstLogDerivs_one_add_X (c : Fin 2) :
    hasConstLogDerivs (1 + MvPowerSeries.X c : MvPowerSeries (Fin 2) ℤ_[p]) := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases h : i = c
  · subst h
    exact ⟨1, by simp [MvPowerSeries.pderiv_X_self]⟩
  · exact ⟨0, by simp [MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]⟩

theorem hasConstLogDerivs_mul {P R : MvPowerSeries (Fin 2) ℤ_[p]} (hP : hasConstLogDerivs P) (hR : hasConstLogDerivs R) :
    hasConstLogDerivs (P * R) := by
  refine ⟨by rw [map_mul, hP.1, hR.1, one_mul], fun i => ?_⟩
  obtain ⟨c, hc⟩ := hP.2 i
  obtain ⟨d, hd⟩ := hR.2 i
  refine ⟨c + d, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add]
  linear_combination P * hd + R * hc

theorem hasConstLogDerivs_of_mul_eq_one {P R : MvPowerSeries (Fin 2) ℤ_[p]} (hP : hasConstLogDerivs P) (hPR : P * R = 1) :
    hasConstLogDerivs R := by
  have hR0 : MvPowerSeries.constantCoeff R = 1 := by
    have := congrArg MvPowerSeries.constantCoeff hPR
    rw [map_mul, hP.1, one_mul, map_one] at this
    exact this
  refine ⟨hR0, fun i => ?_⟩
  obtain ⟨c, hc⟩ := hP.2 i
  have hD : P * MvPowerSeries.pderiv (R := ℤ_[p]) i R + R * MvPowerSeries.pderiv (R := ℤ_[p]) i P = 0 := by
    have := congrArg (MvPowerSeries.pderiv (R := ℤ_[p]) i) hPR
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_one] at this
    exact this
  refine ⟨-c, ?_⟩
  rw [map_neg]
  linear_combination (-(1 + MvPowerSeries.X i) * MvPowerSeries.pderiv (R := ℤ_[p]) i R -
    MvPowerSeries.C c * R) * hPR + ((1 + MvPowerSeries.X i) * R) * hD - R ^ 2 * hc

theorem Q_magnus (w : FreeGroup (Fin 2)) : hasConstLogDerivs (commutativeImage (magnus (p := p) w)) := by
  induction w using CompatibilityTheory.FreeGroup.induction_on with
  | C1 =>
    rw [magnus_one, commutativeImage_one]
    exact hasConstLogDerivs_one
  | of x =>
    have e : magnus (p := p) (FreeGroup.of x) = gen x := by
      simp [magnus, FreeGroup.toWord_of, prodL, tr_mul_one]
    rw [e, ab_gen]
    exact hasConstLogDerivs_one_add_X x
  | inv_of x hx =>
    rw [magnus_inv]
    apply hasConstLogDerivs_of_mul_eq_one hx
    rw [← commutativeImage_mul, tr_mul_inv (magnus_const _), commutativeImage_one]
  | mul x y hx hy =>
    rw [magnus_mul, commutativeImage_mul]
    exact hasConstLogDerivs_mul hx hy

theorem hasConstLogDerivs_pderiv_eq {P : MvPowerSeries (Fin 2) ℤ_[p]} (hP : hasConstLogDerivs P) (i : Fin 2) :
    (1 + MvPowerSeries.X i) * MvPowerSeries.pderiv (R := ℤ_[p]) i P =
      MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single i 1) P) * P := by
  obtain ⟨c, hc⟩ := hP.2 i
  have h := congrArg MvPowerSeries.constantCoeff hc
  rw [map_mul, map_mul, hP.1, mul_one, MvPowerSeries.constantCoeff_C, map_add, map_one,
    MvPowerSeries.constantCoeff_X, add_zero, one_mul,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv] at h
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  rw [h]
  exact hc

theorem coeff_single_commutativeImage (f : NoncommPadicPowerSeries p (Fin 2)) (i : Fin 2) :
    MvPowerSeries.coeff (Finsupp.single i 1) (commutativeImage f) = f [i] := by
  have e0 := wordCoeffSum_succ f 0 1
  have e1 := wordCoeffSum_succ f 0 0
  simp [wordCoeffSum_zero, rightLetterPart] at e0 e1
  rw [coeff_ab]
  fin_cases i <;> simp [e0, e1]

theorem coeff_one_add_X_mul_pderiv (P : MvPowerSeries (Fin 2) ℤ_[p]) (i : Fin 2) (c : ℤ_[p])
    (k : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff k ((1 + MvPowerSeries.X i) * MvPowerSeries.pderiv (R := ℤ_[p]) i P -
      MvPowerSeries.C c * P) =
      MvPowerSeries.coeff (k + Finsupp.single i 1) P * ((k i : ℤ_[p]) + 1) +
        MvPowerSeries.coeff k P * (k i : ℤ_[p]) - c * MvPowerSeries.coeff k P := by
  rw [map_sub, add_mul, one_mul, map_add, coeff_X_mul_eq_ite_sub_single, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_pderiv]
  split_ifs with h
  · rw [MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)]
    have e : (k - Finsupp.single i 1 : Fin 2 →₀ ℕ) i = k i - 1 := by simp
    rw [e, Nat.cast_sub h, Nat.cast_one, sub_add_cancel]
  · have e : k i = 0 := by omega
    rw [e]
    simp

theorem ab_dvd {g g' : NoncommPadicPowerSeries p (Fin 2)} {N K : ℕ}
    (h : ∀ u : List (Fin 2), u.length ≤ N → (p : ℤ_[p]) ^ K ∣ g u - g' u)
    (k : Fin 2 →₀ ℕ) (hk : k 0 + k 1 ≤ N) :
    (p : ℤ_[p]) ^ K ∣ MvPowerSeries.coeff k (commutativeImage g) - MvPowerSeries.coeff k (commutativeImage g') := by
  rw [coeff_ab, coeff_ab]
  unfold wordCoeffSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun v _ => h _ (by rw [List.length_ofFn]; exact hk)

theorem hasConstLogDerivs_of_mem_freeProP {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g ∈ F p (Fin 2)) : hasConstLogDerivs (commutativeImage g) := by
  refine ⟨by rw [constantCoeff_commutativeImage, apply_nil_eq_one_of_mem_freeProP hg],
    fun i => ⟨MvPowerSeries.coeff (Finsupp.single i 1) (commutativeImage g), ?_⟩⟩
  rw [← sub_eq_zero]
  ext k
  rw [map_zero, coeff_one_add_X_mul_pderiv]
  apply padicInt_eq_zero_of_forall_pow_dvd_aux
  intro K
  obtain ⟨w, hw⟩ := hg (k 0 + k 1 + 1) K
  have hQw := hasConstLogDerivs_pderiv_eq (Q_magnus (p := p) w) i
  have h0 := congrArg (MvPowerSeries.coeff k) (sub_eq_zero.2 hQw)
  rw [map_zero, coeff_one_add_X_mul_pderiv] at h0
  have dA := ab_dvd hw (k + Finsupp.single i 1) (by
    fin_cases i <;> simp <;> omega)
  have dB := ab_dvd hw k (by omega)
  have dC := ab_dvd hw (Finsupp.single i 1) (by
    fin_cases i <;> simp)
  have := dvd_sub (dvd_add (dvd_mul_of_dvd_left dA ((k i : ℤ_[p]) + 1))
    (dvd_mul_of_dvd_left dB (k i : ℤ_[p])))
    (dvd_add (dvd_mul_of_dvd_right dB (MvPowerSeries.coeff (Finsupp.single i 1) (commutativeImage g)))
      (dvd_mul_of_dvd_left dC (MvPowerSeries.coeff k (commutativeImage (magnus (p := p) w)))))
  convert this using 1
  linear_combination h0

theorem ab_gam2 {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g ∈ gam p (Fin 2) 2) : commutativeImage g = 1 := by
  have hQ := hasConstLogDerivs_of_mem_freeProP (mem_freeProP_of_mem_lowerCentral hg)
  apply MvPowerSeries.pderiv.ext
  · intro i
    have hc := hasConstLogDerivs_pderiv_eq hQ i
    rw [coeff_single_commutativeImage, hg.2 [i] (by simp) (by simp), map_zero, zero_mul] at hc
    have hu : IsUnit (1 + MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
    rw [hu.mul_right_eq_zero.1 hc, MvPowerSeries.pderiv_one]
  · rw [constantCoeff_commutativeImage, apply_nil_eq_one_of_mem_freeProP (mem_freeProP_of_mem_lowerCentral hg), map_one]

variable {G : Type} [Group G] {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

theorem exists_isMetabelianImage₂ (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1)
    {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g ∈ F p (Fin 2)) : ∃ m : D.Pr, isMagnusMetabelianImage D g m := by
  have hu : IsUnit (commutativeImage g) := MvPowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [constantCoeff_commutativeImage, apply_nil_eq_one_of_mem_freeProP hg]
    exact isUnit_one)
  exact ⟨(hu.unit, fun i => commutativeImage (fun w => g (w ++ [i]))), hu.unit_spec, fun i => rfl⟩

theorem isMetabelianImage_mul₂ {g h : NoncommPadicPowerSeries p (Fin 2)} {m n : D.Pr} (hh : h [] = 1) (hm : isMagnusMetabelianImage D g m)
    (hn : isMagnusMetabelianImage D h n) : isMagnusMetabelianImage D (mul g h) (D.mul m n) := by
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hn1, hn2⟩ := hn
  refine ⟨?_, fun i => ?_⟩
  · have e1 : (((D.mul m n).1 : (MvPowerSeries (Fin 2) ℤ_[p])ˣ) : MvPowerSeries (Fin 2) ℤ_[p])
        = (m.1 : MvPowerSeries (Fin 2) ℤ_[p]) * (n.1 : MvPowerSeries (Fin 2) ℤ_[p]) := rfl
    rw [e1, hm1, hn1, commutativeImage_mul]
  · have e2 : (D.mul m n).2 i = m.2 i + (m.1 : MvPowerSeries (Fin 2) ℤ_[p]) * n.2 i := rfl
    rw [e2, hm2, hn2, hm1]
    show commutativeImage (rightLetterPart g i) + commutativeImage g * commutativeImage (rightLetterPart h i) = commutativeImage (rightLetterPart (mul g h) i)
    rw [rightLetterPart_mul, commutativeImage_add, ab_smul, commutativeImage_mul, hh, map_one, one_mul]
    ring

theorem isMetabelianImage_gen₂ (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) :
    isMagnusMetabelianImage D (gen (0 : Fin 2)) D.x ∧ isMagnusMetabelianImage D (gen (1 : Fin 2)) D.y := by
  refine ⟨⟨?_, fun i => ?_⟩, ⟨?_, fun i => ?_⟩⟩
  · show (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = _
    rw [h0, ab_gen]
  · show G5Data.dx i = commutativeImage (rightLetterPart (gen 0) i)
    rw [R_gen]
    fin_cases i <;> simp [G5Data.dx, commutativeImage_one, commutativeImage_zero]
  · show (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = _
    rw [h1, ab_gen]
  · show G5Data.dy i = commutativeImage (rightLetterPart (gen 1) i)
    rw [R_gen]
    fin_cases i <;> simp [G5Data.dy, commutativeImage_one, commutativeImage_zero]

theorem mem_derived_of_isMetabelianImage (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1)
    {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g ∈ gam p (Fin 2) 2) {m : D.Pr}
    (hm : isMagnusMetabelianImage D g m) : D.Mem' m := by
  have hab := ab_gam2 hg
  have hd := commutativeImage_eq_C_add_rightLetterPart g
  rw [hab, apply_nil_eq_one_of_mem_freeProP (mem_freeProP_of_mem_lowerCentral hg), map_one] at hd
  obtain ⟨hm1, hm2⟩ := hm
  refine ⟨Units.ext (by rw [hm1, hab, Units.val_one]), ?_⟩
  have e0 : m.2 0 = commutativeImage (rightLetterPart g 0) := hm2 0
  have e1 : m.2 1 = commutativeImage (rightLetterPart g 1) := hm2 1
  show D.e0 * m.2 0 + D.e1 * m.2 1 = 0
  rw [G5Data.e0, G5Data.e1, h0, h1, e0, e1]
  linear_combination -hd

end

end TameKummerData

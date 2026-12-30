import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.ForMathlib.Compatibility.Lemmas
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
section prod
variable {M : Type} [CommMonoid M] {m : ℕ}
def PP (f : Fin m → M) (k : ℕ) : M := ∏ i : {i : Fin m // k ≤ i.1}, f i.1
theorem tailProd_eq_one_of_le (f : Fin m → M) {k : ℕ} (h : m ≤ k) : PP f k = 1 := by
  haveI : IsEmpty {i : Fin m // k ≤ i.1} := ⟨fun i => by have := i.1.2; have := i.2; omega⟩
  exact Finset.prod_of_isEmpty _
theorem tailProd_eq_mul_succ (f : Fin m → M) {k : ℕ} (h : k < m) : PP f k = f ⟨k, h⟩ * PP f (k + 1) := by
  classical
  have e : ∀ j : ℕ, PP f j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => j ≤ i.1), f i := fun j =>
    (Finset.prod_subtype _ (by simp) _).symm
  rw [e, e, ← Finset.prod_insert (by simp)]
  refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
end prod
theorem map_tailProd {M M' : Type} [CommMonoid M] [CommMonoid M'] (φ : M →* M') {m : ℕ} (f : Fin m → M) (k : ℕ) :
    φ (PP f k) = PP (fun i => φ (f i)) k := map_prod φ _ _
theorem PP_pos_of_forall_pos {m : ℕ} {f : Fin m → ℝ} (h : ∀ i, 0 < f i) (k : ℕ) : 0 < PP f k :=
  Finset.prod_pos fun i _ => h i.1
theorem tailProd_le_pow {m : ℕ} {f : Fin m → ℝ} {X : ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ X) (hX : 1 ≤ X) (k : ℕ) :
    PP f k ≤ X ^ m := by
  have c : Fintype.card {i : Fin m // k ≤ i.1} ≤ m := by rw [card_rows]; omega
  calc PP f k ≤ ∏ _i : {i : Fin m // k ≤ i.1}, X := Finset.prod_le_prod₀ (fun i _ => h0 _) fun i _ => h _
    _ = X ^ Fintype.card {i : Fin m // k ≤ i.1} := by simp
    _ ≤ X ^ m := pow_le_pow_right₀ hX c
theorem chain {n : ℕ} {τ : Fin (n + 1) → ℝ} {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (t0 : ∀ i, 0 < τ i)
    (h : ∀ i : Fin n, l * τ i.castSucc ≤ τ i.succ) (j : Fin (n + 1)) : l ^ n * τ j ≤ τ (Fin.last n) := by
  have key : ∀ d (j : ℕ) (hj : j + d = n), l ^ d * τ ⟨j, by omega⟩ ≤ τ (Fin.last n) := by
    intro d
    induction d with
    | zero => intro j hj; simp only [pow_zero, one_mul]; exact le_of_eq (congrArg τ (Fin.ext (by simp; omega)))
    | succ d ih =>
      intro j hj
      have a := h ⟨j, by omega⟩
      have b := ih (j + 1) (by omega)
      calc l ^ (d + 1) * τ ⟨j, by omega⟩ = l ^ d * (l * τ ⟨j, by omega⟩) := by ring
        _ ≤ l ^ d * τ ⟨j + 1, by omega⟩ := mul_le_mul_of_nonneg_left a (by positivity)
        _ ≤ _ := b
  have := key (n - j.1) j.1 (by have := j.2; omega)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (t0 j).le) this
  exact pow_le_pow_of_le_one l0.le l1 (by have := j.2; omega)
theorem quot_ge {n : ℕ} {t : Fin (n + 1) → ℝ} {lo hi : ℝ} (t0 : ∀ i, 0 < t i) (l0 : 0 < lo)
    (h1 : ∀ k, lo ≤ PP t k) (h2 : ∀ k, PP t k ≤ hi) (i : Fin n) :
    lo ^ 2 / hi ^ 2 ≤ t i.castSucc / t i.succ := by
  have e1 := tailProd_eq_mul_succ t (k := i.1) (by have := i.2; omega)
  have e2 := tailProd_eq_mul_succ t (k := i.1 + 1) (by have := i.2; omega)
  have c1 : (⟨i.1, by have := i.2; omega⟩ : Fin (n + 1)) = i.castSucc := rfl
  have c2 : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (n + 1)) = i.succ := rfl
  rw [c1] at e1; rw [c2] at e2
  have p0 := PP_pos_of_forall_pos t0 i.1
  have p1 := PP_pos_of_forall_pos t0 (i.1 + 1)
  have p2 := PP_pos_of_forall_pos t0 (i.1 + 1 + 1)
  have a0 := t0 i.castSucc
  have b0 := t0 i.succ
  have e : t i.castSucc / t i.succ = PP t i.1 * PP t (i.1 + 1 + 1) / PP t (i.1 + 1) ^ 2 := by
    rw [e1, e2]; field_simp
  rw [e]
  have q1 := h1 i.1
  have q2 := h1 (i.1 + 1 + 1)
  have q3 := h2 (i.1 + 1)
  have q4 : lo ^ 2 ≤ PP t i.1 * PP t (i.1 + 1 + 1) := by nlinarith
  have q5 : PP t (i.1 + 1) ^ 2 ≤ hi ^ 2 := by gcongr
  exact div_le_div₀ (by positivity) q4 (by positivity) q5
section loc
variable {R : Type} [NormedField R] {m : ℕ}
theorem rh_le_factorial_mul_pow (a : Matrix (Fin m) (Fin m) R) {B : ℝ} (hB : 1 ≤ B) (h : ∀ i j, ‖a i j‖ ≤ B) (k : ℕ) :
    rh a k ≤ m.factorial * B ^ m := by
  refine minorNorm_le (by positivity) fun s => ?_
  have l := Matrix.det_le (A := (CellEstimates.rowsFrom a k).submatrix id s) (abv := NormedField.toAbsoluteValue R) (x := B) fun i j => h _ _
  have c : Fintype.card {i : Fin m // k ≤ i.1} ≤ m := by rw [card_rows]; omega
  have l' : ‖lowerRowsMinor a k s‖ ≤ (Fintype.card {i : Fin m // k ≤ i.1}).factorial • B ^ Fintype.card {i : Fin m // k ≤ i.1} := l
  refine l'.trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le c) (pow_le_pow_right₀ hB c) (by positivity) (by positivity)
theorem rh_eq_one_of_last_row {n : ℕ} {a : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : ∀ j, a (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j) : rh a n = 1 := by
  have hl : ∀ i : {i : Fin (n + 1) // n ≤ i.1}, i = ⟨Fin.last n, le_refl _⟩ := fun i =>
    Subtype.ext (Fin.ext (by have := i.1.2; have := i.2; simp; omega))
  haveI : Unique {i : Fin (n + 1) // n ≤ i.1} := ⟨⟨⟨Fin.last n, le_refl _⟩⟩, hl⟩
  have e : ∀ s, lowerRowsMinor a n s = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (s ⟨Fin.last n, le_refl _⟩) := fun s => by
    rw [lowerRowsMinor, det_unique, ← h]
    show a (default : {i : Fin (n + 1) // n ≤ i.1}).1 (s _) = _
    rw [hl default]
  refine le_antisymm (minorNorm_le zero_le_one fun s => ?_) ?_
  · rw [e, one_apply]; split_ifs <;> simp
  · have := norm_minor_le_minorSup a n fun _ => Fin.last n
    rwa [e, one_apply_eq, norm_one] at this
theorem arch_cmp {G A A' b κ κ' : Matrix (Fin m) (Fin m) R} {B : ℝ} (hm : 1 ≤ m) (hB : 1 ≤ B) (e : G * A = b * κ) (eA : A * A' = 1)
    (eκ : κ * κ' = 1) (hA : ∀ i j, ‖A i j‖ ≤ B) (hA' : ∀ i j, ‖A' i j‖ ≤ B) (hκ : ∀ i j, ‖κ i j‖ ≤ 1)
    (hκ' : ∀ i j, ‖κ' i j‖ ≤ 1) (hb : b.IsUpperTriangular) (k : ℕ) :
    PP (fun i => ‖b i i‖) k ≤ ((m : ℝ) ^ (2 * m) * m.factorial * B ^ m) * rh G k ∧
      rh G k ≤ ((m : ℝ) ^ (2 * m) * m.factorial * B ^ m) * PP (fun i => ‖b i i‖) k := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have f1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
  have tri : ∀ a, rh (b * a) k = PP (fun i => ‖b i i‖) k * rh a k := fun a =>
    minorSup_triangular_mul b a k fun i j _ hij => hb hij
  have P0 : 0 ≤ PP (fun i => ‖b i i‖) k := Finset.prod_nonneg fun i _ => norm_nonneg _
  have G0 := minorSup_nonneg G k
  have κ0 := minorSup_nonneg κ k
  have pw : ∀ x : ℝ, 1 ≤ x → x ^ (m - k) ≤ x ^ m := fun x hx => pow_le_pow_right₀ hx (by omega)
  have u1 : rh κ k ≤ m.factorial := by simpa using rh_le_factorial_mul_pow κ le_rfl hκ k
  have u2 : 1 ≤ (m : ℝ) ^ m * rh κ k := by
    have a := minorSup_mul_le κ zero_le_one hκ' k
    rw [eκ, one_pow, mul_one] at a
    exact (MinorSupNorm.one_le_minorNorm_one k).trans (a.trans (mul_le_mul_of_nonneg_right (pw _ m1) κ0))
  have u3 : rh (b * κ) k ≤ (m : ℝ) ^ m * rh G k * B ^ m := by
    rw [← e]
    refine (minorSup_mul_le G (zero_le_one.trans hB) hA k).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pw _ m1) G0) (pw _ hB) (by positivity) (mul_nonneg (by positivity) G0)
  have u4 : rh G k ≤ (m : ℝ) ^ m * rh (b * κ) k * B ^ m := by
    have a := minorSup_mul_le (b * κ) (zero_le_one.trans hB) hA' k
    rw [← e, Matrix.mul_assoc, eA, Matrix.mul_one, e] at a
    refine a.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pw _ m1) (minorSup_nonneg _ _)) (pw _ hB) (by positivity) (mul_nonneg (by positivity) (minorSup_nonneg _ _))
  rw [tri] at u3 u4
  have b0 : (0 : ℝ) < B ^ m := by positivity
  have m0 : (0 : ℝ) < (m : ℝ) ^ m := pow_pos (by linarith) _
  have sq : (m : ℝ) ^ (2 * m) = (m : ℝ) ^ m * (m : ℝ) ^ m := by rw [two_mul, pow_add]
  constructor
  · calc PP (fun i => ‖b i i‖) k ≤ PP (fun i => ‖b i i‖) k * ((m : ℝ) ^ m * rh κ k) := le_mul_of_one_le_right P0 u2
      _ = (m : ℝ) ^ m * (PP (fun i => ‖b i i‖) k * rh κ k) := by ring
      _ ≤ (m : ℝ) ^ m * ((m : ℝ) ^ m * rh G k * B ^ m) := mul_le_mul_of_nonneg_left u3 m0.le
      _ = ((m : ℝ) ^ (2 * m) * 1 * B ^ m) * rh G k := by rw [sq]; ring
      _ ≤ _ := by gcongr
  · calc rh G k ≤ (m : ℝ) ^ m * (PP (fun i => ‖b i i‖) k * rh κ k) * B ^ m := u4
      _ ≤ (m : ℝ) ^ m * (PP (fun i => ‖b i i‖) k * m.factorial) * B ^ m := by gcongr
      _ = ((m : ℝ) ^ m * 1 * m.factorial * B ^ m) * PP (fun i => ‖b i i‖) k := by ring
      _ ≤ _ := by
        have : (m : ℝ) ^ m * 1 ≤ (m : ℝ) ^ (2 * m) := by
          rw [mul_one]; exact pow_le_pow_right₀ m1 (by omega)
        gcongr
theorem fin_cmp [IsUltrametricDist R] {G A A' b κ κ' : Matrix (Fin m) (Fin m) R} {B : ℝ} (hB : 1 ≤ B) (e : G * A = b * κ) (eA : A * A' = 1)
    (eκ : κ * κ' = 1) (hA : ∀ i j, ‖A i j‖ ≤ B) (hA' : ∀ i j, ‖A' i j‖ ≤ B) (hκ : ∀ i j, ‖κ i j‖ ≤ 1)
    (hκ' : ∀ i j, ‖κ' i j‖ ≤ 1) (hb : b.IsUpperTriangular) (k : ℕ) :
    PP (fun i => ‖b i i‖) k ≤ rh G k * B ^ m ∧ rh G k ≤ PP (fun i => ‖b i i‖) k * B ^ m := by
  have P0 : 0 ≤ PP (fun i => ‖b i i‖) k := Finset.prod_nonneg fun i _ => norm_nonneg _
  have tri : rh (b * κ) k = PP (fun i => ‖b i i‖) k := by
    rw [minorSup_triangular_mul b κ k fun i j _ hij => hb hij]
    have a := minorSup_mul_integral_unit (1 : Matrix (Fin m) (Fin m) R) eκ hκ hκ' k
    rw [Matrix.one_mul, MinorSupNorm.minorNorm_one] at a
    have : (∏ i : {i : Fin m // k ≤ i.1}, ‖b i.1 i.1‖) = PP (fun i => ‖b i i‖) k := rfl
    rw [a, mul_one, this]
  have pw : B ^ (m - k) ≤ B ^ m := pow_le_pow_right₀ hB (by omega)
  have G0 := minorSup_nonneg G k
  constructor
  · rw [← tri, ← e]
    exact (minorSup_mul_le_of_ultrametric G (zero_le_one.trans hB) hA k).trans (mul_le_mul_of_nonneg_left pw G0)
  · have a := minorSup_mul_le_of_ultrametric (b * κ) (zero_le_one.trans hB) hA' k
    rw [← e, Matrix.mul_assoc, eA, Matrix.mul_one, e, tri] at a
    exact a.trans (mul_le_mul_of_nonneg_left pw P0)
end loc
end UnitaryConverseTheorem.Cp.C4
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.C4
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem one_le_finset_prod_real {α : Type} {s : Finset α} {f : α → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i
theorem le_univ_prod_of_one_le {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ i, 1 ≤ f i) (i : α) : f i ≤ ∏ i, f i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by linarith [h i]) (one_le_finset_prod_real h)
def RootRatioProduct (τ : ι → Fin (n + 1) → ℝ) : ℝ := ∏ w, ∏ i : Fin n, (1 + τ w i.castSucc / τ w i.succ)
section
variable {τ : ι → Fin (n + 1) → ℝ} (τ0 : ∀ w i, 0 < τ w i)
include τ0
theorem fac_one (w) (i : Fin n) : 1 ≤ 1 + τ w i.castSucc / τ w i.succ :=
  le_add_of_nonneg_right (div_nonneg (τ0 _ _).le (τ0 _ _).le)
theorem one_le_rootRatioProduct : 1 ≤ RootRatioProduct τ := one_le_finset_prod_real fun w => one_le_finset_prod_real fun i => fac_one τ0 w i
theorem fac_le (w) (i : Fin n) : 1 + τ w i.castSucc / τ w i.succ ≤ RootRatioProduct τ :=
  (le_univ_prod_of_one_le (f := fun i : Fin n => 1 + τ w i.castSucc / τ w i.succ) (fac_one τ0 w) i).trans
    (le_univ_prod_of_one_le (f := fun w => ∏ i : Fin n, (1 + τ w i.castSucc / τ w i.succ)) (fun w => one_le_finset_prod_real (fac_one τ0 w)) w)
theorem tau_le {β : ℝ} (hβ : 1 ≤ β) (w) (hl : τ w (Fin.last n) ≤ β) (j) : τ w j ≤ RootRatioProduct τ ^ n * β := by
  have q1 := one_le_rootRatioProduct τ0
  have q0 : 0 < RootRatioProduct τ := by linarith
  have c := chain (τ := τ w) (l := (RootRatioProduct τ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ q1) (τ0 w) (fun i => by
    have a := fac_le τ0 w i
    have b : τ w i.castSucc / τ w i.succ ≤ RootRatioProduct τ := by linarith
    rw [div_le_iff₀ (τ0 _ _)] at b
    rw [inv_mul_le_iff₀ q0]; exact b) j
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at c
  exact c.trans (mul_le_mul_of_nonneg_left hl (by positivity))
end
def e0 (n : ℕ) : ℕ := (n + 1) ^ 2 + 1
theorem rho_le {τ : ι → Fin (n + 1) → ℝ} (τ0 : ∀ w i, 0 < τ w i) {ρ : ℕ → ι → ℝ} {β : ℝ} (hβ : 1 ≤ β)
    (H1 : ∀ k w, PP (τ w) k ≤ β * ρ k w ∧ ρ k w ≤ β * PP (τ w) k) (H2 : ∀ w, ρ n w = 1) (k w) :
    ρ k w ≤ (RootRatioProduct τ * β) ^ e0 n := by
  have q1 := one_le_rootRatioProduct τ0
  have hl : τ w (Fin.last n) ≤ β := by
    have a := (H1 n w).1
    rw [H2, mul_one, tailProd_eq_mul_succ _ (show n < n + 1 by omega), tailProd_eq_one_of_le _ (show n + 1 ≤ n + 1 from le_rfl), mul_one] at a
    exact a
  have X1 : 1 ≤ RootRatioProduct τ ^ n * β := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) hβ
  have P := tailProd_le_pow (fun i => (τ0 w i).le) (tau_le τ0 hβ w hl) X1 k
  have Qb : 1 ≤ RootRatioProduct τ * β := one_le_mul_of_one_le_of_one_le q1 hβ
  have a1 : RootRatioProduct τ ^ n * β ≤ (RootRatioProduct τ * β) ^ (n + 1) := by
    rw [mul_pow, pow_succ]
    have : β ≤ β ^ n * β := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hβ)
    have b : RootRatioProduct τ ^ n * 1 ≤ RootRatioProduct τ ^ n * RootRatioProduct τ := mul_le_mul_of_nonneg_left q1 (by positivity)
    calc RootRatioProduct τ ^ n * β ≤ (RootRatioProduct τ ^ n * RootRatioProduct τ) * (β ^ n * β) := by
          rw [mul_one] at b; exact mul_le_mul b this (by linarith) (by positivity)
      _ = _ := by ring
  calc ρ k w ≤ β * PP (τ w) k := (H1 k w).2
    _ ≤ (RootRatioProduct τ * β) * ((RootRatioProduct τ * β) ^ (n + 1)) ^ (n + 1) := by
      refine mul_le_mul (le_mul_of_one_le_left (by linarith) q1) (P.trans (pow_le_pow_left₀ (by linarith) a1 _))
        (Finset.prod_nonneg fun i _ => (τ0 w i).le) (by linarith)
    _ = (RootRatioProduct τ * β) ^ ((n + 1) * (n + 1) + 1) := by rw [← pow_mul, ← pow_succ']
    _ = _ := by rw [e0]; ring_nf
theorem low_one {ν : ι → ℝ} {d : ι → ℕ} {Y c : ℝ} (hY : 1 ≤ Y) (hd : ∀ w, 1 ≤ d w ∧ d w ≤ 2) (ν0 : ∀ w, 0 < ν w)
    (νY : ∀ w, ν w ≤ Y) (c0 : 0 < c) (c1 : c ≤ 1) (hc : c ≤ ∏ w, ν w ^ d w) (w) :
    c / Y ^ (2 * Fintype.card ι) ≤ ν w := by
  classical
  have Y0 : 0 < Y := by linarith
  have fac : ∀ w, ν w ^ d w ≤ Y ^ 2 := fun w => (pow_le_pow_left₀ (ν0 w).le (νY w) _).trans (pow_le_pow_right₀ hY (hd w).2)
  have e := Finset.mul_prod_erase Finset.univ (fun w => ν w ^ d w) (Finset.mem_univ w)
  have p : ∏ x ∈ Finset.univ.erase w, ν x ^ d x ≤ (Y ^ 2) ^ Fintype.card ι := by
    calc _ ≤ ∏ x ∈ Finset.univ.erase w, Y ^ 2 := Finset.prod_le_prod₀ (fun x _ => by have := ν0 x; positivity) fun x _ => fac x
      _ = (Y ^ 2) ^ (Finset.univ.erase w).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hY) (Finset.card_le_card (Finset.subset_univ _))
  rw [← pow_mul] at p
  have a : c ≤ ν w ^ d w * Y ^ (2 * Fintype.card ι) := by
    rw [← e] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left p (by have := ν0 w; positivity))
  have b : c / Y ^ (2 * Fintype.card ι) ≤ ν w ^ d w := (div_le_iff₀ (by positivity)).2 a
  have hc1 : c / Y ^ (2 * Fintype.card ι) ≤ 1 := (div_le_one (by positivity)).2 (c1.trans (one_le_pow₀ hY))
  rcases le_total 1 (ν w) with h | h
  · linarith
  · exact b.trans (by
      calc ν w ^ d w ≤ ν w ^ 1 := pow_le_pow_of_le_one (ν0 w).le h (hd w).1
        _ = ν w := pow_one _)
theorem heart (d : ι → ℕ) (hd : ∀ w, 1 ≤ d w ∧ d w ≤ 2) {τ : ι → Fin (n + 1) → ℝ} (τ0 : ∀ w i, 0 < τ w i)
    {φ : Fin (n + 1) → ℝ} (φ0 : ∀ i, 0 < φ i) {ρ ν : ℕ → ι → ℝ} {β cE : ℝ} (hβ : 1 ≤ β) (c0 : 0 < cE) (c1 : cE ≤ 1)
    (H1 : ∀ k w, PP (τ w) k ≤ β * ρ k w ∧ ρ k w ≤ β * PP (τ w) k) (H2 : ∀ w, ρ n w = 1)
    (N0 : ∀ k w, 0 < ν k w) (N1 : ∀ k w, ν k w ≤ ρ k w) (F1 : ∀ k, cE * PP φ k ≤ 1)
    (F2 : ∀ k, cE ≤ PP φ k * ∏ w, ν k w ^ d w) {Wn C : ℝ} {A M : ℕ} (W0 : 0 ≤ Wn)
    (hW : Wn * (∏ w, ∏ i : Fin n, (τ w i.castSucc / τ w i.succ) ^ A * (1 + τ w i.castSucc / τ w i.succ) ^ M) *
      (∏ i : Fin n, φ i.castSucc / φ i.succ) ^ A ≤ C) :
    Wn * RootRatioProduct τ ^ M * (cE ^ 4 / (β ^ 4 * ((RootRatioProduct τ * β) ^ e0 n) ^ (2 + 4 * Fintype.card ι))) ^ (A * n * (Fintype.card ι + 1)) ≤ C := by
  have q1 := one_le_rootRatioProduct τ0
  have β0 : 0 < β := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (RootRatioProduct τ * β) ^ e0 n := ⟨_, rfl⟩
  rw [← hYd]
  have hY : 1 ≤ Y := hYd ▸ one_le_pow₀ (one_le_mul_of_one_le_of_one_le q1 hβ)
  have Y0 : 0 < Y := by linarith
  have ρY : ∀ k w, ρ k w ≤ Y := fun k w => hYd ▸ rho_le τ0 hβ H1 H2 k w
  have F0 : ∀ k, 0 < PP φ k := PP_pos_of_forall_pos φ0
  have P0 : ∀ w k, 0 < PP (τ w) k := fun w => PP_pos_of_forall_pos (τ0 w)
  have Nn : ∀ k, 0 ≤ ∏ w, ν k w ^ d w := fun k => Finset.prod_nonneg fun w _ => pow_nonneg (N0 k w).le _
  have c2 : ∀ k, cE ^ 2 ≤ ∏ w, ν k w ^ d w := fun k => by
    have a := mul_le_mul_of_nonneg_left (F2 k) c0.le
    have b := mul_le_mul_of_nonneg_right (F1 k) (Nn k)
    nlinarith
  have cs1 : cE ^ 2 ≤ 1 := pow_le_one₀ c0.le c1
  have c3 : ∀ k w, cE ^ 2 / Y ^ (2 * r) ≤ ρ k w := fun k w => by
    rw [hr]
    exact (low_one hY hd (N0 k) (fun w => (N1 k w).trans (ρY k w)) (by positivity) cs1 (c2 k) w).trans (N1 k w)
  have Nup : ∀ k, ∏ w, ν k w ^ d w ≤ Y ^ (2 * r) := fun k => by
    calc ∏ w, ν k w ^ d w ≤ ∏ _w : ι, Y ^ 2 := Finset.prod_le_prod₀ (fun w _ => pow_nonneg (N0 k w).le _) fun w _ =>
          (pow_le_pow_left₀ (N0 k w).le ((N1 k w).trans (ρY k w)) _).trans (pow_le_pow_right₀ hY (hd w).2)
      _ = Y ^ (2 * r) := by rw [Finset.prod_const, Finset.card_univ, ← hr, ← pow_mul]
  have Fl : ∀ k, cE / Y ^ (2 * r) ≤ PP φ k := fun k =>
    (div_le_iff₀ (by positivity)).2 ((F2 k).trans (mul_le_mul_of_nonneg_left (Nup k) (F0 k).le))
  have Fu : ∀ k, PP φ k ≤ 1 / cE := fun k => (le_div_iff₀ c0).2 (by linarith [F1 k])
  have Pl : ∀ w k, cE ^ 2 / Y ^ (2 * r) / β ≤ PP (τ w) k := fun w k =>
    (div_le_iff₀ β0).2 (by have := (c3 k w).trans (H1 k w).2; linarith)
  have Pu : ∀ w k, PP (τ w) k ≤ β * Y := fun w k =>
    (H1 k w).1.trans (mul_le_mul_of_nonneg_left (ρY k w) β0.le)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = cE ^ 4 / (β ^ 4 * Y ^ (2 + 4 * r)) := ⟨_, rfl⟩
  rw [← hε]
  have ε0 : 0 < ε := hε ▸ by positivity
  have ar1 : ∀ w (i : Fin n), ε ≤ τ w i.castSucc / τ w i.succ := fun w i => by
    have := quot_ge (τ0 w) (by positivity) (fun k => Pl w k) (fun k => Pu w k) i
    refine le_trans (le_of_eq ?_) this
    rw [hε]; field_simp; ring
  have fr1 : ∀ i : Fin n, ε ≤ φ i.castSucc / φ i.succ := fun i => by
    have := quot_ge φ0 (by positivity) Fl Fu i
    refine le_trans ?_ this
    have e : (cE / Y ^ (2 * r)) ^ 2 / (1 / cE) ^ 2 = cE ^ 4 / Y ^ (4 * r) := by
      field_simp; ring
    rw [e, hε]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc Y ^ (4 * r) = 1 * Y ^ (4 * r) := (one_mul _).symm
      _ ≤ β ^ 4 * Y ^ (2 + 4 * r) := mul_le_mul (one_le_pow₀ hβ) (pow_le_pow_right₀ hY (by omega)) (by positivity) (by positivity)
  have X1 : (∏ w, ∏ i : Fin n, (τ w i.castSucc / τ w i.succ) ^ A * (1 + τ w i.castSucc / τ w i.succ) ^ M) =
      (∏ w, ∏ i : Fin n, (τ w i.castSucc / τ w i.succ) ^ A) * RootRatioProduct τ ^ M := by
    simp only [Finset.prod_mul_distrib, RootRatioProduct, Finset.prod_pow]
  have X2 : ε ^ (A * n * r) ≤ ∏ w, ∏ i : Fin n, (τ w i.castSucc / τ w i.succ) ^ A := by
    calc ε ^ (A * n * r) = ∏ _w : ι, ∏ _i : Fin n, ε ^ A := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hr, ← pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀ (fun w _ => Finset.prod_nonneg fun i _ => by positivity) fun w _ =>
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => pow_le_pow_left₀ ε0.le (ar1 w i) _
  have X3 : ε ^ (A * n) ≤ (∏ i : Fin n, φ i.castSucc / φ i.succ) ^ A := by
    have : ε ^ n ≤ ∏ i : Fin n, φ i.castSucc / φ i.succ := by
      calc ε ^ n = ∏ _i : Fin n, ε := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => ε0.le) fun i _ => fr1 i
    calc ε ^ (A * n) = (ε ^ n) ^ A := by rw [← pow_mul, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) this _
  rw [X1] at hW
  have Q0 : 0 ≤ RootRatioProduct τ ^ M := by positivity
  refine le_trans ?_ hW
  have e : ε ^ (A * n * (r + 1)) = ε ^ (A * n * r) * ε ^ (A * n) := by rw [← pow_add]; congr 1
  rw [e]
  calc Wn * RootRatioProduct τ ^ M * (ε ^ (A * n * r) * ε ^ (A * n)) = Wn * (ε ^ (A * n * r) * RootRatioProduct τ ^ M) * ε ^ (A * n) := by ring
    _ ≤ Wn * ((∏ w, ∏ i : Fin n, (τ w i.castSucc / τ w i.succ) ^ A) * RootRatioProduct τ ^ M) * (∏ i : Fin n, φ i.castSucc / φ i.succ) ^ A := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right X2 Q0) W0) X3 (by positivity) ?_
      exact mul_nonneg W0 (mul_nonneg (Finset.prod_nonneg fun w _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg (div_nonneg (τ0 _ _).le (τ0 _ _).le) _) Q0)
theorem fin_num {τ : Fin (n + 1) → ℝ} {ρ : ℕ → ℝ} {δ l : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (l0 : 0 < l) (l1 : l ≤ 1)
    (τ0 : ∀ i, 0 < τ i) (ρ0 : ∀ k, 0 ≤ ρ k) (H : ∀ k, PP τ k ≤ ρ k * δ⁻¹ ^ (n + 1) ∧ ρ k ≤ PP τ k * δ⁻¹ ^ (n + 1))
    (Hn : ρ n = 1) (hs : ∀ i : Fin n, l * τ i.castSucc ≤ τ i.succ) (k : ℕ) :
    δ ^ (n + 1) * (l ^ n * δ ^ (n + 1)) ^ (n + 1) * PP τ k ≤ 1 ∧ δ ^ (n + 1) * (l ^ n * δ ^ (n + 1)) ^ (n + 1) * ρ k ≤ 1 ∧
      δ ^ (n + 1) * (l ^ n * δ ^ (n + 1)) ^ (n + 1) * ρ k ≤ PP τ k := by
  obtain ⟨c, hc⟩ : ∃ c, c = l ^ n * δ ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = δ ^ (n + 1) := ⟨_, rfl⟩
  rw [← hc, ← hD]
  have D0 : 0 < D := hD ▸ by positivity
  have D1 : D ≤ 1 := hD ▸ pow_le_one₀ δ0.le δ1
  have c0 : 0 < c := hc ▸ by positivity
  have c1 : c ≤ 1 := hc ▸ mul_le_one₀ (pow_le_one₀ l0.le l1) (by positivity) (pow_le_one₀ δ0.le δ1)
  have Di : δ⁻¹ ^ (n + 1) = D⁻¹ := by rw [inv_pow, hD]
  simp only [Di] at H
  have hl : τ (Fin.last n) * D ≤ 1 := by
    have a := (H n).1
    rw [Hn, one_mul, tailProd_eq_mul_succ _ (show n < n + 1 by omega), tailProd_eq_one_of_le _ (show n + 1 ≤ n + 1 from le_rfl), mul_one] at a
    have a' : τ (Fin.last n) ≤ D⁻¹ := a
    calc τ (Fin.last n) * D ≤ D⁻¹ * D := mul_le_mul_of_nonneg_right a' D0.le
      _ = 1 := inv_mul_cancel₀ D0.ne'
  have tj : ∀ j, τ j ≤ c⁻¹ := fun j => by
    have a := chain l0 l1 τ0 hs j
    rw [le_inv_comm₀ (τ0 j) c0, ← one_div, le_div_iff₀ (τ0 j), hc]
    nlinarith [mul_le_mul_of_nonneg_right a D0.le]
  have P := tailProd_le_pow (fun i => (τ0 i).le) tj ((one_le_inv₀ c0).2 c1) k
  have P0 := PP_pos_of_forall_pos τ0 k
  have cP : c ^ (n + 1) * PP τ k ≤ 1 := by
    rw [inv_pow] at P
    have p : 0 < c ^ (n + 1) := by positivity
    calc c ^ (n + 1) * PP τ k ≤ c ^ (n + 1) * (c ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_left P p.le
      _ = 1 := mul_inv_cancel₀ p.ne'
  have c2 : 0 < c ^ (n + 1) := by positivity
  have c3 : c ^ (n + 1) ≤ 1 := pow_le_one₀ c0.le c1
  have dr : D * ρ k ≤ PP τ k := by
    have a := (H k).2
    calc D * ρ k ≤ D * (PP τ k * D⁻¹) := mul_le_mul_of_nonneg_left a D0.le
      _ = PP τ k := by field_simp
  have r0 := ρ0 k
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left cP D0.le]
  · calc D * c ^ (n + 1) * ρ k = c ^ (n + 1) * (D * ρ k) := by ring
      _ ≤ c ^ (n + 1) * PP τ k := mul_le_mul_of_nonneg_left dr c2.le
      _ ≤ 1 := cP
  · calc D * c ^ (n + 1) * ρ k ≤ D * 1 * ρ k := by gcongr
      _ = D * ρ k := by ring
      _ ≤ _ := dr
def e1 (n r A : ℕ) : ℕ := e0 n * (2 + 4 * r) * (A * n * (r + 1)) + 4 * (A * n * (r + 1))
theorem final {Q β cE Wn C : ℝ} {r A e2 : ℕ} (hQ : 1 ≤ Q) (hβ : 1 ≤ β) (c0 : 0 < cE) (W0 : 0 ≤ Wn) (C0 : 0 ≤ C)
    (h : Wn * Q ^ (e1 n r A + e2) * (cE ^ 4 / (β ^ 4 * ((Q * β) ^ e0 n) ^ (2 + 4 * r))) ^ (A * n * (r + 1)) ≤ C) :
    Wn * (Q * β) ^ e2 ≤ C * (cE ^ 4)⁻¹ ^ (A * n * (r + 1)) * β ^ (e1 n r A + e2) := by
  obtain ⟨e, he⟩ : ∃ e, e = A * n * (r + 1) := ⟨_, rfl⟩
  rw [← he] at h ⊢
  have β0 : 0 < β := by linarith
  have Q0 : 0 < Q := by linarith
  have Qb : 1 ≤ Q * β := one_le_mul_of_one_le_of_one_le hQ hβ
  have e1e : e1 n r A = (4 + e0 n * (2 + 4 * r)) * e := by rw [e1, he]; ring
  rw [div_pow] at h
  obtain ⟨T, hT⟩ : ∃ T, T = (cE ^ 4) ^ e := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (β ^ 4 * ((Q * β) ^ e0 n) ^ (2 + 4 * r)) ^ e := ⟨_, rfl⟩
  rw [← hT, ← hS] at h
  have T0 : 0 < T := hT ▸ by positivity
  have S0 : 0 < S := hS ▸ by positivity
  have hSle : S ≤ Q ^ e1 n r A * β ^ e1 n r A := by
    rw [← mul_pow, e1e, hS, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have a1 : β ^ 4 ≤ (Q * β) ^ 4 := pow_le_pow_left₀ β0.le (le_mul_of_one_le_left β0.le hQ) 4
    rw [pow_add (Q * β) 4, pow_mul (Q * β) (e0 n)]
    exact mul_le_mul_of_nonneg_right a1 (by positivity)
  have a : Wn * Q ^ (e1 n r A + e2) * T ≤ C * S := by
    rw [← mul_div_assoc, div_le_iff₀ S0] at h; exact h
  have b := a.trans (mul_le_mul_of_nonneg_left hSle C0)
  have c : Wn * Q ^ e2 * T ≤ C * β ^ e1 n r A := by
    have p : 0 < Q ^ e1 n r A := by positivity
    refine le_of_mul_le_mul_left ?_ p
    calc Q ^ e1 n r A * (Wn * Q ^ e2 * T) = Wn * Q ^ (e1 n r A + e2) * T := by rw [pow_add]; ring
      _ ≤ _ := b
      _ = _ := by ring
  rw [inv_pow, ← hT, pow_add, mul_pow]
  calc Wn * (Q ^ e2 * β ^ e2) = (Wn * Q ^ e2 * T) * (T⁻¹ * β ^ e2) := by field_simp
    _ ≤ (C * β ^ e1 n r A) * (T⁻¹ * β ^ e2) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by ring
end UnitaryConverseTheorem.Cp.C4
end
end

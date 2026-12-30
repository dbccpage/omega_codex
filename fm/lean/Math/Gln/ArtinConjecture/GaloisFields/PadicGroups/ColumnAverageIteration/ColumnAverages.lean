import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.LatticeGrowth
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5y_x1iter3
open ArtinGalois.EllipticWhittakerLocal

def ColumnTranslateMatrix {K : Type} [Field K] (n r i : ℕ) (zs : ℕ → Fin r → K) : Matrix (Fin n) (Fin n) K := of fun a b =>
  if h : a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i then zs (b.val - r - 1) ⟨a.val, h.1⟩ else 0

theorem Zm_mul_self_eq_zero {K : Type} [Field K] (n r i : ℕ) (zs : ℕ → Fin r → K) : ColumnTranslateMatrix n r i zs * ColumnTranslateMatrix n r i zs = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [ColumnTranslateMatrix, Matrix.of_apply]
  by_cases h1 : a.val < r ∧ r + 1 ≤ l.val ∧ l.val < r + 1 + i
  · rw [dif_neg (by omega : ¬ (l.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i)), mul_zero]
  · rw [dif_neg h1, zero_mul]


theorem Zm_zero_eq_zero {K : Type} [Field K] (n r : ℕ) (zs : ℕ → Fin r → K) : ColumnTranslateMatrix n r 0 zs = 0 := by
  ext a b
  simp only [ColumnTranslateMatrix, Matrix.of_apply, Matrix.zero_apply]
  rw [dif_neg (by omega)]

def ColumnTranslateSubOne {K : Type} [Field K] (n r c : ℕ) (z : Fin r → K) : Matrix (Fin n) (Fin n) K := of fun a b =>
  if h : b.val = c ∧ a.val < r then z ⟨a.val, h.2⟩ else 0

theorem columnTranslateSubOne_mul_eq_zero {K : Type} [Field K] (n r i : ℕ) (z : Fin r → K) (zs : ℕ → Fin r → K) :
    ColumnTranslateSubOne n r (r + 1 + i) z * ColumnTranslateMatrix n r i zs = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  simp only [ColumnTranslateMatrix, ColumnTranslateSubOne, Matrix.of_apply]
  by_cases h1 : l.val = r + 1 + i ∧ a.val < r
  · rw [dif_neg (by omega : ¬ (l.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i)), mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem Zm_add_Em_eq_Zm_succ {K : Type} [Field K] (n r i : ℕ) (zs : ℕ → Fin r → K) :
    ColumnTranslateMatrix n r i zs + ColumnTranslateSubOne n r (r + 1 + i) (zs i) = ColumnTranslateMatrix n r (i + 1) zs := by
  ext a b
  simp only [ColumnTranslateMatrix, ColumnTranslateSubOne, Matrix.add_apply, Matrix.of_apply]
  by_cases hb : b.val = r + 1 + i
  · by_cases ha : a.val < r
    · have c1 : b.val = r + 1 + i ∧ a.val < r := ⟨hb, ha⟩
      have c2 : ¬ (a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i) := by omega
      have c3 : a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + (i + 1) := ⟨ha, by omega, by omega⟩
      have : b.val - r - 1 = i := by omega
      rw [dif_pos c1, dif_neg c2, dif_pos c3, zero_add]
      simp only [this]
    · have c1 : ¬ (b.val = r + 1 + i ∧ a.val < r) := by omega
      have c2 : ¬ (a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i) := by omega
      have c3 : ¬ (a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + (i + 1)) := by omega
      rw [dif_neg c1, dif_neg c2, dif_neg c3, add_zero]
  · have c1 : ¬ (b.val = r + 1 + i ∧ a.val < r) := by omega
    rw [dif_neg c1, add_zero]
    by_cases h : a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + i
    · have c3 : a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + (i + 1) := ⟨h.1, h.2.1, by omega⟩
      rw [dif_pos h, dif_pos c3]
    · have c3 : ¬ (a.val < r ∧ r + 1 ≤ b.val ∧ b.val < r + 1 + (i + 1)) := by omega
      rw [dif_neg h, dif_neg c3]

theorem mul_bound {K : Type} [NormedField K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) {α β : ℝ}
    (hA : ∀ a b, ‖A a b‖ ≤ α) (hB : ∀ a b, ‖B a b‖ ≤ β) (_hβ : 0 ≤ β) (a b : Fin n) :
    ‖(A * B) a b‖ ≤ n * (α * β) := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, A a l * B l b‖ ≤ ∑ l, ‖A a l * B l b‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, α * β := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]; exact mul_le_mul (hA a l) (hB l b) (norm_nonneg _) ((norm_nonneg _).trans (hA a l))
    _ = n * (α * β) := by simp

theorem conj_bound {K : Type} [NormedField K] {n : ℕ} (Z Y : Matrix (Fin n) (Fin n) K) (hZZ : Z * Z = 0) {δ ζ : ℝ}
    (hY : ∀ a b, ‖Y a b‖ ≤ δ) (hZ : ∀ a b, ‖Z a b‖ ≤ ζ) (hζ : 1 ≤ ζ) (a b : Fin n) :
    ‖((1 - Z) * (1 + Y) * (1 + Z) - 1) a b‖ ≤ 4 * (n * ζ) ^ 2 * δ := by
  have e : (1 - Z) * (1 + Y) * (1 + Z) - 1 = Y - Z * Y + Y * Z - Z * Y * Z - Z * Z := by noncomm_ring
  rw [e, hZZ, sub_zero]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hY a b)
  have hn : (1 : ℝ) ≤ n := by
    have := a.pos; exact_mod_cast this
  have h1 := mul_bound Z Y hZ hY hδ
  have h2 := mul_bound Y Z hY hZ (by linarith)
  have h3 := mul_bound (Z * Y) Z h1 hZ (by linarith) a b
  simp only [Matrix.sub_apply, Matrix.add_apply]
  have ht : 1 ≤ (n : ℝ) * ζ := by nlinarith
  calc ‖Y a b - (Z * Y) a b + (Y * Z) a b - (Z * Y * Z) a b‖
      ≤ ‖Y a b‖ + ‖(Z * Y) a b‖ + ‖(Y * Z) a b‖ + ‖(Z * Y * Z) a b‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ δ + n * (ζ * δ) + n * (δ * ζ) + n * (n * (ζ * δ) * ζ) := by
        gcongr
        · exact hY a b
        · exact h1 a b
        · exact h2 a b
    _ = δ * (1 + 2 * (n * ζ) + (n * ζ) ^ 2) := by ring
    _ ≤ δ * (4 * (n * ζ) ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hδ
    _ = 4 * (n * ζ) ^ 2 * δ := by ring

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)


def ColumnTranslateProduct (n r : ℕ) (zs : ℕ → Fin r → Q.x.K) : ℕ → Matrix (Fin n) (Fin n) Q.x.K
  | 0 => 1
  | i + 1 => Q.nUp n r (r + 1 + i) (zs i) * ColumnTranslateProduct n r zs i

theorem nUp_eq {n r c : ℕ} (hc : r ≤ c) (z : Fin r → Q.x.K) : Q.nUp n r c z = 1 + ColumnTranslateSubOne n r c z := by
  ext a b
  simp only [QL.nUp, ColumnTranslateSubOne, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl, dif_neg (by omega), add_zero]
  · rw [if_neg hab, if_neg hab, zero_add]

theorem Pm_congr_of_forall_lt (n r : ℕ) (i : ℕ) : ∀ zs zs' : ℕ → Fin r → Q.x.K, (∀ k < i, zs k = zs' k) →
    ColumnTranslateProduct Q n r zs i = ColumnTranslateProduct Q n r zs' i := by
  induction i with
  | zero => intro _ _ _; rfl
  | succ i ih =>
    intro zs zs' h
    simp only [ColumnTranslateProduct]
    rw [h i (by omega), ih zs zs' fun k hk => h k (by omega)]

theorem columnTranslateProduct_eq_one_add (n r : ℕ) (zs : ℕ → Fin r → Q.x.K) (i : ℕ) : ColumnTranslateProduct Q n r zs i = 1 + ColumnTranslateMatrix n r i zs := by
  induction i with
  | zero => rw [ColumnTranslateProduct, Zm_zero_eq_zero, add_zero]
  | succ i ih =>
    rw [ColumnTranslateProduct, ih, nUp_eq Q (by omega), add_mul, one_mul, mul_add, mul_one, columnTranslateSubOne_mul_eq_zero, add_zero, add_assoc, Zm_add_Em_eq_Zm_succ]

def Phi (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (i : ℕ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  (List.range i).foldl (fun Ψ k => Q.colInt n r (r + 1 + k) (lv k) Ψ) Φ

theorem Phi_zero (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Phi Q n r lv Φ 0 = Φ := rfl

theorem Phi_succ (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (i : ℕ) :
    Phi Q n r lv Φ (i + 1) = Q.colInt n r (r + 1 + i) (lv i) (Phi Q n r lv Φ i) := by
  simp only [Phi, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem natPhi_eq (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Q.natPhi n r lv Φ = Phi Q n r lv Φ (n - r - 1) := rfl

theorem inv_gen (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (i : ℕ) :
    ∀ g g' : Matrix (Fin n) (Fin n) Q.x.K,
    (∀ (s : Matrix (Fin n) (Fin n) Q.x.K) (zs : ℕ → Fin r → Q.x.K), (∀ k < i, ∀ c, ‖zs k c‖ ≤ (Q.x.q : ℝ) ^ (lv k)) →
      Φ (Q.act s (g * ColumnTranslateProduct Q n r zs i)) = Φ (Q.act s (g' * ColumnTranslateProduct Q n r zs i))) →
    ∀ s, Phi Q n r lv Φ i (Q.act s g) = Phi Q n r lv Φ i (Q.act s g') := by
  induction i with
  | zero =>
    intro g g' h s
    have := h s (fun _ _ => 0) (fun k hk => absurd hk (Nat.not_lt_zero k))
    simpa [Phi_zero, ColumnTranslateProduct] using this
  | succ i ih =>
    intro g g' h s
    rw [Phi_succ]
    unfold QL.colInt
    refine setIntegral_congr_fun (ArtinGaloisProofs.TestFunctionAverage.box_meas r _) fun z hz => ?_
    simp only [ArtinGaloisProofs.TestFunctionAverage.act_mul]
    refine ih _ _ (fun s' zs hzs => ?_) s
    have hu : ∀ k < i + 1, ∀ c, ‖Function.update zs i z k c‖ ≤ (Q.x.q : ℝ) ^ (lv k) := by
      intro k hk c
      rcases (by omega : k < i ∨ k = i) with hk' | rfl
      · rw [Function.update_of_ne (by omega)]; exact hzs k hk' c
      · rw [Function.update_self]; exact hz c
    have := h s' (Function.update zs i z) hu
    rw [ColumnTranslateProduct, Function.update_self, Pm_congr_of_forall_lt Q n r i (Function.update zs i z) zs
      (fun k hk => Function.update_of_ne (by omega) _ _)] at this
    simpa only [Matrix.mul_assoc] using this

theorem norm_Zm_apply_le (n r i : ℕ) (lv : ℕ → ℕ) (zs : ℕ → Fin r → Q.x.K) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hk : ∀ k < i, (Q.x.q : ℝ) ^ (lv k) ≤ ζ) (hzs : ∀ k < i, ∀ c, ‖zs k c‖ ≤ (Q.x.q : ℝ) ^ (lv k)) (a b : Fin n) :
    ‖ColumnTranslateMatrix n r i zs a b‖ ≤ ζ := by
  simp only [ColumnTranslateMatrix, Matrix.of_apply]
  split_ifs with h
  · exact (hzs _ (by omega) _).trans (hk _ (by omega))
  · simpa using hζ

theorem inv_small (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (lev : ℕ)
    (hΦ : ∀ (s g : Matrix (Fin n) (Fin n) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s)
    (i : ℕ) {ζ δ : ℝ} (hζ : 1 ≤ ζ) (hk : ∀ k < i, (Q.x.q : ℝ) ^ (lv k) ≤ ζ)
    (g : Matrix (Fin n) (Fin n) Q.x.K) (hg : ∀ a b, ‖(g - 1) a b‖ ≤ δ)
    (hδ : 4 * (n * ζ) ^ 2 * δ ≤ (Q.x.q : ℝ) ^ (-(lev : ℤ))) (s : Matrix (Fin n) (Fin n) Q.x.K) :
    Phi Q n r lv Φ i (Q.act s g) = Phi Q n r lv Φ i s := by
  have := inv_gen Q n r lv Φ i g 1 (fun s zs hzs => ?_) s
  · rwa [ArtinGaloisProofs.TestFunctionAverage.act_one] at this
  rw [columnTranslateProduct_eq_one_add, Matrix.one_mul]
  set Z := ColumnTranslateMatrix n r i zs
  have hZZ : Z * Z = 0 := Zm_mul_self_eq_zero n r i zs
  have e : g * (1 + Z) = (1 + Z) * ((1 - Z) * (1 + (g - 1)) * (1 + Z)) := by
    have : (1 + Z) * (1 - Z) = 1 := by rw [mul_sub, mul_one, add_mul, one_mul, hZZ, add_zero, add_sub_cancel_right]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.one_mul, add_sub_cancel]
  rw [e, ← ArtinGaloisProofs.TestFunctionAverage.act_mul]
  refine hΦ _ _ fun a b => ?_
  have hb := conj_bound Z (g - 1) hZZ hg (norm_Zm_apply_le Q n r i lv zs (by linarith) hk hzs) hζ a b
  rw [Matrix.sub_apply] at hb
  exact hb.trans hδ

end ArtinGaloisProofs.a5y_x1iter3

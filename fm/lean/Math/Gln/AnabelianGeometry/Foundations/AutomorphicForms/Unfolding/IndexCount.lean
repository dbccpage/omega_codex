import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.Part03
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem upperUnipotent_iff_sub_one {n : GL (Fin k) K} : Lo.Up n ↔ ∀ a b, b ≤ a → (n.val - 1) a b = 0 := by
  simp only [Lo.Up, Matrix.sub_apply, sub_eq_zero, Matrix.one_apply]

theorem local_unipotent_conj_pow_iff (π : Kˣ) (c : Fin k → ℤ) {n : GL (Fin k) K} : Lo.Up ((Lo.pw π c)⁻¹ * n * Lo.pw π c) ↔ Lo.Up n := by
  simp only [upperUnipotent_iff_sub_one, pw_inv_mul_mul_pw_sub_one_apply, mul_eq_zero, zpow_ne_zero _ π.ne_zero, or_false]

theorem entry_mem_of_mem_maximalCompact {V : P ka K} {n : GL (Fin k) K} (h : n ∈ Kx k V) (a b : Fin k) : n.val a b ∈ V.1 := by
  obtain ⟨m, rfl⟩ := h
  exact (m.val a b).2

theorem sub_one_entry_mem_of_mem_maximalCompact {V : P ka K} {n : GL (Fin k) K} (h : n ∈ Kx k V) (a b : Fin k) : (n.val - 1) a b ∈ V.1 :=
  sub_mem (entry_mem_of_mem_maximalCompact h a b) (entry_mem_of_mem_maximalCompact (one_mem _) a b)

theorem kn_zero_iff_forall_mem_kx {h : Fam ka K k} : IsInPrincipalCongruenceLevel 0 h ↔ ∀ V, h V ∈ Kx k V :=
  forall_congr' fun V => ⟨fun h => h.1, fun h => ⟨h, fun t _ a b => by
    simpa using (V.1.valuation_le_one_iff _).2 (sub_one_entry_mem_of_mem_maximalCompact h a b)⟩⟩

theorem mem_kx_iff_of_up {V : P ka K} {n : GL (Fin k) K} (hn : Lo.Up n) : n ∈ Kx k V ↔ ∀ a b, a < b → n.val a b ∈ V.1 := by
  refine ⟨fun h a b _ => entry_mem_of_mem_maximalCompact h a b, fun h => ?_⟩
  have h' : ∀ a b, n.val a b ∈ V.1 := fun a b => by
    rcases lt_or_ge a b with q | q
    · exact h a b q
    · rw [hn a b q]
      split_ifs
      exacts [one_mem _, zero_mem _]
  let M : Matrix (Fin k) (Fin k) V.1 := Matrix.of fun a b => ⟨_, h' a b⟩
  have : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · exact Finset.prod_eq_one fun a _ => Subtype.ext (by simpa [M] using hn a a le_rfl)
    · intro a b q
      exact Subtype.ext (by simpa [M, (show b < a from q).ne'] using hn a b (le_of_lt q))
  exact ⟨Matrix.GeneralLinearGroup.mk'' M (this ▸ isUnit_one), Units.ext rfl⟩

theorem conj_mem_maximalCompact_iff₃ {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) (j : ℕ) {n w : GL (Fin k) K} (hn : Lo.Up n)
    (hw : w = Lo.pw π fun i => if (i : ℕ) < j then 1 else 0) :
    w⁻¹ * n * w ∈ Kx k V ↔ n ∈ Kx k V ∧ ∀ a b : Fin k, (a : ℕ) < j → j ≤ b → V.1.valuation (n.val a b) < 1 := by
  have hv : ∀ x : K, x * (π : K)⁻¹ ∈ V.1 ↔ V.1.valuation x < 1 := fun x => by
    have := dv_iff_valuation_le_zpow (V := V) (π := π) (x := x) (n := 1)
    rw [Lo.IsDivisibleByUniformizerPow, zpow_one, zpow_one, div_eq_mul_inv] at this
    exact this.trans ⟨fun h => h.trans_lt hπ.1, hπ.2 x⟩
  have e : ∀ a b : Fin k, a < b → (w⁻¹ * n * w).val a b = n.val a b * if (a : ℕ) < j ∧ j ≤ b then (π : K)⁻¹ else 1 := fun a b q => by
    have := pw_inv_mul_mul_pw_sub_one_apply π (fun i => if (i : ℕ) < j then 1 else 0) n a b
    rw [← hw, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne q.ne, sub_zero, sub_zero] at this
    rw [this]
    have : (a : ℕ) < b := q
    split_ifs <;> first | omega | simp
  rw [mem_kx_iff_of_up hn, mem_kx_iff_of_up (hw ▸ (local_unipotent_conj_pow_iff π _).2 hn)]
  constructor
  · intro h
    have h2 : ∀ a b : Fin k, (a : ℕ) < j → j ≤ b → V.1.valuation (n.val a b) < 1 := fun a b p q => by
      have := h a b (p.trans_le q)
      rwa [e a b (p.trans_le q), if_pos ⟨p, q⟩, hv] at this
    refine ⟨fun a b q => ?_, h2⟩
    by_cases r : (a : ℕ) < j ∧ j ≤ b
    · exact (V.1.valuation_le_one_iff _).1 (h2 a b r.1 r.2).le
    · have := h a b q
      rwa [e a b q, if_neg r, mul_one] at this
  · rintro ⟨h, h2⟩ a b q
    rw [e a b q]
    split_ifs with r
    · exact (hv _).2 (h2 a b r.1 r.2)
    · rw [mul_one]; exact h a b q

abbrev UpperRightBlockIndex (k j : ℕ) := {p : Fin k × Fin k // (p.1 : ℕ) < j ∧ j ≤ p.2}

def UpperRightBlockMatrix (V : P ka K) (j : ℕ) (x : UpperRightBlockIndex k j → V.1) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun a b => if h : (a : ℕ) < j ∧ j ≤ b then (x ⟨(a, b), h⟩ : K) else 0

def UnipotentRadicalHom (V : P ka K) (k j : ℕ) : Multiplicative (UpperRightBlockIndex k j → V.1) →* GL (Fin k) K := MonoidHom.toHomUnits
  { toFun := fun x => 1 + UpperRightBlockMatrix V j x.toAdd
    map_one' := by
      ext a b
      simp [UpperRightBlockMatrix]
    map_mul' := fun x y => by
      have h1 : UpperRightBlockMatrix V j x.toAdd * UpperRightBlockMatrix V j y.toAdd = 0 := by
        ext a b
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [UpperRightBlockMatrix, Matrix.of_apply]
        split_ifs <;> first | omega | simp
      have h2 : UpperRightBlockMatrix V j (x * y).toAdd = UpperRightBlockMatrix V j x.toAdd + UpperRightBlockMatrix V j y.toAdd := by
        ext a b
        simp only [UpperRightBlockMatrix, Matrix.of_apply, Matrix.add_apply]
        split_ifs <;> simp
      rw [h2, add_mul, mul_add, mul_add, h1]
      simp only [one_mul, mul_one]
      abel }

theorem unipotentRadicalHom_val_apply (V : P ka K) (j : ℕ) (x : Multiplicative (UpperRightBlockIndex k j → V.1)) (a b : Fin k) :
    (UnipotentRadicalHom V k j x).val a b = (if a = b then 1 else 0) + if h : (a : ℕ) < j ∧ j ≤ b then (x.toAdd ⟨(a, b), h⟩ : K) else 0 := by
  rw [← Matrix.one_apply]; rfl

theorem unipotentRadicalHom_apply (V : P ka K) (j : ℕ) (x : Multiplicative (UpperRightBlockIndex k j → V.1)) (a b : Fin k) (h : (a : ℕ) < j ∧ j ≤ b) :
    (UnipotentRadicalHom V k j x).val a b = (x.toAdd ⟨(a, b), h⟩ : K) := by
  rw [unipotentRadicalHom_val_apply, dif_pos h, if_neg, zero_add]
  rintro rfl
  omega

theorem up_unipotentRadicalHom (V : P ka K) (j : ℕ) (x : Multiplicative (UpperRightBlockIndex k j → V.1)) : Lo.Up (UnipotentRadicalHom V k j x) := fun a b q => by
  have : (b : ℕ) ≤ a := q
  rw [unipotentRadicalHom_val_apply, dif_neg (by omega), add_zero]

theorem unipotentRadicalHom_mem_kx (V : P ka K) (j : ℕ) (x : Multiplicative (UpperRightBlockIndex k j → V.1)) : UnipotentRadicalHom V k j x ∈ Kx k V :=
  (mem_kx_iff_of_up (up_unipotentRadicalHom V j x)).2 fun a b q => by
    rw [unipotentRadicalHom_val_apply, if_neg q.ne, zero_add]
    split_ifs
    exacts [Subtype.prop _, zero_mem _]

theorem exists_unipotentRadicalHom_mul_block_eq_zero (V : P ka K) (j : ℕ) {n : GL (Fin k) K} (hi : Lo.Up n⁻¹) (hn : n ∈ Kx k V) :
    ∃ x, ∀ a b : Fin k, (a : ℕ) < j → j ≤ b → (UnipotentRadicalHom V k j x * n).val a b = 0 := by
  let Q : Matrix (Fin k) (Fin k) K := Matrix.of fun a b => if (b : ℕ) < j then n.val a b else 0
  have hQ : ∀ a b, (Q * n⁻¹.val) a b ∈ V.1 := fun a b => by
    rw [Matrix.mul_apply]
    refine sum_mem fun c _ => mul_mem ?_ (entry_mem_of_mem_maximalCompact (inv_mem hn) _ _)
    simp only [Q, Matrix.of_apply]
    split_ifs
    exacts [entry_mem_of_mem_maximalCompact hn _ _, zero_mem _]
  refine ⟨Multiplicative.ofAdd fun p => ⟨_, hQ p.1.1 p.1.2⟩, fun a b p q => ?_⟩
  have : (Q * n⁻¹.val * n.val) a b = 0 := by
    rw [mul_assoc, n.inv_mul, mul_one]
    exact if_neg (by omega)
  rw [← this, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  by_cases r : j ≤ c
  · rw [unipotentRadicalHom_apply _ _ _ _ _ ⟨p, r⟩]; rfl
  · rw [unipotentRadicalHom_val_apply, dif_neg (by omega), add_zero, ← Matrix.one_apply, ← n.mul_inv, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Q, Matrix.of_apply]
    split_ifs with s
    · rfl
    · have : c < e := show (c : ℕ) < e by omega
      rw [hi e c this.le, if_neg this.ne', mul_zero, mul_zero]

theorem card_upperRightBlockIndex (k j : ℕ) : (Nat.card (UpperRightBlockIndex (k + 1) j) : ℤ) =
    ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * if (i : ℕ) < j then 1 else 0 := by
  have s : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((k : ℤ) - 2 * (i : ℕ)) = m * (k + 1 - m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have f : (Finset.range (k + 1)).filter (· < j) = Finset.range (min (k + 1) j) := by
    ext; simp
  rw [Fin.sum_univ_eq_sum_range (fun i => ((k : ℤ) - 2 * (i : ℕ)) * if (i : ℕ) < j then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, f, s, Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun a : Fin (k + 1) => (a : ℕ) < j) (q := fun a : Fin (k + 1) => j ≤ (a : ℕ))),
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have c1 : Fintype.card {a : Fin (k + 1) // (a : ℕ) < j} = min (k + 1) j := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]
  have c2 := Fintype.card_subtype_compl (fun a : Fin (k + 1) => (a : ℕ) < j)
  simp only [not_lt, Fintype.card_fin] at c2
  rw [c2, c1, Nat.cast_mul, Nat.cast_sub (min_le_left _ _)]
  push_cast; rfl
end PadicSections.G.FunctionFieldLanglands.B2

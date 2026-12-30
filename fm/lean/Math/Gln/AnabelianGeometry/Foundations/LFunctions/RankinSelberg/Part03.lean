import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.CharacterTwist
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.MirabolicCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem dv_iff_valuation_le_zpow {V : P ka K} {π : Kˣ} {x : K} {n : ℤ} : Lo.IsDivisibleByUniformizerPow V.1 π x n ↔ V.1.valuation x ≤ V.1.valuation (π : K) ^ n := by
  unfold Lo.IsDivisibleByUniformizerPow
  rw [← V.1.valuation_le_one_iff, map_div₀, map_zpow₀, div_le_one₀]
  exact zpow_pos ((Valuation.pos_iff _).2 π.ne_zero) _

theorem valuation_eq_of_isUnif₅ {V : P ka K} {t t' : K} (h : B.IsUnif V t) (h' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

theorem uniformizer_pow_divisible_add {O : ValuationSubring K} {π : Kˣ} {x y : K} {n : ℤ} (h : Lo.IsDivisibleByUniformizerPow O π x n) (h' : Lo.IsDivisibleByUniformizerPow O π y n) : Lo.IsDivisibleByUniformizerPow O π (x + y) n := by
  unfold Lo.IsDivisibleByUniformizerPow at *; rw [add_div]; exact add_mem h h'

theorem uniformizer_pow_divisible_mul {O : ValuationSubring K} {π : Kˣ} {x y : K} {n l : ℤ} (h : Lo.IsDivisibleByUniformizerPow O π x n) (h' : Lo.IsDivisibleByUniformizerPow O π y l) : Lo.IsDivisibleByUniformizerPow O π (x * y) (n + l) := by
  unfold Lo.IsDivisibleByUniformizerPow at *; rw [zpow_add₀ π.ne_zero, ← div_mul_div_comm]; exact mul_mem h h'

theorem uniformizer_pow_divisible_mono {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {x : K} {n l : ℤ} (h : Lo.IsDivisibleByUniformizerPow V.1 π x n) (hl : l ≤ n) : Lo.IsDivisibleByUniformizerPow V.1 π x l := by
  rw [dv_iff_valuation_le_zpow] at *
  exact h.trans (zpow_le_zpow_right_of_le_one₀ ((Valuation.pos_iff _).2 π.ne_zero) hπ.1.le hl)

theorem ne_zero_of_sub_one_divisible {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {x : K} {n : ℤ} (h : Lo.IsDivisibleByUniformizerPow V.1 π (x - 1) n) (hl : 1 ≤ n) : x ≠ 0 := by
  rintro rfl
  have := dv_iff_valuation_le_zpow.1 (uniformizer_pow_divisible_mono hπ h hl)
  simp only [zero_sub, Valuation.map_neg, map_one, zpow_one] at this
  exact absurd hπ.1 (not_lt.2 this)

def IsHoweGroupLastRow (O : ValuationSubring K) (π : Kˣ) (m : ℕ) (x : Fin (k + 1) → K) : Prop :=
  ∀ b, Lo.IsDivisibleByUniformizerPow O π (x b - LastRowVector k K b) (m + 2 * m * ((k : ℤ) - (b : ℕ)))

theorem isHoweGroupLastRow_vecMul {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} {x : Fin (k + 1) → K} {h : GL (Fin (k + 1)) K}
    (hh : Lo.InHoweSubgroup V.1 π m h) (hx : IsHoweGroupLastRow V.1 π m x) : IsHoweGroupLastRow V.1 π m (Matrix.vecMul x h.val) := by
  intro b
  have e : Matrix.vecMul x h.val b - LastRowVector k K b = (x b - LastRowVector k K b) + (h.val - 1) (Fin.last k) b +
      ∑ a, (x a - LastRowVector k K a) * (h.val - 1) a b := by
    have : ∑ a, (x a - LastRowVector k K a) * (h.val - 1) a b = Matrix.vecMul (x - LastRowVector k K) (h.val - 1) b := rfl
    rw [this, Matrix.sub_vecMul, Matrix.vecMul_sub _ _ x, Matrix.vecMul_one, LastRowVector, Matrix.single_one_vecMul]
    simp only [Pi.sub_apply, Matrix.row]
    ring
  rw [e]
  refine uniformizer_pow_divisible_add (uniformizer_pow_divisible_add (hx b) (by simpa using hh (Fin.last k) b)) ?_
  rw [dv_iff_valuation_le_zpow]
  refine Valuation.map_sum_le _ fun a _ => dv_iff_valuation_le_zpow.1 (uniformizer_pow_divisible_mono hπ (uniformizer_pow_divisible_mul (hx a) (hh a b)) ?_)
  have : (0 : ℤ) ≤ m := by positivity
  nlinarith

theorem lastRow_vecMul_iff {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} (x : Fin (k + 1) → K) {h : GL (Fin (k + 1)) K}
    (hh : Lo.InHoweSubgroup V.1 π m h) (hi : Lo.InHoweSubgroup V.1 π m h⁻¹) : IsHoweGroupLastRow V.1 π m (Matrix.vecMul x h.val) ↔ IsHoweGroupLastRow V.1 π m x :=
  ⟨fun H => by have := isHoweGroupLastRow_vecMul hπ hi H; rwa [vecMul_vecMul_inv_cancel] at this, isHoweGroupLastRow_vecMul hπ hh⟩

theorem one_mem_howeGroup (O : ValuationSubring K) (π : Kˣ) (m : ℕ) : Lo.InHoweSubgroup O π m (1 : GL (Fin k) K) := fun a b => by
  simp [Lo.IsDivisibleByUniformizerPow]

theorem hm_of_cong_of_le {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} {n : ℤ} {h : GL (Fin (k + 1)) K}
    (hn : (m : ℤ) + 2 * m * k ≤ n) (hh : Cong V n h) : Lo.InHoweSubgroup V.1 π m h := fun a b => by
  refine uniformizer_pow_divisible_mono hπ (dv_iff_valuation_le_zpow.2 (hh.2 _ hπ a b)) (le_trans ?_ hn)
  have : (0 : ℤ) ≤ m := by positivity
  have h1 : ((a : ℕ) : ℤ) - (b : ℕ) ≤ k := by have := a.2; omega
  nlinarith

theorem exists_howeGroup_isMirabolicMatrix_mul_inv {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} (hm : 1 ≤ m) {g : GL (Fin (k + 1)) K}
    (hx : IsHoweGroupLastRow V.1 π m (Matrix.vecMul (LastRowVector k K) g.val)) : ∃ h, Lo.InHoweSubgroup V.1 π m h ∧ IsMirabolicMatrix (g * h⁻¹) := by
  set x := Matrix.vecMul (LastRowVector k K) g.val with hxd
  have h0 : x (Fin.last k) ≠ 0 := by
    have := hx (Fin.last k)
    refine ne_zero_of_sub_one_divisible hπ (n := m) (by simpa [LastRowVector] using this) (by omega)
  have hd : ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K).updateRow (Fin.last k) x).det ≠ 0 := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]; exact h0
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, fun a b => ?_, ?_⟩
  · show Lo.IsDivisibleByUniformizerPow _ _ (((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K).updateRow (Fin.last k) x - 1) a b) _
    by_cases ha : a = Fin.last k
    · subst ha
      have := hx b
      simpa [LastRowVector, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    · simp [Matrix.updateRow_ne ha, Lo.IsDivisibleByUniformizerPow]
  · rw [mir_iff_vecMul_lastRowVector, Units.val_mul, ← Matrix.vecMul_vecMul, ← hxd]
    have : x = Matrix.vecMul (LastRowVector k K) (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd).val := by
      show x = Matrix.vecMul _ ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K).updateRow (Fin.last k) x)
      rw [LastRowVector, Matrix.single_one_vecMul]; simp [Matrix.row]
    exact (congrArg (Matrix.vecMul · _) this).trans (vecMul_vecMul_inv_cancel _ _)

theorem mem_Kx_of_sub_one_mem {V : P ka K} {g : GL (Fin k) K} (h : ∀ a b, (g.val - 1) a b ∈ V.1) (h' : ∀ a b, (g⁻¹.val - 1) a b ∈ V.1) : g ∈ Kx k V := by
  have key : ∀ M : Matrix (Fin k) (Fin k) K, (∀ a b, (M - 1) a b ∈ V.1) → ∃ M' : Matrix (Fin k) (Fin k) V.1, V.1.subtype.mapMatrix M' = M := fun M hM =>
    ⟨Matrix.of (fun a b => ⟨_, hM a b⟩) + 1, by rw [map_add, map_one, ← eq_sub_iff_add_eq]; rfl⟩
  obtain ⟨M, hM⟩ := key _ h
  obtain ⟨M', hM'⟩ := key _ h'
  have inj : Function.Injective (V.1.subtype.mapMatrix (m := Fin k)) := Matrix.map_injective Subtype.val_injective
  refine ⟨⟨M, M', inj ?_, inj ?_⟩, Units.ext hM⟩
  · rw [map_mul, hM, hM', map_one, g.mul_inv]
  · rw [map_mul, hM, hM', map_one, g.inv_mul]

theorem pw_inv_mul_mul_pw_sub_one_apply (π : Kˣ) (c : Fin k → ℤ) (h : GL (Fin k) K) (a b : Fin k) :
    (((Lo.pw π c)⁻¹ * h * Lo.pw π c).val - 1) a b = (h.val - 1) a b * (π : K) ^ (c b - c a) := by
  have : ((Lo.pw π c)⁻¹ * h * Lo.pw π c).val - 1 = (Lo.pw π c)⁻¹.val * (h.val - 1) * (Lo.pw π c).val := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl
  rw [this]
  show (Matrix.diagonal _ * _ * Matrix.diagonal _ : Matrix _ _ K) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, zpow_sub₀ π.ne_zero, zpow_neg]
  ring

theorem howeGroup_conj_congruent_and_superdiagonal_sum {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} {h d : GL (Fin (k + 1)) K} (hd : d = Lo.pw π fun i => 2 * m * ((i : ℕ) : ℤ))
    (hh : Lo.InHoweSubgroup V.1 π m h) (hi : Lo.InHoweSubgroup V.1 π m h⁻¹) : Cong V m (d⁻¹ * h * d) ∧
      (∑ i : Fin k, (d⁻¹ * h * d).val i.castSucc i.succ) / (π : K) ^ (2 * m) = Lo.sd h := by
  have key : ∀ h : GL (Fin (k + 1)) K, Lo.InHoweSubgroup V.1 π m h → ∀ a b, Lo.IsDivisibleByUniformizerPow V.1 π (((d⁻¹ * h * d).val - 1) a b) m := fun h hh a b => by
    rw [hd, pw_inv_mul_mul_pw_sub_one_apply]
    have := uniformizer_pow_divisible_mul (hh a b) (y := (π : K) ^ (2 * m * ((b : ℕ) : ℤ) - 2 * m * ((a : ℕ) : ℤ))) (dv_iff_valuation_le_zpow.2 (map_zpow₀ _ _ _).le)
    convert this using 1
    ring
  have k0 : ∀ h : GL (Fin (k + 1)) K, Lo.InHoweSubgroup V.1 π m h → ∀ a b, ((d⁻¹ * h * d).val - 1) a b ∈ V.1 := fun h hh a b => by
    have := uniformizer_pow_divisible_mono hπ (key h hh a b) (l := 0) (by positivity)
    rwa [Lo.IsDivisibleByUniformizerPow, zpow_zero, div_one] at this
  refine ⟨⟨mem_Kx_of_sub_one_mem (k0 h hh) ?_, fun t ht a b => ?_⟩, ?_⟩
  · have : (d⁻¹ * h * d)⁻¹ = d⁻¹ * h⁻¹ * d := by group
    rw [this]; exact k0 _ hi
  · rw [valuation_eq_of_isUnif₅ ht hπ]; exact dv_iff_valuation_le_zpow.1 (key h hh a b)
  · rw [Lo.sd, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := pw_inv_mul_mul_pw_sub_one_apply π (fun i => 2 * m * ((i : ℕ) : ℤ)) h i.castSucc i.succ
    rw [← hd, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne, sub_zero, sub_zero] at this
    rw [this, div_eq_iff (pow_ne_zero _ π.ne_zero), ← zpow_natCast]
    congr 2
    simp; ring

theorem diagonalPower_add (π : Kˣ) (a b : Fin k → ℤ) : Lo.pw π (fun i => a i + b i) = Lo.pw π a * Lo.pw π b := by
  ext1
  simp [Lo.pw, Matrix.diagonal_mul_diagonal, zpow_add₀]

theorem torusPow_eq_one_of_forall_eq_zero (π : Kˣ) {a : Fin k → ℤ} (h : ∀ i, a i = 0) : Lo.pw π a = 1 := by
  ext1
  simp [Lo.pw, h]

theorem adelic_of_finite_support {g : Fam ka K k} (T : Finset (P ka K)) (h : ∀ V, V ∉ T → g V = 1) : IsAdelicFamily g :=
  T.finite_toSet.subset fun V hV => by
    by_contra H
    exact hV (h V H ▸ one_mem _)

theorem adelic_mulSingle (z : P ka K) (x : GL (Fin k) K) : IsAdelicFamily (Pi.mulSingle z x : Fam ka K k) :=
  adelic_of_finite_support {z} fun _ hV => Pi.mulSingle_eq_of_ne (by simpa using hV) _

theorem adelic_torus_power (pi : P ka K → Kˣ) (D : Fin k → B.HDiv ka K) : IsAdelicFamily (tp pi D) :=
  adelic_of_finite_support (Finset.univ.biUnion fun i => (D i).support) fun V hV => torusPow_eq_one_of_forall_eq_zero _ (by simpa using hV)

theorem isHoweGroupLastRow_torusPow_iff {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) (a : Fin (k + 1) → ℤ) :
    IsHoweGroupLastRow V.1 π 0 (Matrix.vecMul (LastRowVector k K) (Lo.pw π a).val) ↔ 0 ≤ a (Fin.last k) := by
  have e : ∀ x : K, x - 1 ∈ V.1 ↔ x ∈ V.1 := fun x => ⟨fun h => by simpa using add_mem h (one_mem _), fun h => sub_mem h (one_mem _)⟩
  have e2 : (π : K) ^ a (Fin.last k) ∈ V.1 ↔ 0 ≤ a (Fin.last k) := by
    rw [← V.1.valuation_le_one_iff, map_zpow₀, zpow_le_one_iff_right_of_lt_one₀ ((Valuation.pos_iff _).2 π.ne_zero) hπ.1]
  rw [← e2, ← e]
  constructor
  · intro h
    simpa [Lo.IsDivisibleByUniformizerPow, LastRowVector, Lo.pw] using h (Fin.last k)
  · intro h b
    by_cases hb : b = Fin.last k
    · subst hb; simpa [Lo.IsDivisibleByUniformizerPow, LastRowVector, Lo.pw] using h
    · simp [Lo.IsDivisibleByUniformizerPow, LastRowVector, Lo.pw, hb]
end PadicSections.G.FunctionFieldLanglands.B2

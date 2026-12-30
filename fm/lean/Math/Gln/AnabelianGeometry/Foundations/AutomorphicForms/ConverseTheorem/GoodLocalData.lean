import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.MatrixIdentities
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CellDecomposition
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
namespace GoodLocalData
open ConverseTheoremMatrixIdentities WhittakerUnfolding
section
variable {K : Type} [Field K] {k : ℕ} (O : ValuationSubring K)
def sc (k : ℕ) (c : Kˣ) : GL (Fin k) K := Units.map (Matrix.scalar (Fin k)).toMonoidHom c
theorem sc_val (c : Kˣ) : (sc k c).val = diagonal fun _ => (c : K) := rfl
theorem sc_inv (c : Kˣ) : (sc k c)⁻¹ = sc k c⁻¹ := (map_inv _ _).symm
theorem sc_comm (c : Kˣ) (g : GL (Fin k) K) : g * sc k c = sc k c * g := Units.ext (by ext a b; simp [sc_val, mul_comm])
theorem col_neg (u : Fin (k + 1) → K) : (col u)⁻¹ = col (-u) :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp [col_val, ex_mul, ex_one]))
theorem exists_eq_up_mul_col_of_mirabolic (p : GL (Fin (k + 2)) K) (hp : ∀ b, p.val (Fin.last _) b = if b = Fin.last _ then 1 else 0) : ∃ h t, p = up h * col t := by
  have d : (p.val.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    have := p.det_ne_zero
    rw [det_succ_row _ (Fin.last _)] at this
    simp only [hp, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_last] at this
    exact right_ne_zero_of_mul this
  let h := GeneralLinearGroup.mkOfDetNeZero _ d
  refine ⟨h, h⁻¹.val *ᵥ fun a => p.val a.castSucc (Fin.last _), Units.ext ?_⟩
  rw [Units.val_mul, up_val, col_val, ex_mul, mulVec_mulVec, Units.mul_inv]
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [ex, hp, h]
theorem max_ent {I : Type} [Fintype I] (l : I → K) (h : l ≠ 0) : ∃ j, l j ≠ 0 ∧ ∀ i, l i / l j ∈ O := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (l i)) ⟨i₀, Finset.mem_univ _⟩
  have : l j ≠ 0 := fun e => h₀ (by simpa [e] using hj i₀ (Finset.mem_univ _))
  refine ⟨j, this, fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff])]
  exact hj i (Finset.mem_univ _)
theorem row_ne (g : GL (Fin k) K) (i) : g.val i ≠ 0 := fun e => g.det_ne_zero (det_eq_zero_of_row_eq_zero i (congrFun e))
def ur (j : Fin k) (l : Fin k → K) (h : l j ≠ 0) : GL (Fin k) K := GeneralLinearGroup.mkOfDetNeZero (updateRow 1 j l) (by
  rw [← cramer_transpose_apply]; simpa using h)
theorem loc (g : GL (Fin (k + 2)) K) (ε : K) (h : ∀ i j, ε * g.val (Fin.last _) i * g⁻¹.val j (Fin.last _) ∈ O) :
    ∃ (c : Kˣ) (h : _) (t : _), ∃ u ∈ Lo.IntegralGeneralLinearSubgroup O _, g = sc _ c * up h * col t * u ∧ ∀ i, ε * t i ∈ O := by
  obtain ⟨j, j0, hj⟩ := max_ent O _ (row_ne g (Fin.last _))
  set c := g.val (Fin.last _) j with hc
  let M := (updateRow (1 : Matrix _ _ K) j fun i => g.val (Fin.last _) i / c).submatrix (Equiv.swap j (Fin.last _)) id
  have d : O.valuation M.det = 1 := by
    rw [det_permute, ← cramer_transpose_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap j (Fin.last (k + 1)))) with e | e <;> simp [e, ← hc, j0]
  let u := GeneralLinearGroup.mkOfDetNeZero M (fun e => by simp [e] at d)
  have ui : Lo.Int O u := fun a b => by
    change updateRow _ _ _ _ _ ∈ O
    rw [updateRow_apply]; split_ifs; exacts [hj _, ite_mem _]
  obtain ⟨h', t, e⟩ := exists_eq_up_mul_col_of_mirabolic ((sc _ (Units.mk0 c j0))⁻¹ * g * u⁻¹) fun b => by
    have := congrFun (congrFun u.mul_inv (Fin.last _)) b
    rw [one_apply, mul_apply] at this
    simp only [eq_comm (a := b)]
    rw [← this, Units.val_mul, mul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
    simp [sc_inv, sc_val, u, M, div_eq_inv_mul]
  refine ⟨Units.mk0 c j0, h', t, u, mem_maximalCompact_of_valuation_det_eq_one ui d, by rw [mul_assoc (sc _ _), ← e]; group, fun i => ?_⟩
  have e2 : u * g⁻¹ * sc _ (Units.mk0 c j0) = col (-t) * up h'⁻¹ := by
    rw [← col_neg, upperBlockEmbedding_inv matrix_identities_hold, ← _root_.mul_inv_rev, ← e]; group
  have e3 := congrArg (fun M : GL (Fin (k + 2)) K => M.val i.castSucc (Fin.last _)) e2
  simp only [Units.val_mul, up_val, col_val, ex_mul, sc_val, mul_diagonal] at e3
  simp only [ex, of_apply, Fin.snoc_castSucc, Fin.snoc_last, mulVec_zero, zero_add, Pi.neg_apply, mul_apply, Units.val_mk0] at e3
  rw [← neg_mem_iff, ← mul_neg, ← e3, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun a _ => ?_
  convert mul_mem (ui i.castSucc a) (h j a) using 1
  ring
end
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} (F : AdditiveCharacterFrame ka K Om)
theorem good (T : Finset (P ka K)) (g : Fam ka K (k + 2)) (x : P ka K) (hg : IsAdelicFamily g) (hx : x ∉ T)
    (h : ∀ V ∉ F.T, ∀ i j, (if V = x then (F.pi V : K) else 1) * (g V).val (Fin.last _) i * (g V)⁻¹.val j (Fin.last _) ∈ V.1) : Good F T g := by
  have : ∀ V : P ka K, ∃ (c : Kˣ) (h : _) (t : _), ∃ u ∈ Kx _ V, off F g V = sc _ c * up h * col t * u ∧
      (∀ i, (if V = x then (F.pi V : K) else 1) * t i ∈ V.1) ∧ (g V ∈ Kx _ V → c = 1 ∧ h = 1) := fun V => by
    by_cases e : off F g V ∈ Kx _ V
    · exact ⟨1, 1, 0, _, e, by simp [sc, up_1 matrix_identities_hold, Units.ext_iff, col_val, ex_one], by simp, by simp⟩
    · have hV : V ∉ F.T := fun a => e (by simp [off, a])
      simp only [off, if_neg hV] at e ⊢
      obtain ⟨c, h', t, u, hu, a, b⟩ := loc V.1 _ _ (h V hV)
      exact ⟨c, h', t, u, hu, a, b, fun a => absurd a e⟩
  choose c h' t u hu e ht h1 using this
  refine ⟨x, hx, fun i => ⟨F.pi x * t x i, by simpa using ht x i⟩, fun V => sc _ (c V), fun V => if V = x then u V else col (t V) * u V, h',
    hg.subset fun V a b => a (by simp [(h1 V b).1, sc]), hg.subset fun V a b => a (by simp [(h1 V b).2]),
    Subgroup.mem_center_iff.2 fun g => funext fun V => sc_comm _ _, KN_zero_iff_forall_mem_Kx.2 fun V => ?_, funext fun V => ?_⟩
  · split_ifs with a
    · exact hu V
    · exact mul_mem (col_K matrix_identities_hold fun i => by simpa [a] using ht V i) (hu V)
  · by_cases a : V ∈ F.T
    · simp [off, a]
    rw [e, off, if_neg a]
    by_cases b : V = x
    · subst b; simp [gx]
    · simp [gx, b, mul_assoc]
end GoodLocalData
theorem primitiveVectorColengthOne_holds : PrimitiveVectorColengthOne := by
  intro ka K Om _ _ _ _ F k _ _ T g x z hg hx _ h
  refine GoodLocalData.good F T g x hg hx fun V hV i j => ?_
  convert mul_mem ((h V hV).1 j) ((h V hV).2 i) using 1
  field_simp
end PadicSections.G.FunctionFieldLanglands.Cv

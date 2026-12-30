import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.RestrictionRemainder
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.CoordinateEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Coordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem firstRowUnipotentEntries_holds : FirstRowUnipotentEntries := GeneralLinearForms.Proofs₂.JacquetUnipotentRow.main
theorem elementary_matrix_commutation_holds : FirstRowCellCoordinates₂ := GeneralLinearForms.Proofs₂.BigCellCoordinateEquivariance.main firstRowUnipotentEntries_holds (GeneralLinearForms.Proofs₂.CellCoordinates.main firstRowUnipotentEntries_holds)

lemma inc_single (a b : Fin n) (z : 𝕜) : inc 𝕜 (n + 1) n * single a b z * (inc 𝕜 (n + 1) n)ᵀ = single a.castSucc b.castSucc z := by
  ext i j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [inc_r0]
    have : ¬ (a.castSucc = i ∧ b.castSucc = Fin.last n) := fun h => absurd h.2 (Fin.castSucc_lt_last b).ne
    rw [Matrix.single_apply, if_neg this]
  · rw [inc_r]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [inc_l0]
      have : ¬ (a.castSucc = Fin.last n ∧ b.castSucc = j'.castSucc) := fun h => absurd h.1 (Fin.castSucc_lt_last a).ne
      rw [Matrix.single_apply, if_neg this]
    · rw [inc_l, Matrix.single_apply, Matrix.single_apply]
      simp only [Fin.castSucc_inj]

lemma mul_single' {k : ℕ} (M : Matrix (Fin k) (Fin k) 𝕜) (a b i j : Fin k) (z : 𝕜) : (M * single a b z) i j = if b = j then M i a * z else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : b = j
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => by simp [h]

lemma single_mul' {k : ℕ} (M : Matrix (Fin k) (Fin k) 𝕜) (a b i j : Fin k) (z : 𝕜) : (single a b z * M) i j = if a = i then z * M b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : a = i
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => by simp [h]

lemma firstRowMatrix_single (b : Fin n) (w : 𝕜) : rwM (Pi.single b w) = single (0 : Fin (n + 1)) b.succ w := by
  ext i j
  unfold rwM
  rw [of_apply, Matrix.single_apply]
  by_cases hi : i = 0
  · subst hi
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Fin.succ_ne_zero]
    · by_cases hj : b = j'
      · subst hj; simp
      · have : b.succ ≠ j'.succ := fun e => hj (Fin.succ_injective _ e)
        simp [this, Pi.single_apply, Ne.symm hj]
  · simp [hi, Ne.symm hi]

lemma key (x : Fin n → 𝕜) (a b : Fin n) (z : 𝕜) : single a.castSucc b.castSucc z * (sg (n + 1) * ur x).val =
    (sg (n + 1) * ur x).val * (single a.succ b.succ z - rwM (Pi.single b (x a * z))) := by
  obtain ⟨hur, -, -, -, -, hs3, hs4⟩ := firstRowUnipotentEntries_holds 𝕜 n
  ext i k
  rw [single_mul', hs3, hur, mul_sub, Matrix.sub_apply, mul_single', firstRowMatrix_single, mul_single']
  have hb0 : b.succ ≠ 0 := Fin.succ_ne_zero b
  simp only [hb0, if_false, add_zero]
  by_cases hk : b.succ = k
  · simp only [hk, if_true]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have : ¬ a.castSucc = Fin.last n := (Fin.castSucc_lt_last a).ne
      rw [if_neg this, hs4, hs4, hur, hur]
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm]
    · rw [hs3, hs3, hur, hur]
      by_cases hai : a = i'
      · subst hai; simp [Fin.succ_ne_zero]
      · have h1 : ¬ a.castSucc = i'.castSucc := fun e => hai (Fin.castSucc_injective _ e)
        have h2 : ¬ i'.succ = a.succ := fun e => hai (Fin.succ_injective _ e).symm
        simp [h1, h2, Fin.succ_ne_zero]
  · simp [hk]

lemma det_uni {k : ℕ} (y : GL (Fin k) 𝕜) (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]
  · intro i j hij
    have hij' : j < i := hij
    rw [hy i j hij'.le, if_neg (ne_of_gt hij')]

lemma up_mul_D (h : GL (Fin n) 𝕜) (E : Matrix (Fin n) (Fin n) 𝕜) :
    (up (Nat.le_succ n) h).val * (inc 𝕜 (n + 1) n * E * (inc 𝕜 (n + 1) n)ᵀ) = inc 𝕜 (n + 1) n * (h.val * E) * (inc 𝕜 (n + 1) n)ᵀ := by
  have hi : (inc 𝕜 (n + 1) n)ᵀ * inc 𝕜 (n + 1) n = 1 := inc_mul (Nat.le_succ n)
  rw [up_val, Matrix.add_mul, Matrix.one_mul]
  have e : inc 𝕜 (n + 1) n * (h.val - 1) * (inc 𝕜 (n + 1) n)ᵀ * (inc 𝕜 (n + 1) n * E * (inc 𝕜 (n + 1) n)ᵀ) = inc 𝕜 (n + 1) n * ((h.val - 1) * E) * (inc 𝕜 (n + 1) n)ᵀ := by
    calc _ = inc 𝕜 (n + 1) n * (h.val - 1) * ((inc 𝕜 (n + 1) n)ᵀ * inc 𝕜 (n + 1) n) * E * (inc 𝕜 (n + 1) n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → RestrictionOfDerivative := by
  intro _ _ _ 𝕜 _ n F x hF
  refine ⟨?_, fun a b z hab => ?_⟩
  · funext h
    show vv 0 (up (Nat.le_succ n) h * sg (n + 1) * ur x) * F _ * _ = F _ * _
    unfold vv
    rw [(elementary_matrix_commutation_holds 𝕜 n h x).1]
    simp [cc]
  · funext h
    obtain ⟨Φ, H⟩ := rep_one hF
    set E : Matrix (Fin n) (Fin n) 𝕜 := single a b z with hE
    set S := (sg (n + 1) * ur x : GL (Fin (n + 1)) 𝕜).val with hS
    set g₀ := up (Nat.le_succ n) h * sg (n + 1) * ur x with hg₀
    set T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := single a.succ b.succ z - rwM (Pi.single b (x a * z)) with hT
    let Λ : V 𝕜 n →L[ℝ] V 𝕜 (n + 1) := LinearMap.toContinuousLinearMap
      { toFun := fun y => uv (inc 𝕜 (n + 1) n * Matrix.of y * (inc 𝕜 (n + 1) n)ᵀ * S)
        map_add' := fun y y' => by
          show inc 𝕜 (n + 1) n * (Matrix.of y + Matrix.of y') * (inc 𝕜 (n + 1) n)ᵀ * S = inc 𝕜 (n + 1) n * Matrix.of y * (inc 𝕜 (n + 1) n)ᵀ * S + inc 𝕜 (n + 1) n * Matrix.of y' * (inc 𝕜 (n + 1) n)ᵀ * S
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        map_smul' := fun c y => by
          show inc 𝕜 (n + 1) n * (c • Matrix.of y) * (inc 𝕜 (n + 1) n)ᵀ * S = c • (inc 𝕜 (n + 1) n * Matrix.of y * (inc 𝕜 (n + 1) n)ᵀ * S)
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] }
    have hval : ∀ k : GL (Fin n) 𝕜, (up (Nat.le_succ n) k * sg (n + 1) * ur x).val = inc 𝕜 (n + 1) n * k.val * (inc 𝕜 (n + 1) n)ᵀ * S + (1 - inc 𝕜 (n + 1) n * (inc 𝕜 (n + 1) n)ᵀ) * S := by
      intro k
      rw [mul_assoc, Units.val_mul, ← hS, up_val, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul]
      abel
    have hz : HasDerivAt (fun t : ℝ => vl (up (Nat.le_succ n) (h * oneParameterExp E t) * sg (n + 1) * ur x)) (uv (g₀.val * T)) 0 := by
      have h1 := (Λ.hasFDerivAt.comp_hasDerivAt 0 (curve1 h E)).add_const (uv ((1 - inc 𝕜 (n + 1) n * (inc 𝕜 (n + 1) n)ᵀ) * S))
      have e1 : Λ (uv (h.val * E)) = uv (g₀.val * T) := by
        show (inc 𝕜 (n + 1) n * (h.val * E) * (inc 𝕜 (n + 1) n)ᵀ * S : Matrix _ _ 𝕜) = g₀.val * T
        calc (inc 𝕜 (n + 1) n * (h.val * E) * (inc 𝕜 (n + 1) n)ᵀ * S : Matrix _ _ 𝕜) = ((up (Nat.le_succ n) h).val * (inc 𝕜 (n + 1) n * E * (inc 𝕜 (n + 1) n)ᵀ)) * S := by rw [up_mul_D]
          _ = (up (Nat.le_succ n) h).val * (single a.castSucc b.castSucc z * S) := by rw [hE, inc_single, Matrix.mul_assoc]
          _ = (up (Nat.le_succ n) h).val * (S * T) := by rw [hS, key]
          _ = g₀.val * T := by rw [hg₀, mul_assoc, Units.val_mul, Matrix.mul_assoc]
      rw [e1] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      exact hval _
    have hc := H.chain hz
    simp only [oneParameterCurve_zero, mul_one] at hc
    rw [← H.lieDeriv_eq_fderiv_of_rep] at hc
    have hdet : ∀ t : ℝ, (h * oneParameterExp E t).val.det = h.val.det := by
      intro t
      have e : oneParameterExp E t = ex (single a b ((t : 𝕜) * z)) := by
        show ex ((t : 𝕜) • E) = _
        rw [hE, Matrix.smul_single, smul_eq_mul]
      rw [Units.val_mul, Matrix.det_mul, e, det_uni _ (GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance.uni_ex a b _ hab).1, mul_one]
    have hli : li E (JacquetFunctionals.res F x) h = li T F g₀ * mp h.val.det (-1 / 2) := by
      rw [lieDeriv_eq_deriv]
      have : (fun t : ℝ => JacquetFunctionals.res F x (h * oneParameterExp E t)) = fun t : ℝ => F (up (Nat.le_succ n) (h * oneParameterExp E t) * sg (n + 1) * ur x) * mp h.val.det (-1 / 2) := by
        funext t; unfold JacquetFunctionals.res; rw [hdet]
      rw [this]
      exact (hc.mul_const _).deriv
    have hadd : li (single a.succ b.succ z) F = li T F + li (rwM (Pi.single b (x a * z))) F := by
      rw [← lieDeriv_add_left₂ hF, hT, sub_add_cancel]
    rw [Pi.add_apply, hli]
    show li (single a.succ b.succ z) F g₀ * _ = _ + li (rwM (Pi.single b (x a * z))) F g₀ * _
    rw [hadd, Pi.add_apply]; ring

end GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation

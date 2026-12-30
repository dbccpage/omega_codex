import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.CuspidalDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
section
open NumberField Matrix MeasureTheory Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isLoc (π : Cusp K (Fin n)) (v : Pl K) : π.IsLoc v (π.loc v) := by
  refine Classical.epsilon_spec (p := π.IsLoc v) ?_
  obtain ⟨φ, h1, h0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  obtain ⟨ρ, a, -, b⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  by_contra! c
  refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (b h1))
  rintro _ ⟨j, c1, c2, y, rfl⟩
  by_contra z
  exact c ρ ⟨a, j, by rintro rfl; exact z rfl, fun y => (c1 y).1, c2⟩
theorem sph_vec (π : Cusp K (Fin n)) (v : Pl K) {α : Fin n → ℂ} (h : HeckeM (π.loc v) α) :
    Smooth (π.loc v).π ∧ ∃ (j : (π.loc v).Y →ₗ[ℂ] (GA K (Fin n) → ℂ)) (y : (π.loc v).Y), j y ≠ 0 ∧
      (∀ y, j y ∈ π.1) ∧ (∀ g y, j ((π.loc v).π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧
      ∀ k ∈ IntegralGLSubgroup v (Fin n), (π.loc v).π k y = y := by
  obtain ⟨⟨sm, irr⟩, j, j0, j1, j2⟩ := isLoc π v
  obtain ⟨y, y0, hy⟩ := h.1
  refine ⟨sm, j, y, fun e => ?_, j1, j2, hy⟩
  rcases irr.2 (LinearMap.ker j) (fun g ξ hξ => by
    rw [LinearMap.mem_ker] at hξ ⊢; rw [j2, hξ]; funext x; rfl) with z | z
  · exact y0 ((LinearMap.ker_eq_bot'.1 z) y e)
  · exact j0 (LinearMap.ker_eq_top.1 z)
theorem tG_jF_integralGL_mul {v : Pl K} {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (t : GLv (Fin n) v) :
    tG (finitePlaceEmbeddingGL v (k * t)) = tG (finitePlaceEmbeddingGL (K := K) v t) := by
  rw [UnitaryTraceComparison.ConstantTermAnalysis.logDet_localEmbedding, UnitaryTraceComparison.ConstantTermAnalysis.logDet_localEmbedding, Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, one_mul]
theorem eig (π : Cusp K (Fin n)) (v : Pl K) {α : Fin n → ℂ} (h : HeckeM (π.loc v) α) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π)
    (T : Finset (Fin n)) :
    ‖(HeckeFormulaConstant v T : ℂ) * es T.card α‖ ≤ ‖Complex.exp (D.s * (tG (finitePlaceEmbeddingGL v (tμ n v (ind T))) : ℂ))‖ := by
  obtain ⟨sm, j, y, j0, j1, j2, hy⟩ := sph_vec π v h
  set c : ℂ := (HeckeFormulaConstant v T : ℂ) * es T.card α
  let p : IntegralGLSubgroup v (Fin n) → GA K (Fin n) := fun k => finitePlaceEmbeddingGL v (k.1 * tμ n v (ind T))
  have hp : Continuous p := (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp (continuous_subtype_val.mul continuous_const)
  obtain ⟨ψ, e1, e2⟩ := D.conv (IntegralGLSubgroup v (Fin n)) (normalizedHaar _ univ) p hp (fun _ => 1) continuous_const ⟨j y, j1 y⟩
  have e3 : ψ = c • (⟨j y, j1 y⟩ : π.1) := by
    apply Subtype.ext
    rw [e1]
    funext g
    have := hecke_eig sm h hy (LinearMap.proj g ∘ₗ j) T
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, j2, rightTranslate_apply₂] at this
    simpa [p] using this
  have i0 : D.i ⟨j y, j1 y⟩ ≠ 0 := fun e =>
    j0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  rw [e3, map_smul] at e2
  have b : ‖c • D.i ⟨j y, j1 y⟩‖ ≤
      ‖Complex.exp (D.s * (tG (finitePlaceEmbeddingGL v (tμ n v (ind T))) : ℂ))‖ * ‖D.i ⟨j y, j1 y⟩‖ := by
    rw [e2]
    refine (norm_integral_le_of_norm_le_const (C := ‖Complex.exp (D.s * (tG (finitePlaceEmbeddingGL v (tμ n v (ind T))) : ℂ))‖ * ‖D.i ⟨j y, j1 y⟩‖)
      (Filter.Eventually.of_forall fun k => ?_)).trans (le_of_eq ?_)
    · rw [norm_smul, LinearIsometryEquiv.norm_map, one_mul, show p k = finitePlaceEmbeddingGL v (k.1 * tμ n v (ind T)) from rfl,
        tG_jF_integralGL_mul k.2]
    · simp
  rw [norm_smul] at b
  exact le_of_mul_le_mul_right b (norm_pos_iff.2 i0)
theorem tμ_comm {v : Pl K} (k : GLv (Fin n) v) : k * tμ n v (ind Finset.univ) = tμ n v (ind Finset.univ) * k := by
  apply Units.ext
  ext a b
  simp [tμ, diagonalGL_val, ind, mul_diagonal, diagonal_mul, mul_comm]
theorem eig_cen (π : Cusp K (Fin n)) (v : Pl K) {α : Fin n → ℂ} (h : HeckeM (π.loc v) α) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) :
    ‖(HeckeFormulaConstant v (Finset.univ : Finset (Fin n)) : ℂ) * es n α‖⁻¹ = ‖Complex.exp (D.s * (tG (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) : ℂ))‖ := by
  obtain ⟨sm, j, y, j0, j1, j2, hy⟩ := sph_vec π v h
  set c : ℂ := (HeckeFormulaConstant v Finset.univ : ℂ) * es n α
  have e : rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))) (j y) = c • j y := by
    funext g
    have := hecke_eig sm h hy (LinearMap.proj g ∘ₗ j) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    have c1 : ∀ k : IntegralGLSubgroup v (Fin n), (LinearMap.proj g ∘ₗ j) ((π.loc v).π (k.1 * (tμ n v (ind (Finset.univ : Finset (Fin n))))) y) = rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))) (j y) g :=
      fun k => by
        rw [tμ_comm, map_mul, Module.End.mul_apply, hy k k.2]
        simp [j2]
    simp only [c1, integral_const, probReal_univ, one_smul] at this
    simpa using this
  have c0 : c ≠ 0 := fun z => j0 (by
    have := congrArg (rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n)))))⁻¹) e
    rw [translate_inv_translate, z, zero_smul] at this
    rw [this]; funext x; rfl)
  have e' : rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) (j y) = c⁻¹ • j y := by
    have := congrArg (rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹)) e
    rw [rightTranslate_rightTranslate, ← map_mul, inv_mul_cancel, map_one, rightTranslate_one₃] at this
    have r : rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) (c • j y) = c • rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) (j y) := by funext x; rfl
    rw [r] at this
    conv_rhs => rw [this]
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  have i0 : D.i ⟨j y, j1 y⟩ ≠ 0 := fun e =>
    j0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  have k : ∀ hm, (⟨rt (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) (j y), hm⟩ : π.1) = c⁻¹ • ⟨j y, j1 y⟩ := fun hm => Subtype.ext e'
  have := D.eqv (finitePlaceEmbeddingGL v (tμ n v (ind (Finset.univ : Finset (Fin n))))⁻¹) ⟨j y, j1 y⟩
  rw [k, map_smul] at this
  have := congrArg (‖·‖) this
  rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map, norm_inv] at this
  exact mul_right_cancel₀ (norm_pos_iff.2 i0).ne' this
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
theorem vieta {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (es j α * α i ^ (n - j)) = 0 := by
  have := congrArg (Polynomial.eval (α i)) (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map α))
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero] at this
  · simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Finset.esymm_map_val] at this
    exact this.symm
  · simp only [Multiset.map_map, Multiset.mem_map]
    exact ⟨i, Finset.mem_univ_val _, by simp⟩
theorem esymm_zero_eq_one₃ {n : ℕ} (α : Fin n → ℂ) : es 0 α = 1 := by simp [es]
theorem root_le {n : ℕ} (α : Fin n → ℂ) {M : ℝ} (hM : 1 ≤ M) (h : ∀ j, 1 ≤ j → j ≤ n → ‖es j α‖ ≤ M)
    (i : Fin n) : ‖α i‖ ≤ n * M := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  by_cases h1 : ‖α i‖ ≤ 1
  · nlinarith
  push Not at h1
  have v := vieta α i
  rw [Finset.sum_range_succ', esymm_zero_eq_one₃] at v
  simp only [pow_zero, one_mul, Nat.sub_zero] at v
  have e : α i ^ n = -∑ j ∈ Finset.range n, (-1) ^ (j + 1) * (es (j + 1) α * α i ^ (n - (j + 1))) := by
    linear_combination v
  have b : ‖α i‖ ^ n ≤ n * M * ‖α i‖ ^ (n - 1) := by
    rw [← norm_pow, e, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range n, M * ‖α i‖ ^ (n - 1) := Finset.sum_le_sum fun j hj => by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow]
          simp at hj
          exact mul_le_mul (h (j + 1) (by omega) (by omega)) (pow_le_pow_right₀ h1.le (by omega))
            (by positivity) (by linarith)
      _ = _ := by simp; ring
  have p : 0 < ‖α i‖ ^ (n - 1) := by positivity
  have : ‖α i‖ ^ n = ‖α i‖ * ‖α i‖ ^ (n - 1) := by
    have := Fin.pos i
    rw [← pow_succ']; congr 1; omega
  rw [this] at b
  exact le_of_mul_le_mul_right b p
theorem root_inv_le {n : ℕ} (α : Fin n → ℂ) {M : ℝ} (hM : 1 ≤ M) (h : ∀ j, j < n → ‖es j α‖ ≤ M)
    (h0 : es n α ≠ 0) (i : Fin n) : ‖(α i)⁻¹‖ ≤ max 1 (n * M / ‖es n α‖) := by
  by_cases h1 : 1 ≤ ‖α i‖
  · exact le_max_of_le_left (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1)
  push Not at h1
  have x0 : α i ≠ 0 := fun z => h0 (by
    have v := vieta α i
    rw [Finset.sum_range_succ, z] at v
    simp only [Nat.sub_self, pow_zero, mul_one] at v
    rw [Finset.sum_eq_zero fun j hj => by
      simp at hj; rw [zero_pow (by omega), mul_zero, mul_zero]] at v
    simpa using v)
  have v := vieta α i
  rw [Finset.sum_range_succ] at v
  simp only [Nat.sub_self, pow_zero, mul_one] at v
  have b : ‖es n α‖ ≤ n * M * ‖α i‖ := by
    have e : (-1) ^ n * es n α = -∑ j ∈ Finset.range n, (-1) ^ j * (es j α * α i ^ (n - j)) := by
      linear_combination v
    have := congrArg (‖·‖) e
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range n, M * ‖α i‖ := Finset.sum_le_sum fun j hj => by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow]
          simp at hj
          exact mul_le_mul (h _ hj) (pow_le_of_le_one (norm_nonneg _) h1.le (by omega)) (by positivity)
            (by linarith)
      _ = _ := by simp; ring
  refine le_max_of_le_right ?_
  have p := norm_pos_iff.2 x0
  have e0 := norm_pos_iff.2 h0
  rw [norm_inv, inv_le_iff_one_le_mul₀ p, div_mul_eq_mul_div, one_le_div e0]
  linarith
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem q1 : (1 : ℝ) ≤ qv v := (one_lt_residueCard₇ v).le
theorem q0 : (0 : ℝ) < qv v := zero_lt_one.trans (one_lt_residueCard₇ v)
theorem residueCard_rpow_le {x y : ℝ} (h : x ≤ y) : (qv v : ℝ) ^ x ≤ (qv v : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le q1 h
theorem δ_bd (S : Finset (Fin n)) :
    (qv v : ℝ) ^ (-(n * n : ℝ)) ≤ δnh v (ind S) ∧ δnh v (ind S) ≤ (qv v : ℝ) ^ (n * n : ℝ) := by
  have e : ∀ i : Fin n, |(-(((n : ℝ) - 1) / 2 - i) * (ind S i : ℤ))| ≤ n := fun i => by
    have := i.2
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast this
    have h2 : (0 : ℝ) ≤ i := by positivity
    unfold ind; split_ifs
    · simp only [Int.cast_one, mul_one, abs_le]; constructor <;> linarith
    · simp
  have b : ∀ i : Fin n, (qv v : ℝ) ^ (-(n : ℝ)) ≤ qv v ^ (-(((n : ℝ) - 1) / 2 - i) * (ind S i : ℤ)) ∧
      (qv v : ℝ) ^ (-(((n : ℝ) - 1) / 2 - i) * (ind S i : ℤ)) ≤ qv v ^ (n : ℝ) := fun i =>
    ⟨residueCard_rpow_le (neg_le_of_abs_le (e i)), residueCard_rpow_le (le_of_abs_le (e i))⟩
  have pw : ∀ x : ℝ, ((qv v : ℝ) ^ x) ^ n = qv v ^ (n * x) := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, mul_comm]
  constructor
  · calc (qv v : ℝ) ^ (-(n * n : ℝ)) = ∏ _i : Fin n, (qv v : ℝ) ^ (-(n : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pw]; ring_nf
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos q0 _).le) fun i _ => (b i).1
  · calc δnh v (ind S) ≤ ∏ _i : Fin n, (qv v : ℝ) ^ (n : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos q0 _).le) fun i _ => (b i).2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pw]
theorem heckeConstant_mul_sum_eq_one (T : Finset (Fin n)) :
    HeckeFormulaConstant v T * ∑ S ∈ Finset.powersetCard T.card (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ = 1 := by
  have := LocalHarmonicAnalysis.Sph.integral_eq_CT_mul_sum_powersetCard (v := v) T (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at this
  have h : ((HeckeFormulaConstant v T * ∑ S ∈ Finset.powersetCard T.card (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast at this ⊢; exact this.symm
  exact_mod_cast h
theorem two_pow_le : (2 : ℝ) ^ n ≤ (qv v : ℝ) ^ (n : ℝ) := by
  rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast two_le_residueCard₃ v) n
theorem inv_heckeConstant_le (T : Finset (Fin n)) : (HeckeFormulaConstant v T)⁻¹ ≤ (qv v : ℝ) ^ (n * n + n : ℝ) := by
  have c := heckeConstant_mul_sum_eq_one (v := v) T
  rw [inv_eq_of_mul_eq_one_right c]
  calc _ ≤ ∑ S ∈ Finset.powersetCard T.card (Finset.univ : Finset (Fin n)), (qv v : ℝ) ^ (n * n : ℝ) :=
        Finset.sum_le_sum fun S _ => by
          rw [show (qv v : ℝ) ^ (n * n : ℝ) = ((qv v : ℝ) ^ (-(n * n : ℝ)))⁻¹ by rw [Real.rpow_neg q0.le, inv_inv]]
          exact inv_anti₀ (Real.rpow_pos_of_pos q0 _) (δ_bd S).1
    _ = (n.choose T.card : ℝ) * (qv v : ℝ) ^ (n * n : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 ^ n * (qv v : ℝ) ^ (n * n : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n _) (Real.rpow_pos_of_pos q0 _).le
    _ ≤ (qv v : ℝ) ^ (n : ℝ) * (qv v : ℝ) ^ (n * n : ℝ) := by exact mul_le_mul_of_nonneg_right two_pow_le (Real.rpow_pos_of_pos q0 _).le
    _ = _ := by rw [← Real.rpow_add q0]; ring_nf
theorem heckeConstant_le (T : Finset (Fin n)) (hT : T.card ≤ n) : HeckeFormulaConstant v T ≤ (qv v : ℝ) ^ (n * n : ℝ) := by
  have c := heckeConstant_mul_sum_eq_one (v := v) T
  obtain ⟨S, hS⟩ : (Finset.powersetCard T.card (Finset.univ : Finset (Fin n))).Nonempty :=
    Finset.powersetCard_nonempty.2 (by simpa using hT)
  have l : (qv v : ℝ) ^ (-(n * n : ℝ)) ≤ ∑ S ∈ Finset.powersetCard T.card (Finset.univ : Finset (Fin n)), (δnh v (ind S))⁻¹ := by
    refine le_trans ?_ (Finset.single_le_sum (fun S _ => (inv_pos.2 (LocalHarmonicAnalysis.Sph.δnh_pos _)).le) hS)
    rw [Real.rpow_neg q0.le]
    exact inv_anti₀ (LocalHarmonicAnalysis.Sph.δnh_pos _) (δ_bd S).2
  have p := LocalHarmonicAnalysis.Sph.zero_lt_CT (v := v) T
  have : HeckeFormulaConstant v T * (qv v : ℝ) ^ (-(n * n : ℝ)) ≤ 1 := c ▸ mul_le_mul_of_nonneg_left l p.le
  rw [Real.rpow_neg q0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos q0 _)] at this
  exact this
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.Sph (HeckeFormulaConstant es ind)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem det_tμ (T : Finset (Fin n)) :
    (qv v : ℝ) ^ (-(n : ℝ)) ≤ ‖(tμ n v (ind T)).val.det‖ ∧ ‖(tμ n v (ind T)).val.det‖ ≤ 1 := by
  simp only [tμ, diagonalGL_val, det_diagonal, norm_prod, norm_unif_zpow]
  have b : ∀ i : Fin n, (qv v : ℝ)⁻¹ ≤ (qv v : ℝ) ^ (-(ind T i)) ∧ (qv v : ℝ) ^ (-(ind T i)) ≤ 1 := fun i => by
    unfold ind; split_ifs
    · simp only [_root_.zpow_neg, zpow_one]; exact ⟨le_rfl, inv_le_one_of_one_le₀ q1⟩
    · simp only [neg_zero, zpow_zero]; exact ⟨inv_le_one_of_one_le₀ q1, le_rfl⟩
  constructor
  · calc (qv v : ℝ) ^ (-(n : ℝ)) = ∏ _i : Fin n, (qv v : ℝ)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_neg q0.le, Real.rpow_natCast, inv_pow]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (inv_pos.2 q0).le) fun i _ => (b i).1
  · exact Finset.prod_le_one₀ (fun i _ => (inv_pos.2 q0).le.trans (b i).1) fun i _ => (b i).2
theorem exp_bd (s : ℂ) (g : GLv (Fin n) v) (h1 : (qv v : ℝ) ^ (-(n : ℝ)) ≤ ‖g.val.det‖)
    (h2 : ‖g.val.det‖ ≤ (qv v : ℝ) ^ (n : ℝ)) :
    ‖Complex.exp (s * (tG (finitePlaceEmbeddingGL (K := K) v g) : ℂ))‖ ≤ (qv v : ℝ) ^ |s.re| := by
  rw [UnitaryTraceComparison.ConstantTermAnalysis.logDet_localEmbedding, Complex.norm_exp, Complex.re_mul_ofReal, Real.rpow_def_of_pos q0]
  refine Real.exp_le_exp.2 ?_
  have lq : 0 ≤ Real.log (qv v) := Real.log_nonneg q1
  have dp : 0 < ‖g.val.det‖ := (Real.rpow_pos_of_pos q0 _).trans_le h1
  have l1 := Real.log_le_log (Real.rpow_pos_of_pos q0 _) h1
  have l2 := Real.log_le_log dp h2
  rw [Real.log_rpow q0] at l1 l2
  set x := Real.log ‖g.val.det‖ / (n * dK K)
  have hx : |x| ≤ Real.log (qv v) := by
    rcases Nat.eq_zero_or_pos n with z | z
    · simp [x, z, lq]
    have d1 : (1 : ℝ) ≤ dK K := by exact_mod_cast dK_pos (K := K)
    have np : (1 : ℝ) ≤ n := by exact_mod_cast z
    have dp : (0 : ℝ) < n * dK K := by positivity
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp, abs_le']
    constructor <;> nlinarith
  calc s.re * x ≤ |s.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |s.re| * Real.log (qv v) := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = _ := mul_comm _ _
theorem rpow_mono {x y : ℝ} (h : x ≤ y) : (qv v : ℝ) ^ x ≤ (qv v : ℝ) ^ y := residueCard_rpow_le h
theorem nat_le (m : ℕ) : (m : ℝ) ≤ (qv v : ℝ) ^ (m : ℝ) :=
  (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le : (m : ℝ) ≤ 2 ^ m).trans two_pow_le
theorem crude_holds₂ : CrudeSatakeBound := by
  intro K _ _ n π hu
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  refine ⟨2 * |D.s.re| + 2 * ((n : ℝ) * n) + 3 * n, fun v α h i => ?_⟩
  set A := |D.s.re|
  have A0 : 0 ≤ A := abs_nonneg _
  have Q0 := q0 (v := v)
  have rp := fun x : ℝ => Real.rpow_pos_of_pos Q0 x
  have E : ∀ j ≤ n, ‖es j α‖ ≤ (qv v : ℝ) ^ (A + (n * n + n : ℝ)) := fun j hj => by
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hj)
    have e := eig π v h D T
    have x := exp_bd D.s (tμ n v (ind T)) (det_tμ T).1 ((det_tμ T).2.trans (Real.one_le_rpow q1 (by positivity)))
    rw [hT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (LocalHarmonicAnalysis.Sph.zero_lt_CT T).le] at e
    have c := LocalHarmonicAnalysis.Sph.zero_lt_CT (v := v) T
    calc ‖es j α‖ = (HeckeFormulaConstant v T)⁻¹ * (HeckeFormulaConstant v T * ‖es j α‖) := by field_simp
      _ ≤ (qv v : ℝ) ^ (n * n + n : ℝ) * (qv v : ℝ) ^ A :=
          mul_le_mul (inv_heckeConstant_le T) (e.trans x) (by positivity) (rp _).le
      _ = _ := by rw [← Real.rpow_add Q0]; ring_nf
  set M := (qv v : ℝ) ^ (A + (n * n + n : ℝ))
  have M1 : 1 ≤ M := Real.one_le_rpow q1 (by positivity)
  constructor
  · refine (root_le α M1 (fun j _ hj => E j hj) i).trans ?_
    calc (n : ℝ) * M ≤ (qv v : ℝ) ^ (n : ℝ) * M := mul_le_mul_of_nonneg_right (nat_le n) (by positivity)
      _ = (qv v : ℝ) ^ (A + (n * n + n : ℝ) + n) := by rw [← Real.rpow_add Q0]; ring_nf
      _ ≤ _ := rpow_mono (by nlinarith)
  · have t1 := det_tμ (v := v) (Finset.univ : Finset (Fin n))
    have ec := eig_cen π v h D
    set t := tμ n v (ind (Finset.univ : Finset (Fin n)))
    have dinv : ‖(t⁻¹).val.det‖ = ‖t.val.det‖⁻¹ := by
      have := congrArg (fun g : GLv (Fin n) v => ‖g.val.det‖) (inv_mul_cancel t)
      simp only [Units.val_mul, det_mul, norm_mul, Units.val_one, det_one, norm_one] at this
      exact eq_inv_of_mul_eq_one_left this
    have dp : 0 < ‖t.val.det‖ := (rp _).trans_le t1.1
    have x := exp_bd D.s t⁻¹
      (by rw [dinv]; exact (Real.rpow_le_one_of_one_le_of_nonpos q1 (by simp)).trans ((one_le_inv₀ dp).2 t1.2))
      (by rw [dinv]; exact (inv_anti₀ (rp _) t1.1).trans (by rw [Real.rpow_neg Q0.le, inv_inv]))
    set c := ‖(HeckeFormulaConstant v (Finset.univ : Finset (Fin n)) : ℂ) * es n α‖
    have cp : 0 < c := by
      by_contra z
      have : c = 0 := le_antisymm (not_lt.1 z) (norm_nonneg _)
      rw [this, _root_.inv_zero] at ec
      exact (norm_pos_iff.2 (Complex.exp_ne_zero _)).ne ec
    have cl : ((qv v : ℝ) ^ A)⁻¹ ≤ c := inv_le_of_inv_le₀ cp (ec ▸ x)
    have cu := heckeConstant_le (v := v) (Finset.univ : Finset (Fin n)) (by simp)
    have ce : c = HeckeFormulaConstant v (Finset.univ : Finset (Fin n)) * ‖es n α‖ := by
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (LocalHarmonicAnalysis.Sph.zero_lt_CT _).le]
    have ep : 0 < ‖es n α‖ := by
      rw [ce] at cp; exact pos_of_mul_pos_right cp (LocalHarmonicAnalysis.Sph.zero_lt_CT _).le
    have en : 1 ≤ (qv v : ℝ) ^ A * (qv v : ℝ) ^ (n * n : ℝ) * ‖es n α‖ := by
      have a1 : 1 ≤ (qv v : ℝ) ^ A * c := by
        rw [← inv_mul_le_iff₀ (rp A), mul_one]; exact cl
      have a2 : c ≤ (qv v : ℝ) ^ (n * n : ℝ) * ‖es n α‖ := ce ▸ mul_le_mul_of_nonneg_right cu (norm_nonneg _)
      calc (1 : ℝ) ≤ (qv v : ℝ) ^ A * c := a1
        _ ≤ (qv v : ℝ) ^ A * ((qv v : ℝ) ^ (n * n : ℝ) * ‖es n α‖) := mul_le_mul_of_nonneg_left a2 (rp A).le
        _ = _ := by ring
    refine (root_inv_le α M1 (fun j hj => E j hj.le) (norm_pos_iff.1 ep) i).trans
      (max_le (Real.one_le_rpow q1 (by positivity)) ?_)
    calc (n : ℝ) * M / ‖es n α‖ ≤ (qv v : ℝ) ^ (n : ℝ) * M * ((qv v : ℝ) ^ A * (qv v : ℝ) ^ (n * n : ℝ)) := by
          rw [div_le_iff₀ ep]
          have := nat_le (v := v) n
          have m0 : 0 ≤ M := by positivity
          calc (n : ℝ) * M ≤ (qv v : ℝ) ^ (n : ℝ) * M := mul_le_mul_of_nonneg_right this m0
            _ = (qv v : ℝ) ^ (n : ℝ) * M * 1 := by ring
            _ ≤ (qv v : ℝ) ^ (n : ℝ) * M * ((qv v : ℝ) ^ A * (qv v : ℝ) ^ (n * n : ℝ) * ‖es n α‖) :=
                mul_le_mul_of_nonneg_left en (mul_nonneg (rp _).le m0)
            _ = _ := by ring
      _ = (qv v : ℝ) ^ (2 * A + 2 * ((n : ℝ) * n) + 2 * n) := by
          simp only [M, ← Real.rpow_add Q0]; ring_nf
      _ ≤ _ := rpow_mono (by nlinarith)
end RankinSelbergTheory.HeckeEigenvalueBound
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.SphericalWhittaker
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL WhittakerFunctionals
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
abbrev HermiteFormIndex (n : ℕ) (v : Pl F) := Σ μ : Fin n → ℕ, HeckeCosetRepresentatives₆ v μ
def hr (i : HermiteFormIndex n v) : GLv (Fin n) v := i.2.1
def dgr (i : HermiteFormIndex n v) : ℕ := ∑ a, i.1 a
theorem her_hr (i : HermiteFormIndex n v) : IsHermiteNormalForm i.1 (hr i) := mem_Hs.1 i.2.2
theorem exists_hermiteForm {g : GLv (Fin n) v} (hg : IsIntegralMatrix₃ v g.val) : ∃ i, (hr i)⁻¹ * g ∈ IntegralGLSubgroup v (Fin n) :=
  let ⟨μ, h, a, b⟩ := exists_isHermiteNormalForm hg; ⟨⟨μ, h, mem_Hs.2 a⟩, b⟩
theorem hermiteForm_unique {i j : HermiteFormIndex n v} (h : (hr i)⁻¹ * hr j ∈ IntegralGLSubgroup v (Fin n)) : i = j := by
  obtain ⟨a, b⟩ := (her_hr i).uniq (her_hr j) h
  obtain ⟨μ, x, hx⟩ := i
  obtain ⟨μ', x', hx'⟩ := j
  obtain rfl : μ = μ' := a
  obtain rfl : x = x' := b
  rfl
theorem norm_det_hermiteForm (i : HermiteFormIndex n v) : ‖(hr i).val.det‖ = (qv v)⁻¹ ^ dgr i := (her_hr i).det
theorem fin_deg (d : ℕ) : {i : HermiteFormIndex n v | dgr i = d}.Finite :=
  Set.Finite.preimage' (f := Sigma.fst) (s := {μ : Fin n → ℕ | ∑ a, μ a = d})
    ((piAntidiag univ d).finite_toSet.subset fun μ h => by simpa using h) fun μ _ =>
      (Set.finite_range (Sigma.mk μ)).subset (by rintro ⟨_, x⟩ rfl; exact ⟨x, rfl⟩)
def HermiteIndicesOfDegree (v : Pl F) (n d : ℕ) : Finset (HermiteFormIndex n v) := (fin_deg d).toFinset
theorem mem_Id {d} {i : HermiteFormIndex n v} : i ∈ HermiteIndicesOfDegree v n d ↔ dgr i = d := by simp [HermiteIndicesOfDegree]
def PermutesCosets {ι : Type} (X : Finset ι) (g : ι → GLv (Fin n) v) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin n), ∃ σ : ι → ι,
  Set.BijOn σ X X ∧ ∀ i ∈ X, (g (σ i))⁻¹ * (k * g i) ∈ IntegralGLSubgroup v (Fin n)
theorem permutesCosets_hermiteIndicesOfDegree (d) : PermutesCosets (HermiteIndicesOfDegree v n d) hr := fun k hk => by
  choose σ hσ using fun i : HermiteFormIndex n v => exists_hermiteForm (g := k * hr i) ((mem_integralGL_iff_norm_det.1 hk).1.mul (her_hr i).int)
  have m : Set.MapsTo σ (HermiteIndicesOfDegree v n d) (HermiteIndicesOfDegree v n d) := fun i hi => by
    have := (mem_integralGL_iff_norm_det.1 (hσ i)).2
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, (mem_integralGL_iff_norm_det.1 hk).2, one_mul, coe_units_inv,
      det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, norm_det_hermiteForm, norm_det_hermiteForm, inv_mul_eq_one₀ (by have := residueCard_pos₃ v; positivity)] at this
    rw [mem_coe, mem_Id] at hi ⊢
    rw [← hi]
    exact pow_right_injective₀ (inv_pos.2 (residueCard_pos₃ v)) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)).ne this
  refine ⟨σ, ((HermiteIndicesOfDegree v n d).finite_toSet.injOn_iff_bijOn_of_mapsTo m).1 fun i _ j _ e => hermiteForm_unique ?_, fun i _ => hσ i⟩
  simpa [e, mul_assoc] using mul_mem (inv_mem (hσ i)) (hσ j)
theorem PermutesCosets.star {ι : Type} {X : Finset ι} {g : ι → GLv (Fin n) v} (h : PermutesCosets X g) : PermutesCosets X fun i => starGL (g i) := fun k hk => by
  obtain ⟨σ, a, b⟩ := h (starGL k) (starGL_mem_integralGLSubgroup.2 hk)
  exact ⟨σ, a, fun i hi => by simpa [starGL_mul, starGL_inv] using starGL_mem_integralGLSubgroup.2 (b i hi)⟩
theorem eig {ρ : Rp (GLv (Fin n) v)} {α} (hs : Smooth ρ.π) (h : HeckeM ρ α) {ι : Type} {X : Finset ι} {g : ι → GLv (Fin n) v}
    (hp : PermutesCosets X g) {y} (hy : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) : ∑ i ∈ X, ρ.π (g i) y = (∑ i ∈ X, iwasawaSphericalFunction α (g i)) • y := by
  obtain ⟨-, z, ⟨A, a1, a2, S, s1, s2⟩, e⟩ := h
  obtain rfl : α = fun a => (qv v : ℂ) ^ (-z a) := funext e
  let D : AD a2.rep (IntegralGLSubgroup v (Fin n)) fun _ => 1 := ⟨fun f => by
    simpa [Subtype.ext_iff, FSmooth] using AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f.1 (a1 f.2), integralGLSubgroup_compact, chr_one _⟩
  obtain ⟨f, hf, rfl⟩ : y ∈ A.map S := s1 ▸ Submodule.mem_top
  obtain ⟨f', e1, e2⟩ : ∃ f' : A, S f' = S f ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f'.1 = f'.1 :=
    ⟨av D ⟨f, hf⟩, map_average_eq_of_forall D (S ∘ₗ A.subtype) fun k hk => by simpa [s2 k f hf] using hy k hk, fun k hk => by
      simpa [Subtype.ext_iff] using smul_action_average D hk ⟨f, hf⟩⟩
  rw [← e1]
  have m : ∑ i ∈ X, rt (g i) f'.1 ∈ A := A.sum_mem fun i _ => a2 _ _ f'.2
  have k1 : ∑ i ∈ X, rt (g i) f'.1 = (∑ i ∈ X, iwasawaSphericalFunction (fun a => (qv v : ℂ) ^ (-z a)) (g i)) • f'.1 := by
    funext x
    rw [ind_fix (a1 m) (fun k hk => funext fun x => ?_), Pi.smul_apply, ind_fix (a1 f'.2) e2 x, smul_comm, sum_smul,
      Finset.sum_apply]
    · congr 1
      exact sum_congr rfl fun i _ => by rw [rt, one_mul, ind_fix (a1 f'.2) e2]
    · obtain ⟨σ, b1, b2⟩ := hp k hk
      simp only [rt, Finset.sum_apply]
      refine sum_nbij σ b1.1 b1.2.1 b1.2.2 fun i hi => ?_
      have := congrFun (e2 _ (b2 i hi)) (x * g (σ i))
      simpa [rt, mul_assoc] using this
  rw [← map_smul, ← k1, map_sum]
  exact sum_congr rfl fun i _ => (s2 _ _ f'.2).symm
theorem tw_gen {G Y V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G Y} {τ : Representation ℂ G V} {c : G →* ℂˣ} (e : Y ≃ₗ[ℂ] V)
    (he : ∀ g x, e (NumberFieldFlath.twR ρ c⁻¹ g x) = τ g (e x)) (g z) : e (ρ g (e.symm z)) = (c g : ℂ) • τ g z := by
  have := he g (e.symm z)
  rw [e.apply_symm_apply, NumberFieldFlath.twistRep_apply₂, map_smul] at this
  rw [← this, smul_smul, MonoidHom.inv_apply, Units.mul_inv, one_smul]
set_option maxHeartbeats 1000000 in
theorem transfer (π : Cusp F (Fin n)) {ι : Type} {X : Finset ι} {g : ι → GLv (Fin n) v} {c : ℂ}
    (h : ∀ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), (π.loc v).π k y = y) → ∑ i ∈ X, (π.loc v).π (g i) y = c • y) {φ} (hφ : φ ∈ π.1)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) (x) : ∑ i ∈ X, φ (x * finitePlaceEmbeddingGL v (g i)) = c * φ x := by
  obtain ⟨D⟩ := NumberFieldFlath.dat π
  obtain ⟨hρ, j, j0, j1', j2'⟩ := HeckeEigenvalueBound.isLoc π v
  obtain ⟨E, ip, hE, P⟩ := D.pk (NumberFieldFlath.isLocalProductRight_finitePlace v)
  have c1 : ∀ k ∈ IntegralGLSubgroup v (Fin n), D.ch (finitePlaceEmbeddingGL v) k = 1 := fun k hk => Units.ext (by simp [NumberFieldFlath.Dat.ch, NumberFieldFlath.tG_eq_zero_of_mem_KA (NumberFieldFlath.jF_mem_KA_of_integral hk)])
  obtain ⟨e, he⟩ := P.iso (π.loc v).Y (NumberFieldFlath.twR (π.loc v).π (D.ch (finitePlaceEmbeddingGL v))⁻¹)
    (NumberFieldFlath.smooth_twistRep integralGLSubgroup_open (fun k hk => by simp [c1 k hk]) hρ.1)
      (NumberFieldFlath.tw_irr hρ.2) (D.i ∘ₗ j.codRestrict _ j1') (fun z => j0 (LinearMap.ext fun y =>
        congrArg Subtype.val (D.inj ((DFunLike.congr_fun z y).trans (map_zero _).symm)))) fun g y => by
      have := D.eqv (finitePlaceEmbeddingGL v g) ⟨_, j1' y⟩
      simp only [← j2'] at this
      show D.i (j.codRestrict _ j1' ((((D.ch (finitePlaceEmbeddingGL v) g)⁻¹ : ℂˣ) : ℂ) • (π.loc v).π g y)) = _
      rw [map_smul, map_smul, show j.codRestrict _ j1' ((π.loc v).π g y) = ⟨_, j1' _⟩ from rfl, this, smul_smul]
      simp [NumberFieldFlath.Dat.ch]; rfl
  obtain ⟨m, b, -, b1, -, b3⟩ := P.basis _ integralGLSubgroup_open
  have key (a) (u) : ∑ i ∈ X, (D.ch (finitePlaceEmbeddingGL v) (g i) : ℂ) • D.E.ρ (finitePlaceEmbeddingGL v (g i)) ((b a).1 u) = c • (b a).1 u := by
    have hh := h (e.symm (b a)) fun k hk => e.injective (by
      have := he k (e.symm (b a))
      simp only [NumberFieldFlath.twistRep_apply₂, c1 k hk, MonoidHom.inv_apply, inv_one, Units.val_one, one_smul, e.apply_symm_apply] at this ⊢
      rw [this]; exact b1 a k hk)
    have e1 (i) := tw_gen e he (g i) (b a)
    have : ∑ i ∈ X, (D.ch (finitePlaceEmbeddingGL v) (g i) : ℂ) • UnitaryMultiplicityRepresentation (NumberFieldFlath.isLocalProductRight_finitePlace v).toGen2 E (ur D.E) (g i) (b a) = c • b a := calc
      _ = ∑ i ∈ X, e ((π.loc v).π (g i) (e.symm (b a))) := Finset.sum_congr rfl fun i _ => (e1 i).symm
      _ = e (∑ i ∈ X, (π.loc v).π (g i) (e.symm (b a))) := (map_sum e _ _).symm
      _ = c • b a := by rw [hh, LinearEquiv.map_smul, e.apply_symm_apply]
    have := congrArg (fun T : JSp E (ur D.E) _ (finitePlaceEmbeddingGL v) => T.1 u) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] at this
    exact this
  have fx := b3 (D.i ⟨φ, hφ⟩) fun k hk => (D.i_K (NumberFieldFlath.jF_mem_KA_of_integral hk) _).symm.trans (congrArg _ (Subtype.ext (hK k hk)))
  have : D.i (∑ i ∈ X, ⟨rt (finitePlaceEmbeddingGL v (g i)) φ, π.rinv _ _ hφ⟩) = D.i (c • ⟨φ, hφ⟩) := by
    rw [map_sum, map_smul, sum_congr rfl fun i _ => D.eqv _ ⟨φ, hφ⟩, ← fx]
    simp only [map_sum, smul_sum]
    rw [sum_comm]; exact sum_congr rfl fun a _ => key a _
  simpa [rt] using congrFun (congrArg Subtype.val (D.inj this)) x
theorem hasSum_HI (x : Fin n → ℂ) (h : ∀ a : Fin n, qv v ^ (n - 1 - a) * ‖x a‖ < 1) :
    Summable (fun i : HermiteFormIndex n v => ‖∏ a, x a ^ i.1 a‖) ∧
    HasSum (fun i : HermiteFormIndex n v => ∏ a, x a ^ i.1 a) (∏ a : Fin n, (1 - (qv v : ℂ) ^ (n - 1 - a) * x a)⁻¹) := by
  have q := residueCard_pos₃ v
  have g (x : Fin n → ℂ) (h : ∀ a, ‖x a‖ < 1) : HasSum (fun μ : Fin n → ℕ => ∏ a, x a ^ μ a) (∏ a, (1 - x a)⁻¹) :=
    by simpa only [tsum_geometric_of_norm_lt_one (h _)] using (SymplecticTransfer.AbstractUnfolding.hasSum_pi (A := fun a (m : ℕ) => x a ^ m) fun a => summable_geometric_of_norm_lt_one (h a))
  have c (μ : Fin n → ℕ) : (Fintype.card (HeckeCosetRepresentatives₆ v μ) : ℂ) = ∏ a : Fin n, ((qv v : ℂ) ^ (n - 1 - a)) ^ μ a := by
    rw [Fintype.card_coe]; exact_mod_cast congrArg Complex.ofReal (card_Hs μ)
  have s : Summable fun i : HermiteFormIndex n v => ‖∏ a, x a ^ i.1 a‖ := by
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun _ => .of_finite, ?_⟩
    refine ((g (fun a => (qv v : ℂ) ^ (n - 1 - a) * x a) fun a => by simpa [abs_of_pos q] using h a).summable.norm).congr fun μ => ?_
    simp only [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_pow, prod_mul_distrib, norm_mul, ← c, Complex.norm_natCast]
  refine ⟨s, HasSum.of_sigma (fun μ => hasSum_fintype _) ?_ s.of_norm.hasSum.cauchySeq⟩
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_pow, prod_mul_distrib, c] using
    g (fun a => (qv v : ℂ) ^ (n - 1 - a) * x a) fun a => by simpa [abs_of_pos q] using h a
end RankinSelbergTheory.SphericalWhittaker
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.SphericalWhittaker
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def qc (v : Pl F) (n : ℕ) (a : Fin n) : ℝ := qv v ^ (-(((n : ℝ) - 1) / 2 - (a : ℕ)))
theorem sphericalFunction_hermiteForm (α : Fin n → ℂ) (i : HermiteFormIndex n v) : iwasawaSphericalFunction α (hr i) = ∏ a, ((qc v n a : ℂ) * α a) ^ i.1 a := by
  obtain ⟨u, a, e⟩ := (her_hr i).dec
  rw [e, show u * tμ n v (fun a => (i.1 a : ℤ)) = u * tμ n v (fun a => (i.1 a : ℤ)) * 1 by rw [mul_one],
    (isPhi_iwasawaSphericalFunction α) u _ 1 (one_mem _) a, δnh, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun b _ => ?_
  rw [mul_pow, zpow_natCast, qc, Int.cast_natCast, Real.rpow_mul (residueCard_pos₃ v).le, Real.rpow_natCast]; push_cast; rfl
theorem qc_mul (a : Fin n) : qv v ^ (n - 1 - (a : ℕ)) * qc v n a = qv v ^ (((n : ℝ) - 1) / 2) := by
  have := a.2
  rw [qc, ← Real.rpow_natCast, ← Real.rpow_add (residueCard_pos₃ v)]
  congr 1; push_cast [Nat.cast_sub (show a.val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]; ring
theorem sph_sum (α : Fin n → ℂ) (X : ℂ) (h : ∀ a, qv v ^ (((n : ℝ) - 1) / 2) * ‖α a * X‖ < 1) :
    Summable (fun i : HermiteFormIndex n v => ‖iwasawaSphericalFunction α (hr i) * X ^ dgr i‖) ∧
    HasSum (fun i : HermiteFormIndex n v => iwasawaSphericalFunction α (hr i) * X ^ dgr i)
      (∏ a, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * X))⁻¹) := by
  have q := residueCard_pos₃ v
  have e (i : HermiteFormIndex n v) : iwasawaSphericalFunction α (hr i) * X ^ dgr i = ∏ a, ((qc v n a : ℂ) * α a * X) ^ i.1 a := by
    rw [sphericalFunction_hermiteForm, dgr, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]; simp only [mul_pow]
  simp only [e]
  have k (a : Fin n) : (qv v : ℂ) ^ (n - 1 - (a : ℕ)) * ((qc v n a : ℂ) * α a * X) =
      ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * X) := by
    rw [← qc_mul a]; push_cast; ring
  obtain ⟨s1, s2⟩ := hasSum_HI (v := v) (fun a => (qc v n a : ℂ) * α a * X) fun a => by
    have := congrArg (‖·‖) (k a)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg q.le] at this
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos q _).le]; exact h a
  exact ⟨s1, by simpa only [k] using s2⟩
end RankinSelbergTheory.SphericalWhittaker
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def od (x : GLv (Fin n) v) : ℕ := Classical.epsilon fun d : ℕ => ‖x.val.det‖ = (qv v)⁻¹ ^ d
def UnramifiedKernel₂ (v : Pl F) (n : ℕ) (X : ℂ) (x : GLv (Fin n) v) : ℂ := if IsIntegralMatrix₃ v x.val then X ^ od x else 0
theorem od_eq_dgr {x : GLv (Fin n) v} {i : HermiteFormIndex n v} (h : (hr i)⁻¹ * x ∈ IntegralGLSubgroup v (Fin n)) : od x = dgr i := by
  have e : ‖x.val.det‖ = (qv v)⁻¹ ^ dgr i := by
    have := (mem_integralGL_iff_norm_det.1 h).2
    rw [Units.val_mul, det_mul, norm_mul, coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, norm_det_hermiteForm,
      inv_mul_eq_one₀ (by have := residueCard_pos₃ v; positivity)] at this
    exact this.symm
  have := Classical.epsilon_spec (p := fun d : ℕ => ‖x.val.det‖ = (qv v)⁻¹ ^ d) ⟨_, e⟩
  exact pow_right_injective₀ (inv_pos.2 (residueCard_pos₃ v)) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)).ne (this.symm.trans e)
theorem intM_hr_mul (i : HermiteFormIndex n v) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : IsIntegralMatrix₃ v (hr i * k).val := by
  rw [Units.val_mul]; exact (her_hr i).int.mul (mem_integralGL_iff_norm_det.1 hk).1
theorem hasSum_Wu (X : ℂ) (x : GLv (Fin n) v) :
    HasSum (fun i : HermiteFormIndex n v => if (hr i)⁻¹ * x ∈ IntegralGLSubgroup v (Fin n) then X ^ dgr i else 0) (UnramifiedKernel₂ v n X x) := by
  by_cases h : IsIntegralMatrix₃ v x.val
  · obtain ⟨i, hi⟩ := exists_hermiteForm h
    rw [UnramifiedKernel₂, if_pos h, od_eq_dgr hi]
    convert hasSum_ite_eq i (X ^ dgr i) using 1
    ext j; by_cases e : j = i
    · simp [e, hi]
    · have : (hr j)⁻¹ * x ∉ IntegralGLSubgroup v (Fin n) := fun hj => e (hermiteForm_unique (by
        simpa [mul_assoc] using mul_mem hj (inv_mem hi)))
      simp [e, this]
  · rw [UnramifiedKernel₂, if_neg h]
    convert hasSum_zero with i
    rw [if_neg fun hi => h (by simpa [mul_assoc] using intM_hr_mul i hi)]
end RankinSelbergTheory.E5
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem sphericalFunction_starGL (α : Fin n → ℂ) (h : GLv (Fin n) v) :
    iwasawaSphericalFunction α (starGL h) = iwasawaSphericalFunction (fun a => (α a.rev)⁻¹) h := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL h
  rw [starGL_mul, starGL_mul, starGL_tμ, (isPhi_iwasawaSphericalFunction α) _ _ _ (starGL_mem_integralGLSubgroup.2 hk) hu.star, (isPhi_iwasawaSphericalFunction _) _ _ _ hk hu]
  have d : δnh v (fun i => -μ (Fin.rev i)) = δnh v μ := by
    rw [LC.δnh_eq, LC.δnh_eq, ← Equiv.sum_comp Fin.revPerm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [Nat.cast_sub i.2]; push_cast; ring
  rw [d, ← Equiv.prod_comp Fin.revPerm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [_root_.zpow_neg, _root_.inv_zpow]
theorem sum_left {ι : Type} {X : Finset ι} {g : ι → GLv (Fin n) v} (hp : PermutesCosets X g) {f : GLv (Fin n) v → ℂ}
    (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ x, f (x * k) = f x) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ∑ i ∈ X, f (k * g i) = ∑ i ∈ X, f (g i) := by
  obtain ⟨σ, b, e⟩ := hp k hk
  refine Finset.sum_nbij σ b.1 b.2.1 b.2.2 fun i hi => ?_
  rw [show k * g i = g (σ i) * ((g (σ i))⁻¹ * (k * g i)) by group, hf _ (e i hi)]
theorem sum_sphericalFunction_invTranspose (α : Fin n → ℂ) (d : ℕ) : ∑ i ∈ HermiteIndicesOfDegree v n d, iwasawaSphericalFunction α (invTranspose (hr i)) =
    ∑ i ∈ HermiteIndicesOfDegree v n d, iwasawaSphericalFunction (fun a => (α a.rev)⁻¹) (hr i) := by
  have e (h : GLv (Fin n) v) : invTranspose h = Jn n (Fv F v) * starGL h * Jn n (Fv F v) := by
    rw [starGL_eq, ← mul_assoc, ← mul_assoc, Jn_mul_self_eq_one, one_mul, mul_assoc, Jn_mul_self_eq_one, mul_one]
  have r := (isPhi_iwasawaSphericalFunction (F := F) (v := v) α).right
  simp only [e, r _ Jn_mem_integralGL]
  rw [sum_left (permutesCosets_hermiteIndicesOfDegree (v := v) d).star (fun k hk x => r k hk x) Jn_mem_integralGL]
  simp only [sphericalFunction_starGL]
end RankinSelbergTheory.E5
end
end
section

open NumberField Matrix Filter Topology Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.E5
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem localInvTranspose_mul (a b : GLv (Fin n) v) : invTranspose (a * b) = invTranspose a * invTranspose b := Units.ext (by simp [invTranspose, Matrix.mul_inv_rev])
theorem localInvTranspose_localInvTranspose (a : GLv (Fin n) v) : invTranspose (invTranspose a) = a := Units.ext (by simp [invTranspose])
theorem localInvTranspose_inv (a : GLv (Fin n) v) : invTranspose a⁻¹ = (invTranspose a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← localInvTranspose_mul, inv_mul_cancel]; exact Units.ext (by simp [invTranspose])
theorem invT_mem_integralGL_iff {k : GLv (Fin n) v} : invTranspose k ∈ IntegralGLSubgroup v (Fin n) ↔ k ∈ IntegralGLSubgroup v (Fin n) :=
  ⟨fun h => by simpa [localInvTranspose_localInvTranspose] using inverseTranspose_mem_integralGL₂ h, inverseTranspose_mem_integralGL₂⟩
theorem PermutesCosets₂.iT {ι : Type} {X : Finset ι} {g : ι → GLv (Fin n) v} (h : PermutesCosets X g) : PermutesCosets X fun i => invTranspose (g i) := fun k hk => by
  obtain ⟨σ, a, b⟩ := h (invTranspose k) (inverseTranspose_mem_integralGL₂ hk)
  exact ⟨σ, a, fun i hi => by simpa [localInvTranspose_mul, localInvTranspose_inv, localInvTranspose_localInvTranspose] using inverseTranspose_mem_integralGL₂ (b i hi)⟩
theorem fib_eq {f g : HermiteFormIndex n v → ℂ} (hf : Summable f) (hg : Summable g)
    (h : ∀ d, ∑ i ∈ HermiteIndicesOfDegree v n d, f i = ∑ i ∈ HermiteIndicesOfDegree v n d, g i) : ∑' i, f i = ∑' i, g i := by
  have k (f : HermiteFormIndex n v → ℂ) (hf : Summable f) : ∑' i, f i = ∑' d, ∑ i ∈ HermiteIndicesOfDegree v n d, f i := by
    rw [← (hf.hasSum.tsum_fiberwise dgr).tsum_eq]
    refine tsum_congr fun d => ?_
    rw [← Finset.tsum_subtype (HermiteIndicesOfDegree v n d) f]
    exact tsum_congr_set_coe f (by ext i; simp [mem_Id])
  rw [k f hf, k g hg]; simp only [h]
theorem countable_HI : Countable (HermiteFormIndex n v) := inferInstance
variable (π : Cusp F (Fin n)) {α : Fin n → ℂ} (hα : HeckeM (π.loc v) α) {φ} (hφ : φ ∈ π.1)
  (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C)
include hα hφ hK hC
theorem eig_gen {g : HermiteFormIndex n v → GLv (Fin n) v} (hp : ∀ d, PermutesCosets (HermiteIndicesOfDegree v n d) g) (X : ℂ) {sv : HermiteFormIndex n v → ℂ}
    (hsd : ∀ d, ∑ i ∈ HermiteIndicesOfDegree v n d, iwasawaSphericalFunction α (g i) = ∑ i ∈ HermiteIndicesOfDegree v n d, sv i)
    (hs : Summable fun i : HermiteFormIndex n v => ‖X ^ dgr i‖) {t : ℂ} (ht : HasSum (fun i => sv i * X ^ dgr i) t) (x : AutomorphicRepresentationsGL.GA F (Fin n)) :
    HasSum (fun i => X ^ dgr i * φ (x * finitePlaceEmbeddingGL v (g i))) (t * φ x) := by
  have sm := (HeckeEigenvalueBound.isLoc π v).1.1
  have e (d) : ∑ i ∈ HermiteIndicesOfDegree v n d, φ (x * finitePlaceEmbeddingGL v (g i)) = (∑ i ∈ HermiteIndicesOfDegree v n d, iwasawaSphericalFunction α (g i)) * φ x :=
    transfer π (fun y hy => eig sm hα (hp d) hy) hφ hK x
  have s1 : Summable fun i => X ^ dgr i * φ (x * finitePlaceEmbeddingGL v (g i)) :=
    (hs.mul_right C).of_norm_bounded fun i => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine s1.hasSum_iff.2 ((fib_eq s1 (ht.summable.mul_right (φ x)) fun d => ?_).trans (ht.mul_right _).tsum_eq)
  have l : ∑ i ∈ HermiteIndicesOfDegree v n d, X ^ dgr i * φ (x * finitePlaceEmbeddingGL v (g i)) = X ^ d * ∑ i ∈ HermiteIndicesOfDegree v n d, φ (x * finitePlaceEmbeddingGL v (g i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [mem_Id.1 hi]
  have r : ∑ i ∈ HermiteIndicesOfDegree v n d, sv i * X ^ dgr i * φ x = X ^ d * ((∑ i ∈ HermiteIndicesOfDegree v n d, sv i) * φ x) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [mem_Id.1 hi]; ring
  rw [l, r, e, hsd]
theorem exp_unr (X : ℂ) (h1 : ∀ a : Fin n, qv v ^ (n - 1 - (a : ℕ)) * ‖X‖ < 1)
    (h2 : ∀ a, qv v ^ (((n : ℝ) - 1) / 2) * ‖α a * X‖ < 1) :
    Exp v (UnramifiedKernel₂ v n X) (∑' i : HermiteFormIndex n v, ‖X ^ dgr i‖) φ (∏ a, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (α a * X))⁻¹) := by
  have hs : Summable fun i : HermiteFormIndex n v => ‖X ^ dgr i‖ := by
    have := (hasSum_HI (v := v) (fun _ => (‖X‖ : ℂ)) fun a => by simpa using h1 a).1
    simpa [dgr, Finset.prod_pow_eq_pow_sum] using this
  exact ⟨HermiteFormIndex n v, inferInstance, fun i => X ^ dgr i, hr, hasSum_Wu X, hs, le_rfl, fun k hk x => by
    simpa [rt] using congrFun (hK k hk) x, eig_gen π hα hφ hK hC (fun d => permutesCosets_hermiteIndicesOfDegree d) X (fun d => rfl) hs (sph_sum α X h2).2⟩
theorem unramifiedDualKernel_expansion (X : ℂ) (h1 : ∀ a : Fin n, qv v ^ (n - 1 - (a : ℕ)) * ‖X‖ < 1)
    (h2 : ∀ a : Fin n, qv v ^ (((n : ℝ) - 1) / 2) * ‖(α a.rev)⁻¹ * X‖ < 1) :
    Exp v (fun x => UnramifiedKernel₂ v n X (invTranspose x)) (∑' i : HermiteFormIndex n v, ‖X ^ dgr i‖) φ
      (∏ a : Fin n, (1 - ((qv v ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * ((α a.rev)⁻¹ * X))⁻¹) := by
  have hs : Summable fun i : HermiteFormIndex n v => ‖X ^ dgr i‖ := by
    have := (hasSum_HI (v := v) (fun _ => (‖X‖ : ℂ)) fun a => by simpa using h1 a).1
    simpa [dgr, Finset.prod_pow_eq_pow_sum] using this
  refine ⟨HermiteFormIndex n v, inferInstance, fun i => X ^ dgr i, fun i => invTranspose (hr i), fun x => ?_, hs, le_rfl, fun k hk x => by
    simpa [rt] using congrFun (hK k hk) x, eig_gen π hα hφ hK hC (fun d => PermutesCosets₂.iT (permutesCosets_hermiteIndicesOfDegree d)) X (sum_sphericalFunction_invTranspose α) hs (sph_sum (v := v) _ X h2).2⟩
  convert hasSum_Wu X (invTranspose x) using 2 with i
  simp only []
  congr 1; apply propext
  rw [show (hr i)⁻¹ * invTranspose x = invTranspose ((invTranspose (hr i))⁻¹ * x) by rw [localInvTranspose_mul, localInvTranspose_inv, localInvTranspose_localInvTranspose], invT_mem_integralGL_iff]
end RankinSelbergTheory.E5
end
end

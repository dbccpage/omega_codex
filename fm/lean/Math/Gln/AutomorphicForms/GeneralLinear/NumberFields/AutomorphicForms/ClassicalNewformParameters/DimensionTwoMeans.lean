import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.UnramifiedCharacters
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers

open Complex MeasureTheory Matrix Finset
open QuaternionForms.Ram
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.LiConductorTable

structure Tri {G : Type} [Group G] [TopologicalSpace G] (f δ S : G → ℂ) (m : ℕ) : Prop where
  hf : IsChar 2 f
  hδ : IsChar 1 δ
  hS : IsChar (m + 1) S
  sq : ∀ g, f (g ^ 2) = f g ^ 2 - 2 * δ g
  sym : ∀ g x y, f g = x + y → f (g ^ 2) = x ^ 2 + y ^ 2 → S g = ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i)

theorem trace_sq (A : Matrix (Fin 2) (Fin 2) ℂ) : (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp [pow_two, trace_fin_two, det_fin_two, mul_apply]; ring

theorem Tri.comp {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {f δ S : G → ℂ} {m} (h : Tri f δ S m) (q : H →* G) (c : Continuous q) :
    Tri (f ∘ q) (δ ∘ q) (S ∘ q) m :=
  ⟨h.hf.comp q c, h.hδ.comp q c, h.hS.comp q c, fun g => by simp [h.sq], fun g x y a b => h.sym _ x y a (by simpa using b)⟩

theorem exists_tri {G : Type} [Group G] [TopologicalSpace G] {f : G → ℂ} (h : IsChar 2 f) (m : ℕ) : ∃ δ S, Tri f δ S m := by
  obtain ⟨S, a, b⟩ := Automorphic.Curve.exists_symmetric h m
  obtain ⟨ρ, c, e⟩ := Automorphic.isChar_iff.1 h
  refine ⟨fun g => (ρ g).1.det, S, h, Automorphic.isChar_one_iff.2 ⟨(continuous_subtype_val.comp c).matrix_det, fun g => CStarRing.norm_of_mem_unitary (det_of_mem_unitary (ρ g).2),
    fun g k => by simp⟩, a, fun g => ?_, b⟩
  rw [← e, ← e, map_pow, ← trace_sq]; rfl

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace D] [BorelSpace D] [T2Space D] {J : Subgroup D} (hJ : IsCompact (J : Set D))
  {d m : ℕ} {f δ S : D → ℂ}
include hJ

theorem proj (ρ : D →* unitaryGroup (Fin d) ℂ) (c : Continuous ρ) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, P.trace = ∫ τ, (ρ τ).1.trace ∂prob J ∧ P * P = P ∧ ∀ σ ∈ J, (ρ σ).1 * P = P := by
  have int (i k) : Integrable (fun τ => (ρ τ).1 i k) (prob J) := integrable_prob hJ ((continuous_subtype_val.comp c).matrix_elem i k)
  let P : Matrix (Fin d) (Fin d) ℂ := of fun i k => ∫ τ, (ρ τ).1 i k ∂prob J
  have l : ∀ σ ∈ J, (ρ σ).1 * P = P := fun σ m => by
    ext i k
    simp only [P, mul_apply, of_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (int j k).const_mul _, ← integral_prob_mul_left hJ m fun τ => (ρ τ).1 i k]
    simp [mul_apply]
  refine ⟨P, by simp only [P, trace, Matrix.diag, of_apply, integral_finsetSum _ fun i _ => int i i], ?_, l⟩
  ext i k
  have : (P * P) i k = ∫ τ, ((ρ τ).1 * P) i k ∂prob J := by
    simp only [mul_apply, integral_finsetSum _ fun j _ => (int i j).mul_const (P j k), integral_mul_const]; rfl
  rw [this, integral_congr_ae ((ae_prob hJ).mono fun τ m => congrArg (· i k) (l τ m))]
  simp

theorem mean_nonneg (h : IsChar d f) : 0 ≤ (∫ τ, f τ ∂prob J).re := by
  obtain ⟨ρ, c, e⟩ := Automorphic.isChar_iff.1 h
  obtain ⟨P, a, b, -⟩ := proj hJ ρ c
  have : IsIdempotentElem P.toLin' := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, b]
  simp only [e] at a
  rw [← a, ← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ this).trace]
  simp

theorem mean_congr {g : D → ℂ} (c : Continuous g) (h : ∀ σ ∈ J, f σ = 1 + g σ) : ∫ τ, f τ ∂prob J = 1 + ∫ τ, g τ ∂prob J := by
  rw [integral_congr_ae ((ae_prob hJ).mono h), integral_add (integrable_const _) (integrable_prob hJ c)]; simp

theorem Tri.fix (h : Tri f δ S m) (n : ∫ τ, f τ ∂prob J ≠ 0) : ∀ σ ∈ J, f σ = 1 + δ σ := fun σ k => by
  obtain ⟨ρ, c, e⟩ := Automorphic.isChar_iff.1 h.hf
  obtain ⟨P, a, -, b⟩ := proj hJ ρ c
  have z : ((ρ σ).1 - 1).det = 0 := by
    by_contra z
    have := ((isUnit_iff_isUnit_det _).2 (Ne.isUnit z)).mul_right_eq_zero.1 (show ((ρ σ).1 - 1) * P = 0 by rw [sub_mul, b σ k, one_mul, sub_self])
    exact n (by simp only [← e, ← a, this, trace_zero])
  have s := h.sq σ
  rw [← e, map_pow, SubmonoidClass.coe_pow, trace_sq, e] at s
  have t := e σ
  simp [det_fin_two, trace_fin_two] at z s t
  linear_combination s - t - z

theorem Tri.sum (h : Tri f δ S m) (n : ∫ τ, f τ ∂prob J ≠ 0) : ∀ σ ∈ J, S σ = 1 + ∑ i ∈ range m, δ σ ^ (i + 1) := fun σ k => by
  rw [h.sym σ (δ σ) 1 (by rw [h.fix hJ n σ k, add_comm]) (by rw [h.sq, h.fix hJ n σ k]; ring), sum_range_succ', add_comm]; simp

theorem Tri.one_le (h : Tri f δ S m) (n : ∫ τ, f τ ∂prob J ≠ 0) : 1 ≤ (∫ τ, S τ ∂prob J).re := by
  have c := h.hδ.continuous
  have k (m : ℕ) : IsChar m fun σ => ∑ i ∈ range m, δ σ ^ (i + 1) := by
    induction m with
    | zero => simpa using Automorphic.isChar_const (G := D) 0
    | succ m a =>
      simp only [sum_range_succ]
      exact a.add (Automorphic.isChar_one_iff.2 ⟨by fun_prop, fun g => by simp [h.hδ.norm_eq], fun g k => by rw [h.hδ.map_mul, mul_pow]⟩)
  rw [mean_congr hJ (k m).continuous (h.sum hJ n)]
  simpa using mean_nonneg hJ (k m)

theorem Tri.det_le (h : Tri f δ S m) : (δ 1 - ∫ τ, δ τ ∂prob J).re ≤ (f 1 - ∫ τ, f τ ∂prob J).re := by
  have := mean_nonneg hJ h.hδ
  rw [h.hδ.map_one, h.hf.map_one]
  by_cases n : ∫ τ, f τ ∂prob J = 0
  · simp [n]; linarith
  · simp [mean_congr hJ h.hδ.continuous (h.fix hJ n)]; linarith

theorem Tri.sym_le (h : Tri f δ S m) (hm : 1 ≤ m) : (S 1 - ∫ τ, S τ ∂prob J).re ≤ m * (f 1 - ∫ τ, f τ ∂prob J).re := by
  have := mean_nonneg hJ h.hS
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [h.hS.map_one, h.hf.map_one]
  by_cases n : ∫ τ, f τ ∂prob J = 0
  · simp [n]; linarith
  have := h.one_le hJ n
  by_cases z : ∫ τ, δ τ ∂prob J = 0
  · simp [mean_congr hJ h.hδ.continuous (h.fix hJ n), z]; linarith
  have o : ∀ σ ∈ J, δ σ = 1 := fun σ k => mul_right_cancel₀ z (by
    rw [one_mul, ← integral_const_mul, ← integral_prob_mul_left hJ k δ]; simp only [h.hδ.map_mul])
  rw [mean_congr hJ (g := fun _ => m) continuous_const fun σ k => by simp [h.sum hJ n σ k, o σ k],
    mean_congr hJ (f := f) (g := fun _ => 1) continuous_const fun σ k => by rw [h.fix hJ n σ k, o σ k]]
  simp; linarith

end GeneralLinearForms.ClassicalNewforms.LiConductorTable

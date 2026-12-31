import Gln.GaussianModel.Cohomology.Motive.CorrespondenceLaws
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace
variable {k R S : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] {X Y Z W : Variety k} [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] [Z.Projective] [Z.IsSmooth] [W.Projective] [W.IsSmooth] (e : R →ₒ[k] S)

namespace CorrespondenceSpace
variable (φ : CorrespondenceSpace X Y R) (x : ClassSpace X R)

@[simp] theorem map_app : map e.alg (app φ x) = app (map e.alg φ) (map e.alg x) := by simp [app_def]
@[simp] theorem map_comp (ψ : CorrespondenceSpace Y Z R) : map e.alg (ψ ⊚ φ) = map e.alg ψ ⊚ map e.alg φ := by simp [comp_def]
@[simp] theorem map_transpose : map e.alg φᵀ = (map e.alg φ)ᵀ := by simp [transpose_def]
@[simp] theorem trace_map (φ : CorrespondenceSpace X X R) : trace (map e.alg φ) = trace φ := by rw [trace_def, ← map_pull, chi_map, trace_def]
@[simp] theorem map_mult : map e.alg (mult x) = mult (map e.alg x) := by simp [mult_def]
@[simp] theorem map_Δ : map e.alg (Δ X) = Δ X := by simp [Δ_def]
@[simp] theorem map_graph (f : Map X Y) [f.Linear] : map e.alg (graph f) = graph f := by simp [graph]
@[simp] theorem map_tensor (ψ : CorrespondenceSpace Z W R) : map e.alg (φ ⊛ ψ) = map e.alg φ ⊛ map e.alg ψ := by simp [tensor_def]

theorem _root_.GaussianCohomology.IsProj.map {p : CorrespondenceSpace X X R} (h : IsProj p) (e : R →ₒ[k] S) : IsProj (map e.alg p) :=
  ⟨by rw [← map_comp, h.idem], by rw [← map_transpose, h.symm]⟩

theorem exists_norm_push_mul_le (f : Map W X) (g : Map W Y) (h : Map W Z) [f.Linear] [g.Linear] [h.Linear] :
    ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (x : ClassSpace X R) (y : ClassSpace Y R), ‖push h (pull f x * pull g y)‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨a, _, ha⟩ := exists_norm_pull_le f
  obtain ⟨b, _, hb⟩ := exists_norm_pull_le g
  obtain ⟨c, _, hc⟩ := exists_norm_push_le h
  obtain ⟨d, _, hd⟩ := exists_norm_mul_le W
  refine ⟨a * b * c * d, by positivity, fun R _ _ x y => ?_⟩
  grw [hc, hd, ha, hb]; linarith

variable (X Y Z)
theorem exists_norm_app_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (φ : CorrespondenceSpace X Y R) x, ‖app φ x‖ ≤ C * ‖φ‖ * ‖x‖ := by
  simpa only [app_def, pull_id] using exists_norm_push_mul_le (.id _) (X.fst Y) (X.snd Y)
theorem exists_norm_comp_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (ψ : CorrespondenceSpace Y Z R) (φ : CorrespondenceSpace X Y R), ‖ψ ⊚ φ‖ ≤ C * ‖ψ‖ * ‖φ‖ := by
  simp only [comp_def]; apply exists_norm_push_mul_le
theorem exists_norm_transpose_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [OpField R] [Algebra k R] (φ : CorrespondenceSpace X Y R), ‖φᵀ‖ ≤ C * ‖φ‖ :=
  (exists_norm_pull_le ((Y.snd X).pair (Y.fst X))).imp fun _ h => ⟨h.1, fun R _ _ φ => transpose_def φ ▸ h.2 R φ⟩

end CorrespondenceSpace

namespace ClassSpace

noncomputable def logLine (g : X.G) : ClassSpace X R := chern g 1

theorem chern_eq_mul (g : X.G) (x : ClassSpace X R) : chern g x = logLine g * x := by
  simpa [logLine, mul_comm] using (comm_chern (mulL X R x) (mul_twist g x) 1).symm

theorem chern_pow_eq_mul (g : X.G) (n : ℕ) (x : ClassSpace X R) : (chern g ^ n : ClassSpace X R →L[ℝ] _) x = logLine g ^ n * x := by
  induction n <;> simp [pow_succ', chern_eq_mul, mul_assoc, *]

@[simp] theorem pull_logLine (f : Map Y X) [f.Linear] (g : X.G) : pull f (logLine g : ClassSpace X R) = logLine (f.deg g) := by simp [logLine]
@[simp] theorem map_logLine (g : X.G) : map e.alg (logLine g) = logLine g := by simp [logLine, comm_chern _ (map_twist e.alg g)]
theorem logLine_add (g h : X.G) : (logLine (g + h) : ClassSpace X R) = logLine g + logLine h := by simp [logLine]
theorem logLine_nsmul (n : ℕ) (g : X.G) : (logLine (n • g) : ClassSpace X R) = (n : ℝ) • logLine g := by simp [logLine, chern_nsmul]

theorem logLine_prod (g : X.G) (h : Y.G) : logLine (X := X.prod Y) (g, h) = (logLine g : ClassSpace X R) ⊠ 1 + 1 ⊠ logLine h := by
  simp only [cross_eq_mul, pull_one, mul_one, one_mul, pull_logLine, ← logLine_add]
  exact congrArg _ (Prod.ext (add_zero g).symm (zero_add h).symm)

theorem dvd_logLine (g : X.G) : 1 - twist (-g) 1 ∣ (logLine g : ClassSpace X R) := by
  obtain ⟨u, e, -⟩ := exists_unit_chern (R := R) g
  exact ⟨u.1 1, by simp [logLine, e, sub_mul, twist_mul]⟩

end ClassSpace

theorem CorrespondenceSpace.mult_logLine_comp (g : Y.G) (φ : CorrespondenceSpace X Y R) : mult (logLine g) ⊚ φ = chern (X := X.prod Y) (0, g) φ := by
  rw [mult_comp, pull_logLine, ← chern_eq_mul]; rfl

end GaussianCohomology

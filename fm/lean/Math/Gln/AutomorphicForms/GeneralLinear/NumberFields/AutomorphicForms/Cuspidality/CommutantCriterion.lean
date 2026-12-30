import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
namespace Ten
theorem proj_iso' {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (h1 : P * P = P) (h2 : Pᴴ = P) : ∃ (e : ℕ) (V : Matrix ι (Fin e) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let f := (Fintype.equivFin ι).symm
  obtain ⟨e, V, v1, v2⟩ := proj_iso (P := P.submatrix f f) ⟨(submatrix_mul_equiv ..).trans (by rw [h1]), (conjTranspose_submatrix ..).trans (by rw [h2])⟩
  refine ⟨e, V.submatrix f.symm (Equiv.refl _), ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, v1]; rfl
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, v2]; simp

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
theorem powerCharacter_eq_trace (b k) (ρ : Param Γ n) (g) : pw b k ρ g = (proj b k n * tensorPower k (ρ g).val).trace := (trace_proj_mul_tensorPower _).symm

theorem exists_param_range_proj (b k) (ρ : Param Γ n) : ∃ (e : ℕ) (σ : Param Γ e) (V : Matrix (Fin k → Fin n) (Fin e) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = proj b k n ∧ trc σ = pw b k ρ ∧
    ∀ g, tensorPower k (ρ g).val * V = V * (σ g).val ∧ Vᴴ * tensorPower k (ρ g).val = (σ g).val * Vᴴ := by
  obtain ⟨e, V, v1, v2⟩ := proj_iso' (proj_proj (b := b) (k := k) (n := n)) proj_conjTranspose
  have l : ∀ X : ComplexSquareMatrix₅ n, tensorPower k X * V = V * (Vᴴ * tensorPower k X * V) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, v2, (commute_proj_tensorPower X).eq, ← v2, Matrix.mul_assoc, Matrix.mul_assoc, v1, Matrix.mul_one]
  have r : ∀ X : ComplexSquareMatrix₅ n, Vᴴ * tensorPower k X = Vᴴ * tensorPower k X * V * Vᴴ := fun X => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, v2, ← (commute_proj_tensorPower X).eq, ← v2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v1, Matrix.one_mul]
  have mul : ∀ X Y : ComplexSquareMatrix₅ n, Vᴴ * tensorPower k X * V * (Vᴴ * tensorPower k Y * V) = Vᴴ * tensorPower k (X * Y) * V := fun X Y => by
    rw [Matrix.mul_assoc (Vᴴ * _), ← l, map_mul]; simp only [Matrix.mul_assoc]
  have mem : ∀ g, Vᴴ * tensorPower k (ρ g).val * V ∈ unitaryGroup (Fin e) ℂ := fun g => by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Vᴴ, conjTranspose_tensorPower, mul, ← star_eq_conjTranspose, (ρ g).2.1, map_one, Matrix.mul_one, v1]
  refine ⟨e, ⟨⟨⟨fun g => ⟨_, mem g⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, ?_⟩, V, v1, v2, funext fun g => ?_, fun g => ⟨l _, r _⟩⟩
  · simp [v1]
  · exact (by rw [map_mul ρ]; rfl : Vᴴ * tensorPower k (ρ (a * b)).val * V = Vᴴ * tensorPower k ((ρ a).val * (ρ b).val) * V).trans (mul _ _).symm
  · exact ((continuous_const.matrix_mul (continuous_tensorPower.comp (continuous_subtype_val.comp ρ.continuous))).matrix_mul continuous_const).subtype_mk _
  · rw [powerCharacter_eq_trace, ← v2, Matrix.mul_assoc V, trace_mul_comm V]; rfl
end Ten
open Ten

theorem s_tensor (c : St_char) : St_tensor := by
  refine ⟨fun b k n => ⟨proj_star, fun X => ⟨commute_proj_tensorPower X, proj_der X⟩⟩, fun Γ _ _ n ρ hn b k => ⟨powerCharacter_eq_trace b k ρ, ?_⟩⟩
  obtain ⟨e, σ, V, v1, v2, t, h⟩ := exists_param_range_proj b k ρ
  rw [← t, ((c Γ).schur e σ).1, ← proj_ne_zero hn, ← v2]
  have v : ∀ {m : Type} (M : Matrix (Fin e) m ℂ), Vᴴ * (V * M) = M := fun M => by rw [← Matrix.mul_assoc, v1, Matrix.one_mul]
  refine and_congr ⟨fun he z => ?_, fun z => Nat.pos_of_ne_zero ?_⟩ ⟨fun s A hA => ?_, fun s M hM => ?_⟩
  · have := congrArg trace z
    rw [trace_mul_comm, v1] at this
    simp [he.ne'] at this
  · rintro rfl
    exact z (by ext; simp [mul_apply])
  · obtain ⟨a, ha⟩ := s (Vᴴ * A * V) fun g => by
      show _ = _
      rw [Matrix.mul_assoc, ← (h g).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (h g).2, Matrix.mul_assoc Vᴴ A, (hA g).eq, ← Matrix.mul_assoc Vᴴ]
    refine ⟨a, ?_⟩
    calc V * Vᴴ * A * (V * Vᴴ) = V * (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha]; simp
  · obtain ⟨a, ha⟩ := s (V * M * Vᴴ) fun g => by
      show _ = _
      rw [Matrix.mul_assoc, (h g).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (h g).1, Matrix.mul_assoc V M, (hM g).eq, ← Matrix.mul_assoc V]
    refine ⟨a, ?_⟩
    have := congrArg (fun X => Vᴴ * (X * V)) ha
    simpa only [Matrix.mul_assoc, v, v1, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] using this
end GeneralLinearForms.Cuspidal

import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.Saturation

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem exists_eq_reduction_eval_div_of_mem_base_field (hX : X.IsFrobeniusLevelData) (r : X.K) (hr : r ∈ X.K0) :
    ∃ P Q : Polynomial X.Wk, X.NzP Q ∧ r = X.red (X.EvalAtCoordinate P) / X.red (X.EvalAtCoordinate Q) := by
  obtain ⟨s, t, hst⟩ := (IntermediateField.mem_adjoin_simple_iff X.k r).mp hr
  obtain ⟨S, hS⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective s
  obtain ⟨T, hT⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective t
  by_cases ht : t = 0
  · refine ⟨0, 1, ⟨0, by simp⟩, ?_⟩
    rw [hst, ht]
    simp [EvalAtCoordinate]
  · refine ⟨S, T, (ExpandPowerDivisibility.exists_isUnit_coeff_iff_map_residue_ne_zero T).mpr (by rw [hT]; exact ht), ?_⟩
    rw [hst, red_Dy_eq_aeval_map_residue X hX, red_Dy_eq_aeval_map_residue X hX, hS, hT]

def GradedPiece (hX : X.IsFrobeniusLevelData) {n : ℕ} (i : ℕ) (N : Submodule X.Wk (Fin n → X.A))
    (hN : X.IsMulStable N) : Submodule X.K0 (Fin n → X.K) where
  carrier := {v | ∃ Q, X.NzP Q ∧ ∃ z : Fin n → X.A, X.pk ^ i • z ∈ N ∧
    ∀ c, X.red (X.EvalAtCoordinate Q) * v c = X.red (z c)}
  zero_mem' := ⟨1, ⟨0, by simp⟩, 0, by simpa using N.zero_mem, by simp⟩
  add_mem' := by
    rintro v v' ⟨Q, hQ, z, hz, hv⟩ ⟨Q', hQ', z', hz', hv'⟩
    refine ⟨Q * Q', ExpandPowerDivisibility.exists_isUnit_coeff_mul Q Q' hQ hQ',
      fun c => X.EvalAtCoordinate Q' * z c + X.EvalAtCoordinate Q * z' c, ?_, ?_⟩
    · have h1 := Dy_mul_mem_of_isMulStable X N hN Q' _ hz
      have h2 := Dy_mul_mem_of_isMulStable X N hN Q _ hz'
      have : X.pk ^ i • (fun c => X.EvalAtCoordinate Q' * z c + X.EvalAtCoordinate Q * z' c) =
          (fun c => X.EvalAtCoordinate Q' * (X.pk ^ i • z) c) + (fun c => X.EvalAtCoordinate Q * (X.pk ^ i • z') c) := by
        funext c
        simp only [Pi.smul_apply, Pi.add_apply, Algebra.smul_def]
        ring
      rw [this]
      exact N.add_mem h1 h2
    · intro c
      simp only [Pi.add_apply, map_add, map_mul, Dy_map_mul, ← hv c, ← hv' c]
      ring
  smul_mem' := by
    rintro ⟨r, hr⟩ v ⟨Q, hQ, z, hz, hv⟩
    obtain ⟨P, P', hP', hrr⟩ := exists_eq_reduction_eval_div_of_mem_base_field X hX r hr
    refine ⟨P' * Q, ExpandPowerDivisibility.exists_isUnit_coeff_mul P' Q hP' hQ, fun c => X.EvalAtCoordinate P * z c, ?_, ?_⟩
    · have h1 := Dy_mul_mem_of_isMulStable X N hN P _ hz
      convert h1 using 1
      funext c
      simp only [Pi.smul_apply, Algebra.smul_def]
      ring
    · intro c
      have hne := red_evalAtCoordinate_ne_zero_of_primitive X hX P' hP'
      simp only [Pi.smul_apply, map_mul, Dy_map_mul]
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
      show X.red (X.EvalAtCoordinate P') * X.red (X.EvalAtCoordinate Q) * (r * v c) = X.red (X.EvalAtCoordinate P) * X.red (z c)
      rw [← hv c, hrr]
      field_simp

theorem gradedPiece_mono₃ (hX : X.IsFrobeniusLevelData) {n : ℕ} (i : ℕ) (N N' : Submodule X.Wk (Fin n → X.A))
    (hN : X.IsMulStable N) (hN' : X.IsMulStable N') (h : N ≤ N') :
    X.GradedPiece hX i N hN ≤ X.GradedPiece hX i N' hN' := by
  rintro v ⟨Q, hQ, z, hz, hv⟩
  exact ⟨Q, hQ, z, h hz, hv⟩

theorem le_of_gradedPiece_le_of_saturated (hX : X.IsFrobeniusLevelData) {n : ℕ} (N N' : Submodule X.Wk (Fin n → X.A))
    (hN : X.IsMulStable N) (hN' : X.IsMulStable N')
    (hsat : ∀ (x : Fin n → X.A) (D : Polynomial X.Wk), X.NzP D →
      (fun c => X.EvalAtCoordinate D * x c) ∈ N → x ∈ N)
    (hle : N ≤ N') (hV : ∀ i < X.κ, X.GradedPiece hX i N' hN' ≤ X.GradedPiece hX i N hN) :
    N' ≤ N := by
  have hz0 : ∀ i, X.κ ≤ i → X.pk ^ i = 0 := by
    intro i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, pow_add, pow_level_eq_zero_of_isFrobeniusLevelData X hX, zero_mul]
  have key : ∀ k i, X.κ ≤ i + k → ∀ z : Fin n → X.A, X.pk ^ i • z ∈ N' →
      X.pk ^ i • z ∈ N := by
    intro k
    induction k with
    | zero =>
      intro i hi z _
      rw [hz0 i (by omega), zero_smul]
      exact N.zero_mem
    | succ k ih =>
      intro i hi z hz
      by_cases hik : X.κ ≤ i
      · rw [hz0 i hik, zero_smul]
        exact N.zero_mem
      · have hv : (fun c => X.red (z c)) ∈ X.GradedPiece hX i N' hN' :=
          ⟨1, ⟨0, by simp⟩, z, hz, fun c => by simp [Dy_map_one]⟩
        obtain ⟨Q, hQ, w, hw, hQw⟩ := hV i (by omega) hv
        have he : ∀ c, ∃ e, X.EvalAtCoordinate Q * z c - w c = algebraMap X.Wk X.A X.pk * e := fun c =>
          (mem_pIdeal_iff_exists_mul X _).mp ((mem_pA_iff_red_eq_zero X hX _).mpr
            (by rw [map_sub, map_mul, hQw c, sub_self]))
        choose e he using he
        have h1 : X.pk ^ (i + 1) • e ∈ N' := by
          have hA := Dy_mul_mem_of_isMulStable X N' hN' Q _ hz
          have hB := hle hw
          have : X.pk ^ (i + 1) • e = (fun c => X.EvalAtCoordinate Q * (X.pk ^ i • z) c) - X.pk ^ i • w := by
            funext c
            simp only [Pi.smul_apply, Pi.sub_apply]
            simp only [Algebra.smul_def, pow_succ, map_mul, map_pow]
            linear_combination (-(algebraMap X.Wk X.A X.pk) ^ i) * he c
          rw [this]
          exact N'.sub_mem hA hB
        have h2 := ih (i + 1) (by omega) e h1
        have h3 : (fun c => X.EvalAtCoordinate Q * (X.pk ^ i • z) c) ∈ N := by
          have : (fun c => X.EvalAtCoordinate Q * (X.pk ^ i • z) c) = X.pk ^ i • w + X.pk ^ (i + 1) • e := by
            funext c
            simp only [Pi.smul_apply, Pi.add_apply]
            simp only [Algebra.smul_def, pow_succ, map_mul, map_pow]
            linear_combination (algebraMap X.Wk X.A X.pk) ^ i * he c
          rw [this]
          exact N.add_mem hw h2
        exact hsat _ Q hQ h3
  intro x hx
  have := key X.κ 0 (by omega) x (by simpa using hx)
  simpa using this

theorem saturated_chain_eventually_const (hX : X.IsFrobeniusLevelData) {n : ℕ} (F : ℕ → Submodule X.Wk (Fin n → X.A))
    (hmono : Monotone F) (hy : ∀ j, X.IsMulStable (F j))
    (hsat : ∀ j (x : Fin n → X.A) (D : Polynomial X.Wk), X.NzP D →
      (fun c => X.EvalAtCoordinate D * x c) ∈ F j → x ∈ F j) :
    ∃ j0, ∀ j, j0 ≤ j → F j = F j0 := by
  have hfd := finiteDimensional_of_isFrobeniusLevelData X hX
  have hnoeth : IsNoetherian X.K0 (Fin n → X.K) := inferInstance
  have hst : ∀ i, ∃ j0, ∀ j, j0 ≤ j →
      X.GradedPiece hX i (F j0) (hy j0) = X.GradedPiece hX i (F j) (hy j) := by
    intro i
    exact monotone_stabilizes_iff_noetherian.mpr hnoeth
      ⟨fun j => X.GradedPiece hX i (F j) (hy j),
        fun a b hab => gradedPiece_mono₃ X hX i _ _ _ _ (hmono hab)⟩
  choose J hJ using hst
  refine ⟨(Finset.range X.κ).sup J, fun j hj => ?_⟩
  apply le_antisymm _ (hmono hj)
  apply le_of_gradedPiece_le_of_saturated X hX (F _) (F j) (hy _) (hy j) (hsat _) (hmono hj)
  intro i hi
  have hi' : J i ≤ (Finset.range X.κ).sup J := Finset.le_sup (Finset.mem_range.mpr hi)
  rw [← hJ i j (le_trans hi' hj), ← hJ i _ hi']

end FrobeniusLevelData
end Hzk
end G
end PadicSections

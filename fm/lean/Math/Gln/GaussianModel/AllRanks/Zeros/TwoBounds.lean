import Gln.GaussianModel.AllRanks.Zeros.CountingOverField
import Gln.GaussianModel.AllRanks.Zeta.Root
import Gln.GaussianModel.AllRanks.Column.Level
import Gln.GaussianModel.AllRanks.Column.Fourier

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Zero
open Matrix Filter Topology 𝔸 Zeta Limit Tube Series
open GaussianFoundations.Ideles (arch)
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open scoped Classical

variable {n k M : ℕ} [HasField n] {ι κ B B' : Type} [NormedAddCommGroup B] [NormedAddCommGroup B'] {H b : ι → ℝ} {Q : ι → Matrix (Fin n) (Fin n) ℝ}

def Sparse (F : ι → Matrix (Fin n) (Fin k) 𝔸 → B) : Prop := ∃ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧
  ∀ U γ, IsTidy γ → ∀ R, (∀ i j, ‖arch (γ⁻¹.1 i j)‖ ≤ R) → ‖theta (F U) γ‖ ≤ c U * R ^ K

def Crowded (F : ι → Matrix (Fin n) (Fin k) 𝔸 → B) : Prop := ∃ᶠ K : ℕ in atTop, ∃ c : ι → ℝ, Summable c ∧
  ∀ U γ, IsTidy γ → ∀ R, (∀ i j, ‖arch (γ.1 i j)‖ ≤ R) → ‖theta (F U) γ‖ ≤ c U * (R ^ K / detNorm γ ^ frank n)

theorem adeleCoordEquiv_eq_adeleMulMatrix (x b) : adeleCoordEquiv n x b = adeleMulMatrix n x (restrictionIndexEquiv n (0, b)) (restrictionIndexEquiv n (0, 0)) := by simp [adeleMulMatrix_eq, resMat_restrictionIndexEquiv]

variable {F : ι → Matrix (Fin n) (Fin k) 𝔸 → B} {F' : ι → Matrix (Fin n) (Fin k) 𝔸 → B'} {e : κ → ι}

theorem Short.sparse (S : Short H b Q) {A} (a : Acts A Q) (m : M ≠ 0) {F G : ι → Matrix (Fin n) (Fin k) 𝔸 → B}
    (e : ∀ i (X : Matrix (Fin n) (Fin k) 𝔸), G i X = F i ((ratGL (A i)).1 * X)) (r : ∀ i, Regular (G i)) (s : ∀ i X, F i X ≠ 0 → ∀ a c, (X a c).2 ∈ multiples (M : ℚ)⁻¹)
    (d : Rapid (H ·.1) (fun p : ι × Matrix (Fin n) (Fin k) 𝔸 => b p.1 + len (Q p.1) fun a => (p.2 a.1 a.2).1) fun p => F p.1 p.2) : Sparse G := by
  obtain rfl := funext₂ e
  obtain ⟨C, p, l⟩ := Column.exists_adeleMulMatrix_le n
  obtain ⟨D, z, den⟩ := Column.exists_adeleMulMatrix_den n (classLevel_ne_zero (n := k) (E := Fld n))
  refine (Tendsto.const_mul_atTop' two_pos tendsto_id).frequently ((S.rmul_le a (r := (M : ℚ)⁻¹) (by simpa) r s d (q := (D : ℚ)⁻¹) (by simpa)).mono
    fun K ⟨c, u, h⟩ => ⟨_, u.mul_right (C ^ (2 * K)), fun i γ t R le => ?_⟩).frequently
  simp only [theta, Column.rmul_eq, id]
  rw [mul_assoc, ← mul_pow]
  refine h i γ (C * R) (fun b x y => ?_) fun b x y => ?_
  · rw [map_apply, adeleCoordEquiv_eq_adeleMulMatrix]; exact den _ (t x y).2 ..
  · grw [adeleCoordEquiv_eq_adeleMulMatrix, l, le]

theorem Sparse.comp (h : Sparse F) (i : e.Injective) : Sparse fun j => F (e j) := Frequently.mono h fun _ ⟨_, s, l⟩ => ⟨_, s.comp_injective i, fun _ => l _⟩
theorem Crowded.comp (h : Crowded F) (i : e.Injective) : Crowded fun j => F (e j) := Frequently.mono h fun _ ⟨_, s, l⟩ => ⟨_, s.comp_injective i, fun _ => l _⟩

theorem Sparse.extend (h : Sparse fun j => F (e j)) (i : e.Injective) (z : ∀ U ∉ Set.range e, ∀ X, F U X = 0) : Sparse F :=
  Frequently.mono h fun _ ⟨c, s, l⟩ => ⟨e.extend c 0, (summable_extend_zero i).2 s, fun U => by
    by_cases m : ∃ j, e j = U
    · obtain ⟨j, rfl⟩ := m; rw [i.extend_apply]; exact l j
    · simp [Function.extend_apply' _ _ _ m, theta, z U m]⟩

theorem Crowded.extend (h : Crowded fun j => F (e j)) (i : e.Injective) (z : ∀ U ∉ Set.range e, ∀ X, F U X = 0) : Crowded F :=
  Frequently.mono h fun _ ⟨c, s, l⟩ => ⟨e.extend c 0, (summable_extend_zero i).2 s, fun U => by
    by_cases m : ∃ j, e j = U
    · obtain ⟨j, rfl⟩ := m; rw [i.extend_apply]; exact l j
    · simp [Function.extend_apply' _ _ _ m, theta, z U m]⟩

theorem Sparse.mono (h : Sparse F) (C : NNReal) (b : ∀ U γ, ‖theta (F' U) γ‖ ≤ C * ‖theta (F U) γ‖) : Sparse F' :=
  Frequently.mono h fun _ ⟨_, s, l⟩ => ⟨_, s.mul_left (C : ℝ), fun U γ g R r => by grw [b, l U γ g R r, mul_assoc]⟩

theorem Crowded.mono (h : Crowded F) (C : NNReal) (b : ∀ U γ, ‖theta (F' U) γ‖ ≤ C * ‖theta (F U) γ‖) : Crowded F' :=
  Frequently.mono h fun _ ⟨_, s, l⟩ => ⟨_, s.mul_left (C : ℝ), fun U γ g R r => by grw [b, l U γ g R r, mul_assoc]⟩

theorem Sparse.isSparse [NeZero k] (h : Sparse F) : IsSparse fun γ => ∑' U, ‖theta (F U) γ‖ₑ :=
  isSparse_of_le <| Frequently.mono h fun _ ⟨c, s, h⟩ => ⟨∑' U, c U, fun γ m R r => tsum_enorm_le (s.hasSum.mul_right _) (h · γ m R r)⟩

theorem Crowded.isDense [NeZero k] (h : Crowded F) : IsDense fun γ => ∑' U, ‖theta (F U) γ‖ₑ :=
  isDense_of_le (frank n) <| Frequently.mono h fun _ ⟨c, s, h⟩ =>
    ⟨∑' U, c U, fun γ m R r => by rw [mul_div_assoc]; exact tsum_enorm_le (s.hasSum.mul_right _) (h · γ m R r)⟩

theorem Sparse.summable (h : Sparse F) (γ) : Summable fun U => ‖theta (F U) γ‖ :=
  let ⟨_, _, s, l⟩ := Frequently.exists h
  let ⟨δ, i⟩ := exists_tidy γ
  (s.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) fun U => theta_global (F U) δ γ ▸ l U _ i _ (le_size _)

theorem Crowded.summable (h : Crowded F) (γ) : Summable fun U => ‖theta (F U) γ‖ :=
  let ⟨_, _, s, l⟩ := Frequently.exists h
  let ⟨δ, i⟩ := exists_tidy γ
  (s.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) fun U => theta_global (F U) δ γ ▸ l U _ i _ (le_size _)

variable [NormedSpace ℂ B] [CompleteSpace B]

theorem fieldFourierTransform_rat (A : GL (Fin n) ℚ) (φ : Test (Fin n × Fin k) B) (X : Matrix (Fin n) (Fin k) 𝔸) :
    (Test.fieldFourierTransform (Test.slide (ratGL A) 1 φ)).mat X = (Test.transform φ).mat ((ratGL (dualFrame A)).1 * X) := by
  rw [Test.mat_fieldFourierTransform, Test.transform_slide, dualFrame, map_mul, ← twist_eq, show ratGL (Zero.dualGL A) = 𝔸.dualGL (ratGL A) from Units.ext rfl]
  simp [Matrix.mul_assoc]

theorem Sparse.crowded {F : ι → Test (Fin n × Fin k) B} (h : Sparse fun i => (Test.fieldFourierTransform (F i)).mat) : Crowded fun i => (F i).mat :=
  Frequently.mono h fun _ ⟨c, s, l⟩ => ⟨c, s, fun U γ g R r => by
    have := detNorm_pos γ
    grw [theta, Test.poisson_turn, ← theta, norm_smul, l U (Cusp.dual γ) (fun i j => (g j i).symm) R fun i j => r j i, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)⟩

end Grand.Zero

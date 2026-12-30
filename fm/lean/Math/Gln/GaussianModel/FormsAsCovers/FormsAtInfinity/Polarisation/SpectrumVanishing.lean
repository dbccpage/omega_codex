import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.GaussianSmoothing
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit
open scoped ContDiff

variable {n k J N : ℕ} {ρ ρ' C D : ℝ} {φ ψ : Vec n → ℝ} {ε : Vec n}

structure Small (k : ℕ) (ρ C : ℝ) (ψ : Vec n → ℝ) : Prop where
  bump : Bump ψ
  radius : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ ρ
  le : ∀ j ≤ k, ∀ v, ‖iteratedFDeriv ℝ j ψ v‖ ≤ C

theorem exists_small (h : Bump ψ) (r : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ ρ) (k) : ∃ C > 0, Small k ρ C ψ := by
  choose C c using h.exists_deriv_le
  exact ⟨1 + ∑ j ∈ .range (k + 1), |C j|, by positivity, h, r, fun j l v => (c j v).trans ((le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (f := fun j => |C j|) (by simp) (Finset.mem_range.2 (by omega)))))⟩

namespace Small

theorem abs_le (h : Small k ρ C ψ) (v) : |ψ v| ≤ C := by simpa using h.le 0 (by simp) v

theorem nonneg (h : Small k ρ C ψ) : 0 ≤ C := (abs_nonneg _).trans (h.abs_le 0)

theorem mono (h : Small k ρ C ψ) (a : J ≤ k) (b : ρ ≤ ρ') (c : C ≤ D) : Small J ρ' D ψ :=
  ⟨h.bump, fun v z => (h.radius v z).trans b, fun j l v => (h.le j (l.trans a) v).trans c⟩

theorem congr (h : Small k ρ C ψ) (e : ∀ v, φ v = ψ v) (c : C ≤ D) : Small k ρ D φ := funext e ▸ h.mono le_rfl le_rfl c

theorem add (h : Small k ρ C φ) (h' : Small k ρ D ψ) : Small k ρ (C + D) fun v => φ v + ψ v :=
  ⟨h.bump.add h'.bump, fun v z => if e : φ v = 0 then h'.radius v (by simpa [e] using z) else h.radius v e, fun j l v => by
    rw [fun_iteratedFDeriv_add_apply (h.bump.smooth.contDiffAt.of_le (by simp)) (h'.bump.smooth.contDiffAt.of_le (by simp))]
    exact norm_add_le_of_le (h.le j l v) (h'.le j l v)⟩

theorem mul (h : Small k ρ C ψ) (c : ℝ) : Small k ρ (|c| * C) fun v => c * ψ v :=
  ⟨h.bump.const_mul c, fun v z => h.radius v (right_ne_zero_of_mul z), fun j l v => by
    show ‖iteratedFDeriv ℝ j (c • ψ) v‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (h.bump.smooth.contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (h.le j l v) (abs_nonneg c)⟩

theorem sub (h : Small k ρ C φ) (h' : Small k ρ D ψ) : Small k ρ (C + D) fun v => φ v - ψ v :=
  (h.add (h'.mul (-1))).congr (fun _ => by ring) (by simp)

theorem shift (h : Small k ρ C ψ) (ε) : Small k (ρ + ‖ε‖) C fun v => ψ (v + ε) :=
  ⟨h.bump.shift ε, fun v z => by linarith [h.radius _ z, norm_le_add_norm_add v ε], fun j l v => by
    rw [iteratedFDeriv_comp_add_right]; exact h.le j l _⟩

theorem diff (h : Small (k + 1) ρ C ψ) (ε) : Small k (ρ + ‖ε‖) (C * ‖ε‖) fun v => ψ (v + ε) - ψ v := by
  have s := (h.shift ε).sub (h.mono le_rfl (by simp) le_rfl)
  refine ⟨s.bump, s.radius, fun j l v => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply ((h.shift ε).bump.smooth.contDiffAt.of_le (by simp)) (h.bump.smooth.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_add_right]
  simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j ψ) (C := C) (x := v) (y := v + ε)
    (fun x _ => h.bump.smooth.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top j) x)
    (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact h.le _ (by omega) x) trivial trivial

end Small

def quarter (ε : Vec n) (ψ : Vec n → ℝ) (v : Vec n) : ℝ := 4⁻¹ * nabla ε ψ v

def pass (J N : ℕ) (ε : Vec n) : (Vec n → ℝ) → Vec n → ℝ := (fun ψ v => ψ v - (quarter ε)^[J] ψ v)^[N]

theorem pass_succ (ε : Vec n) (ψ) : pass J (N + 1) ε ψ = fun v => pass J N ε ψ v - (quarter ε)^[J] (pass J N ε ψ) v :=
  Function.iterate_succ_apply' ..

theorem Small.iter (h : Small k ρ C ψ) (ε) (J : ℕ) : Small k (ρ + J * ‖ε‖) C ((quarter ε)^[J] ψ) := by
  induction J with
  | zero => simpa
  | succ J h =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_one_mul, ← add_assoc]
    exact (((((h.mono le_rfl (by simp) le_rfl).mul 2).sub (h.shift ε)).sub (norm_neg ε ▸ h.shift (-ε))).mul 4⁻¹).congr (fun _ => rfl)
      (by norm_num; linarith)

theorem Small.iter' (h : Small (k + J) ρ C ψ) (ε) : Small k (ρ + J * ‖ε‖) (C * ‖ε‖ ^ J) ((quarter ε)^[J] ψ) := by
  induction J generalizing k with
  | zero => simpa
  | succ J ih =>
    have h := ih (k := k + 1) (h.mono (by omega) le_rfl le_rfl)
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_one_mul, ← add_assoc]
    have := h.nonneg
    exact (((h.diff ε).add (norm_neg ε ▸ h.diff (-ε))).mul (-4⁻¹)).congr (fun _ => by simp only [quarter, nabla]; ring)
      (by norm_num [pow_succ]; nlinarith [mul_nonneg this (norm_nonneg ε)])

theorem Small.pass (h : Small k ρ C ψ) (ε) (J N : ℕ) : Small k (ρ + N * (J * ‖ε‖)) (2 ^ N * C) (pass J N ε ψ) := by
  induction N with
  | zero => simpa [Polar.pass]
  | succ N h =>
    rw [pass_succ, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact ((h.mono le_rfl (le_add_of_nonneg_right (by positivity)) le_rfl).sub (h.iter ε J)).congr (fun _ => rfl) (le_of_eq (by ring))

theorem Small.pass_sub (h : Small (k + J) ρ C ψ) (ε) (N : ℕ) :
    Small k (ρ + N * (J * ‖ε‖)) (2 ^ N * C * ‖ε‖ ^ J) fun v => Polar.pass J N ε ψ v - ψ v := by
  have := h.nonneg
  induction N with
  | zero => exact ((h.mono (by omega) (by simp) le_rfl).mul 0).congr (by simp [Polar.pass]) (by simp; positivity)
  | succ N ih =>
    rw [pass_succ, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact ((ih.mono le_rfl (le_add_of_nonneg_right (by positivity)) le_rfl).sub ((h.pass ε J N).iter' ε)).congr (fun _ => by ring) (le_of_eq (by ring))

def passAt (J N : ℕ) (x : ℝ) : ℝ := (1 - ((1 - cos x) / 2) ^ J) ^ N

theorem spectrum_pass {F} (h : HasSpectrum ψ F) (J N ε) : HasSpectrum (pass J N ε ψ) fun ξ => passAt J N (angle ξ ε) * F ξ := by
  have q {ψ F} (h : HasSpectrum ψ F) : HasSpectrum ((quarter ε)^[J] ψ) fun ξ => (((1 - cos (angle ξ ε)) / 2) ^ J : ℝ) * F ξ := by
    induction J with
    | zero => simpa
    | succ J ih =>
      rw [Function.iterate_succ_apply']
      convert (ih.nabla ε).const_mul 4⁻¹ using 2
      · rfl
      · push_cast; ring
  induction N with
  | zero => simpa [pass, passAt]
  | succ N ih =>
    rw [pass_succ]
    convert ih.add ((q ih).const_mul (-1)) using 2
    · ring
    · simp only [passAt]; push_cast; ring

theorem passAt_mem (J N : ℕ) (x : ℝ) : 0 ≤ passAt J N x ∧ passAt J N x ≤ 1 ∧ passAt J N x ≤ (2 + 2 * cos x) ^ N * J ^ N := by
  have a : 0 ≤ (1 - cos x) / 2 := by linarith [cos_le_one x]
  have b : (1 - cos x) / 2 ≤ 1 := by linarith [neg_one_le_cos x]
  have c := sub_nonneg.2 (pow_le_one₀ (n := J) a b)
  refine ⟨pow_nonneg c _, pow_le_one₀ c (by linarith [pow_nonneg a J]), ?_⟩
  rw [← mul_pow]; refine pow_le_pow_left₀ c ?_ _
  nlinarith [one_add_mul_sub_le_pow (a := (1 - cos x) / 2) (by linarith) J, mul_nonneg (sub_nonneg.2 b) (Nat.cast_nonneg J)]

end FormsAsCovers.Infinity.Polar

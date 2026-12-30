import Gln.GaussianModel.Arakelov.GradedModules.EulerCharacteristic
import Gln.GaussianModel.Arakelov.GradedModules.MultiplierProduct
import Gln.GaussianModel.Arakelov.ThetaMultipliers.PureClosure

noncomputable section
namespace Arakelov.Current
open Finset Arakelov.Graded Theta Arakelov.Layers.Inner
open GaussianVarieties (Qbar)
open GaussianVarieties.Heart (Bundle)
open QuaternionForms (Gauge)
open scoped ENNReal
variable {R G A Λ : Type} [Ring R] [Algebra Qbar R] [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} {x : 𝒜.Axes r} (K : Bundle R r)

def mix (u : G) (v : G → ℝ) (a : G) : ℝ := ∑ q ∈ range (r + 2), (-1) ^ q * Fintype.card (K.cx.V (q + 2)) * v (a + K.tw (q + 2) • u)

abbrev covered (ρ : x.Room R) (w : ℕ) (T : 𝒜.Mod Λ) (a : G) := (mat T ((low K x w).twist a).src (term x K a 1) (Pres.val (cover K x ⟨_, ρ.const_mem⟩ w) :)).range

abbrev solved (ρ : x.Room R) (T : 𝒜.Mod Λ) (a : G) := (mat T (term x K a 1) (term x K a 0) (diff K ρ 0)).ker

structure Bounds (ρ : x.Room R) (w : ℕ) (κ : Fin (r + 1) → ℝ) (μ : Gauge Λ) (T : 𝒜.Mod Λ) (a : G) (δ : ℝ) : Prop where
  inverse : |∑ i, κ i * mix K x.unit (T.len μ) (a + i.1 • x.unit) - T.len μ a| ≤ δ
  upper {X} : X ≤ solved K ρ T a → (μ X ⊥).toReal ≤ mix K x.unit (T.len μ) a + δ
  lower : mix K x.unit (T.len μ) a ≤ (μ (covered K ρ w T a) ⊥).toReal + δ

variable {K} in
theorem exists_bounds (h : IsLinear K) (w) : ∃ (κ : _) (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {x : 𝒜.Axes r} (ρ : x.Room R)
    (μ : Gauge Λ) (T : 𝒜.Mod Λ) (a δ), 0 ≤ δ → (∀ k : ℤ, |k| ≤ n → T.koszulDefect μ x (a + k • x.unit) ≤ .ofReal δ ∧ T.length μ (a + k • x.unit) ≠ ⊤) → Bounds K ρ w κ μ T a (C * δ) := by
  obtain ⟨κ, m, l, inv⟩ := exists_inverse r _ h.rank.ne'
  obtain ⟨n₁, C₁, H₁⟩ := models_image h (r + 2) 0 (by simp)
  obtain ⟨C₂, n₂, H₂⟩ := small_homology K 0
  obtain ⟨C₃, n₃, H₃⟩ := small_cover K w
  refine ⟨κ, m + r + 2 + n₁ + n₂ + n₃, ∑ k ∈ range m, |l k| + C₁ + C₂ + C₃, by positivity, fun {_ _ _ _ _ _ 𝒜 x} ρ μ T a δ pos small => ?_⟩
  have le (n : ℕ) (l : n ≤ n₁ + n₂ + n₃) : T.defect μ x (x.near n {a}) ≤ .ofReal δ := iSup₂_le (by rintro _ ⟨_, rfl, k, i, rfl⟩; exact (small k (by omega)).1)
  have fin (n l) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le n l)
  obtain ⟨γ, like⟩ := H₁ ρ (μ := μ) (a := a) (δ := (·.defect μ x (x.near n₁ {a}))) (fin := (·.Finite μ (x.near n₁ {a}))) fun T b m => ⟨Mod.koszulInexactness_le_defect μ m, (· b m)⟩
  have g := abs_le.1 ((like.le T (fin _ (by omega))).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal pos (le _ (by omega))) C₁.cast_nonneg))
  obtain ⟨ne, eq : _ = mix K x.unit (T.len μ) a + _⟩ := like.length T (fin _ (by omega)) (by rintro _ ⟨_, rfl, k, i, rfl⟩; exact (small k (by omega)).2)
  rw [show Func.length _ T μ = μ (mat T (term x K a 2) (term x K a 1) (diff K ρ 1)).range ⊥ from μ.top_bot_subtype _] at ne eq
  have sub : (mat T (term x K a 2) (term x K a 1) (diff K ρ 1)).range ≤ solved K ρ T a := by
    rintro _ ⟨y, rfl⟩; exact (mat_mat T (maps_diff K ρ a 1) (maps_diff K ρ a 0) y).trans ((congrArg (mat T _ _ · y) (Const.diff_mul K x ⟨_, ρ.const_mem⟩ 0)).trans (mat_zero ..))
  have sub' : covered K ρ w T a ≤ solved K ρ T a := by
    rintro _ ⟨y, rfl⟩
    refine (mat_mat T (Pres.maps_val (Pres.twistMap (cover K x ⟨_, ρ.const_mem⟩ w) a)) (maps_diff K ρ a 0) y).trans ((congrArg (mat T _ _ · y) (Matrix.ext fun i j => ?_)).trans (mat_zero ..))
    change ∑ k, x.form i.1 ^ w * Const.diff K x ⟨_, ρ.const_mem⟩ 1 i.2 k * Const.diff K x ⟨_, ρ.const_mem⟩ 0 k j = 0
    simpa [Matrix.mul_apply, mul_sum, mul_assoc] using congr(x.form i.1 ^ w * $(Const.diff_mul K x ⟨_, ρ.const_mem⟩ 0) i.2 j)
  have near {X Z : Submodule _ (∀ i, T (term x K a 1 i))} {C n : ℕ} (h : μ X Z ≤ C * T.defect μ x (x.near n {a})) (l : n ≤ n₁ + n₂ + n₃) (k : μ Z ⊥ ≠ ⊤) :
      μ X ⊥ ≠ ⊤ ∧ (μ X ⊥).toReal ≤ C * δ + (μ Z ⊥).toReal := by
    have : μ X ⊥ ≤ .ofReal (C * δ + (μ Z ⊥).toReal) := by
      grw [μ.triangle X Z, h, le n l, ENNReal.ofReal_add (by positivity) (by simp)]; simp [k]
    exact ⟨ne_top_of_le_ne_top (by simp) this, ENNReal.toReal_le_of_le_ofReal (by positivity) this⟩
  have p := near (X := solved K ρ T a) (Z := (mat T (term x K a 2) _ (diff K ρ 1)).range) (H₂ x ⟨_, ρ.const_mem⟩ μ T a) (by omega) ne
  have q := near (X := solved K ρ T a) (Z := covered K ρ w T a) (H₃ x ⟨_, ρ.const_mem⟩ μ T a) (by omega) (ne_top_of_le_ne_top p.1 (μ.mono_left sub'))
  have : 0 ≤ (∑ k ∈ range m, |l k|) * δ ∧ 0 ≤ C₁ * δ ∧ 0 ≤ C₂ * δ ∧ 0 ≤ C₃ * δ := by and_intros <;> positivity
  refine ⟨le_trans (b := (∑ k ∈ range m, |l k|) * δ) ?_ (by linarith), fun l => by linarith [ENNReal.toReal_mono p.1 (μ.mono_left l)], by linarith [ENNReal.toReal_mono p.1 (μ.mono_left sub)]⟩
  rw [show ∑ i, κ i * mix K x.unit (T.len μ) (a + i.1 • x.unit) = _ from .trans (by
    unfold mix; congr! 3 with _ _ q k; rw [h.tw, min_eq_left (mem_range.1 k).le]) (inv (T.len μ) a x.unit), add_sub_cancel_left, sum_mul]
  refine norm_sum_le_of_le (E := ℝ) _ fun k i => norm_mul_le_of_le le_rfl ?_
  rw [mem_range] at i
  rw [T.euler_eq_fwdDiff μ fun j l => by rw [add_assoc, ← natCast_zsmul, ← add_smul]; exact (small _ (abs_le.2 (by omega))).2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal pos ((T.euler_le μ).trans (small _ (abs_le.2 (by omega))).1)

end Arakelov.Current

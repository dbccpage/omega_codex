import Gln.GaussianModel.AllRanks.GeneratingSeries.LocalPolynomials

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset 𝔸
open Chain (shrink)
open Test (slide)
open Zero (pullTest level_pullTest value)

variable {n k d M M' M'' : ℕ} [HasField n] {P : Type} [Setting n P] {c : Class P}

theorem integral_int (γ : GL (Fin k) ℤ) : finiteGL (ratGL (.map (Int.castRingHom ℚ) γ)) ∈ integralGL _ :=
  ⟨.map (Int.castRingHom _) γ, Units.ext (Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ 𝔸f) _).symm)⟩

namespace Kind

variable [NeZero n] [NeZero M] [NeZero M'] [NeZero M''] (K : Kind P k) (U : Chart n (.sym M)) {Ψ : Test (Fin n × Fin (k + 1)) ℂ}

def T (a : Fin (k + 1) → ℝ) (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P := extension (K.poly U a) Ψ

def V (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P := K.T U 0 Ψ - cls (lab U Ψ * K.D U) * K.X U

def Z (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P := cls (z : P → ℝ) * (cls (lab U Ψ * K.D U) * K.Y U)

theorem supports : U.Supports (K.D U) := (K.parts dvd_rfl U).whole
theorem lin_T (a) : Lin M (K.T U a) := (K.multi U a).lin
theorem lin_V : Lin M (K.V U) := (K.lin_T U 0).sub ((lin_cls_label_mul (K.supports U)).mul_right _)
theorem lin_Z : Lin M (K.Z U) := ((lin_cls_label_mul (K.supports U)).mul_right _).mul_left _

theorem T_prod {φ : Fin (k + 1) → Test (Fin n) ℝ} (l : ∀ i, (φ i).level ∣ M) (a) : K.T U a (prodTest φ) = K.poly U a φ := (K.multi U a).extension_prod l

theorem V_prod {φ : Fin (k + 1) → Test (Fin n) ℝ} (l : ∀ i, (φ i).level ∣ M) :
    K.V U (prodTest φ) = K.poly U 0 φ - cls ((∏ i, slopeOf U (φ i)) * K.D U) * K.X U := by rw [V, K.T_prod U l, label_prodTest]

variable {U}

theorem mul_V (h : c ∈ avoid (timeOf P U)) (l : Ψ.level ∣ M) : c * K.V U Ψ = 0 :=
  ((K.lin_V U).mul_left c).ext .zero (fun φ l => by rw [K.V_prod U l, mul_sub, K.kill h l, sub_self]) l

theorem mul_Z (h : c ∈ avoid (timeOf P U)) (Ψ) : c * K.Z U Ψ = 0 := by
  rw [Z, lab]
  linear_combination K.Y U * avoid_z h (acts_of (Zero.isLabel_value U (Θ U.box (pullTest U.datum Ψ))) (K.supports U))

theorem _root_.Grand.Series.avoid_unclean (cl : ¬U.datum.Clean) (c) : c ∈ avoid (timeOf P U) :=
  mem_avoid (fun _ t => by_contra fun h => cl (Chart.clean_of_pos (U.mem_patch t) (z_pos h))) c

variable (U)

theorem sum_V (dv : M ∣ M') (l : Ψ.level ∣ M) : ∑ U' ∈ U.sheets (.sym M'), K.V U' Ψ = K.V U Ψ :=
  (Lin.sum fun U' _ => (K.lin_V U').of_dvd dv).ext (K.lin_V U) (fun φ l => by
    rw [K.V_prod U l, ← K.level dv U l]
    exact sum_congr rfl fun U' m => by rw [K.V_prod U' fun i => (l i).trans dv, slopes_sheet (Chart.mem_sheets.1 m) l (K.supports U')]) l

theorem _root_.Grand.Series.acts_sheet {U : Chart n (.sym M)} {U' : Chart n (.sym M')} (s : U'.IsSheet U) (w) : Acts (timeOf P U') (value U w) :=
  fun _ h => mul_congr_patch (w := value U' w) (w' := value U w) h (fun p m => by rw [value, s.g_eq m, value]) ▸ (Zero.isLabel_value U' w).mul h

theorem sum_log (dv : M ∣ M') (w) : ∑ U' ∈ U.sheets (.sym M'), cls (z : P → ℝ) * (cls (value U w * K.D U') * K.Y U') =
    cls (z : P → ℝ) * (cls (value U w * K.D U) * K.Y U) := by
  have p := (K.parts dv U).mul (w := value U w) (acts_of (Zero.isLabel_value U _)) fun _ m => acts_sheet (Chart.mem_sheets.1 m) _
  rw [← mul_assoc, (livesOn_cls _).congr p.whole.tame (supported_sum p.inside).tame p.sum, cls_sum' fun _ m => (p.part _ m).tame, mul_sum, sum_mul]
  exact sum_congr rfl fun U' m => by linear_combination avoid_z (K.sheet (Chart.mem_sheets.1 m)) (p.part U' m)

theorem sum_Z (dv : M ∣ M') (l : Ψ.level ∣ M) : ∑ U' ∈ U.sheets (.sym M'), K.Z U' Ψ = K.Z U Ψ :=
  (sum_congr rfl fun U' m => by rw [Z, mul_congr_patch (K.supports U') fun _ => label_eq_of_isSheet (Chart.mem_sheets.1 m) l, lab]).trans (K.sum_log U dv _)

variable (M') in
def W (Ψ : Test (Fin n × Fin (k + 1)) ℂ) : Class P := cls (value U (Θ U.box Ψ) * K.D U) * K.X U + ∑ U' ∈ U.sheets (.sym M'), K.V U' (chartTestFunction U' Ψ)

theorem lin_W : Lin M'' (K.W M' U) := ((lin_Θ (K.supports U) M'').mul_right _).add (.sum fun U' _ => (K.lin_V U').pull _ _)

theorem linear_W : IsLinearMap ℂ (K.W M' U) :=
  have (Ψ : Test (Fin n × Fin (k + 1)) ℂ) := NeZero.of_pos Ψ.level_pos
  ⟨fun Φ Ψ => (K.lin_W U (M'' := Φ.level * Ψ.level)).map_add (dvd_mul_right _ _) (dvd_mul_left _ _), fun c _ => (K.lin_W U).map_smul c dvd_rfl⟩

theorem W_level (a : M ∣ M') (b : M' ∣ M'') (l : Ψ.level ∣ M') : K.W M'' U Ψ = K.W M' U Ψ := by
  rw [W, W, ← sum_sheets_sheets a b]
  exact congrArg _ (sum_congr rfl fun U' _ => (sum_congr rfl fun _ m => by rw [chartTestFunction_sheet (Chart.mem_sheets.1 m) l]).trans
    (K.sum_V U' b (level_chartTestFunction U' Ψ)))

end Kind

end Grand.Series

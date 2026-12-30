import Gln.AnabelianGeometry.Foundations.Curves.Residues.ResidueTheorem
import Gln.AnabelianGeometry.Foundations.Curves.Residues.ChainRule
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.IntegralFunctionsConstant

noncomputable section
open scoped Classical
namespace PadicSections.G.ResidueLogDerivSum
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂ BoundedPoleProjection FunctionFieldResidues₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {τ : B.HPlace ka K → K →ₗ[ka] K →ₗ[ka] ka} {v : B.HPlace ka K}

theorem zp (h : IsResidueFamily τ) (v : B.HPlace ka K) {t : K} (t0 : t ≠ 0) (n : ℤ) :
    ∀ f, τ v f (t ^ n) = n * τ v (f * t ^ n * t⁻¹) t := by
  induction n using Int.induction_on with
  | zero => intro f; simp [DerivationPairingChainRule.one _ (h.L v)]
  | succ n ih =>
    intro f
    rw [zpow_add_one₀ t0, h.L, ih, show f * t * t ^ (n : ℤ) * t⁻¹ = f * t ^ (n : ℤ) by field_simp,
      show f * (t ^ (n : ℤ) * t) * t⁻¹ = f * t ^ (n : ℤ) by field_simp]
    push_cast; ring
  | pred n ih =>
    intro f
    have := ih (f * t⁻¹)
    rw [show -(n : ℤ) = (-n - 1) + 1 by ring, zpow_add_one₀ t0, h.L, inv_mul_cancel_right₀ t0] at this
    generalize t ^ (-(n : ℤ) - 1) = z at this ⊢
    rw [show f * t⁻¹ * (z * t) * t⁻¹ = f * z * t⁻¹ by field_simp,
      show f * t⁻¹ * z = f * z * t⁻¹ by ring] at this
    push_cast at this ⊢
    linear_combination this

theorem split (h : IsResidueFamily τ) (v : B.HPlace ka K) {t : K} (t0 : t ≠ 0) (n : ℤ) (f g : K) :
    τ v f g = n * τ v (f * g * t⁻¹) t + τ v (f * t ^ n) (g * t ^ (-n)) := by
  have z0 := zpow_ne_zero n t0
  have := h.L v f (t ^ n) (g * t ^ (-n))
  rw [zp h v t0, zpow_neg, show t ^ n * (g * (t ^ n)⁻¹) = g by field_simp,
    show f * (g * (t ^ n)⁻¹) * t ^ n = f * g by field_simp] at this
  rw [zpow_neg]; exact this

theorem cont (h : IsResidueFamily τ) (hu : ∃ t, B.IsUnif v t) {f g : K} {m n : ℤ} (hf : Og v f m) (hg : Og v g n)
    (hmn : 1 ≤ m + n) : τ v f g = 0 := by
  obtain ⟨t, ht⟩ := hu
  rw [split h v (ne0 ht) n, ← zpow_neg_one,
    h.reg v _ t (mono (mul (mul hf hg) (pw ht _)) (by omega)) (mono (of_lt ht.1) (by omega)),
    h.reg v _ _ (mono (mul hf (pw ht _)) (by omega)) (mono (mul hg (pw ht _)) (by omega))]
  simp

theorem inv {a t : K} {n : ℤ} (ht : B.IsUnif v t) (ha : v.1.valuation a = v.1.valuation t ^ n) :
    Og v a n ∧ Og v a⁻¹ (-n) :=
  ⟨(og_iff_valuation_le_unif_zpow v ht _ _).2 ha.le, (og_iff_valuation_le_unif_zpow v ht _ _).2 (by rw [map_inv₀, ha, zpow_neg])⟩

theorem dlog (h : IsResidueFamily τ) {a t φ : K} {n : ℤ} (ht : B.IsUnif v t) (a0 : a ≠ 0)
    (ha : v.1.valuation a = v.1.valuation t ^ n) (hφ : φ ∈ v.1) :
    τ v (φ * a) a⁻¹ = -(n * residueTraceAtPlace v φ) := by
  rw [split h v (ne0 ht) (-n), mul_inv_cancel_right₀ a0, h.sim v t φ ht hφ,
    h.reg v _ _ (mono (mul (mul (of_mem hφ) (inv ht ha).1) (pw ht _)) (by omega))
      (mono (mul (inv ht ha).2 (pw ht _)) (by omega))]
  simp

theorem wild (h : IsResidueFamily τ) (hu : ∃ t, B.IsUnif v t) {a u φ : K} {m : ℤ} (a0 : a ≠ 0) (hm : 1 ≤ m)
    (h1 : Og v (u - 1) m) (h2 : Og v φ (1 - 2 * m)) (h3 : Og v (a * u - 1) (2 * m)) :
    τ v (φ * a) a⁻¹ = -τ v (u - 1) φ := by
  have e1 := valuation_eq_one_of_valuation_sub_one_lt_one (lt hu (mono h1 hm))
  have e2 := valuation_eq_one_of_valuation_sub_one_lt_one (lt hu (mono h3 (by omega)))
  rw [map_mul, e1, mul_one] at e2
  obtain ⟨t, ht⟩ := id hu
  obtain ⟨ha, hb⟩ := inv (n := 0) ht (by rw [zpow_zero]; exact e2)
  have h4 : Og v (a⁻¹ * (a * u - 1)) (2 * m) := mono (mul hb h3) (by omega)
  have ex : a⁻¹ - 1 = (u - 1) - a⁻¹ * (a * u - 1) := by field_simp; ring
  have hx : Og v (a⁻¹ - 1) m := ex ▸ sub h1 (mono h4 (by omega))
  have c1 : τ v (φ * a) a⁻¹ = τ v (φ * a) (a⁻¹ - 1) := by
    rw [map_sub, DerivationPairingChainRule.one _ (h.L v), sub_zero]
  have c2 := cont h hu (mul (mul h2 hx) ha) hx (by omega)
  have c3 := h.L v 1 φ (a⁻¹ - 1)
  rw [h.ex, one_mul, one_mul] at c3
  have c4 : τ v (a⁻¹ - 1) φ = τ v (u - 1) φ := by
    rw [ex, map_sub (τ v) (u - 1), LinearMap.sub_apply, cont h hu h4 h2 (by omega), sub_zero]
  rw [show φ * (a⁻¹ - 1) * a = φ - φ * a by field_simp, map_sub (τ v), LinearMap.sub_apply] at c2
  linear_combination c1 - c2 - c3 - c4

def la (M : Finset (B.HPlace ka K)) (φ : K) (D : B.HDiv ka K) : ka :=
  D.sum fun v n => if v ∈ M then 0 else n * residueTraceAtPlace v φ

theorem residueSum_add_divisor (M : Finset (B.HPlace ka K)) (φ : K) (D D' : B.HDiv ka K) :
    la M φ (D + D') = la M φ D + la M φ D' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp [add_mul]

theorem key (h : IsResidueFamily τ) (hu : ∀ v : B.HPlace ka K, ∃ t, B.IsUnif v t) (M : Finset (B.HPlace ka K))
    {a φ : K} (u : B.HPlace ka K → K) (m : B.HPlace ka K → ℤ) (D : B.HDiv ka K) (a0 : a ≠ 0)
    (h1 : ∀ v ∈ M, 1 ≤ m v ∧ Og v (u v - 1) (m v) ∧ Og v φ (1 - 2 * m v) ∧ Og v (a * u v - 1) (2 * m v))
    (h2 : ∀ v ∉ M, φ ∈ v.1 ∧ ∀ t, B.IsUnif v t → v.1.valuation a = v.1.valuation t ^ D v) :
    la M φ D = -∑ v ∈ M, τ v (u v - 1) φ := by
  have := h.sum (M ∪ D.support.filter (· ∉ M)) (φ * a) a⁻¹ fun v hv => by
    obtain ⟨t, ht⟩ := hu v
    have hv' : v ∉ M ∧ D v = 0 := by
      simp only [Finset.mem_union, Finset.mem_filter, Finsupp.mem_support_iff] at hv
      tauto
    obtain ⟨ha, hb⟩ := inv ht ((h2 v hv'.1).2 t ht)
    rw [hv'.2] at ha hb
    exact ⟨mul (of_mem (h2 v hv'.1).1) ha, hb⟩
  rw [Finset.sum_union (s₂ := D.support.filter (· ∉ M)) (Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_filter.1 hv').2 hv),
    Finset.sum_congr rfl fun v hv => wild h (hu v) a0 (h1 v hv).1 (h1 v hv).2.1 (h1 v hv).2.2.1
      (h1 v hv).2.2.2,
    Finset.sum_congr (s₁ := D.support.filter (· ∉ M)) rfl fun v hv => dlog h (hu v).choose_spec a0
      ((h2 v (Finset.mem_filter.1 hv).2).2 _ (hu v).choose_spec) (h2 v (Finset.mem_filter.1 hv).2).1,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_filter] at this
  unfold la Finsupp.sum
  simp only [ite_not] at this
  linear_combination -this
end PadicSections.G.ResidueLogDerivSum

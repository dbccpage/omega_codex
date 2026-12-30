import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.ShellSplitting
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.ParabolicSubgroups

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.GodementJacquet (Mx ex0 muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.Pairs (Place Left IsWhittaker translates model)

namespace StandardInductionStep
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m : ℕ} (L : Place v) {P Q : ℂ → ℂ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

omit [AdeleTopologyProperties K] in
theorem times_map (f : V →ₗ[ℂ] V') (P) (a : ℤ → V) (k) : f (times v P a k) = times v P (fun i => f (a i)) k := by simp [times, Finsupp.sum]
omit [AdeleTopologyProperties K] in
theorem times_add (P) (a b : ℤ → V) (k) : times v P (a + b) k = times v P a k + times v P b k := by simp [times, Finsupp.sum, Finset.sum_add_distrib]
omit [AdeleTopologyProperties K] in
theorem times_mul (P) (a : ℤ → ℂ) (z k) : times v P (fun i => a i * z) k = times v P a k * z := (times_map (.mulRight ℂ z) P a k).symm
theorem times_coeff (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) : times v P (coeff v Q) = coeff v (P * Q) :=
  SeriesExpansions.times_eq hP ((s_laurent K v).mul _ hP _ hQ) _ 0 fun s _ => ⟨_, SeriesExpansions.hasSum (SeriesExpansions.expands hQ) s, rfl⟩
theorem times_comm (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) (a : ℤ → V) : times v P (times v Q a) = times v Q (times v P a) := by
  rw [← ((s_series v P hP).2 Q hQ).1, mul_comm, ((s_series v Q hQ).2 P hP).1]
theorem inverts_iff {τ : Irr v m} : Inverts L τ P Q ↔ P ∈ laurent v ∧ Q ∈ laurent v ∧ ∃ l : Module.Dual ℂ τ.V, l ≠ 0 ∧ ∀ y, ∀ᶠ r : ℝ in atTop, ∀ k,
    times v P (shellInt L r fun h => l (τ.ρ h y)) k = coeff v Q k * l y := by simp only [Inverts, shell_eq]
omit [AdeleTopologyProperties K] in
theorem exists_level (τ : Irr v m) (y : τ.V) : ∃ t ≠ (0 : kv v), ‖t‖ < 1 ∧ ∀ l : τ.V → ℂ, IsCongruenceRightInvariant v t fun h => l (τ.ρ h y) := by
  obtain ⟨ε, ε0, h⟩ := LocalBijection.Level.exists_subset ((τ.adm.1 y).mem_nhds (show τ.ρ 1 y = y by simp))
  obtain ⟨e, he⟩ := LocalBijection.Level.exists_lt (v := v) ε0
  exact ⟨e.1, e.2.1, e.2.2, fun l => Pairs.smoothOfLevel_iff.2 fun k hk g => by rw [map_mul, Module.End.mul_apply, show τ.ρ k y = y from h e he hk]⟩
omit [AdeleTopologyProperties K] in
theorem continuous_coef (τ : Irr v m) (y : τ.V) (l : τ.V → ℂ) : Continuous fun h => l (τ.ρ h y) := let ⟨_, a, _, b⟩ := exists_level τ y; (Pairs.isLocallyConstant_of_smoothOfLevel a (b l)).continuous
theorem times_conv {r} {c : GLv v m → ℂ} (hc : Continuous c) {b : ℤ → ℂ} {β} (h : ∀ k, times v P b k = coeff v Q k * β)
    (i : ∀ e, Integrable (fun x => b (e - ord x) * base L r c x) (muM L.μ m m)) (k) :
    times v P (fun e => ∫ x, b (e - ord x) * base L r c x ∂muM L.μ m m) k = times v Q (shellInt L r c) k * β := by
  simp only [times, Finsupp.sum, shellInt, smul_eq_mul, ← integral_const_mul] at h ⊢
  rw [← integral_finsetSum _ fun j _ => (i _).const_mul _, ← integral_finsetSum _ fun j _ => (integrable L r hc _).const_mul _, ← integral_mul_const]
  congr 1 with x
  simp only [← mul_assoc, ← Finset.sum_mul, sub_right_comm k _ (ord x), h, term]
  rw [Finset.sum_eq_single (k - ord x) (fun j _ n => by rw [ite_eq_right (by omega), mul_zero]) fun n => by rw [Finsupp.notMem_support_iff.1 n, zero_mul]]
  simp [mul_right_comm]
end StandardInductionStep
open StandardInductionStep

theorem s_standardStep {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_standardStep L := by
  rintro m₁ m₂ τ τ₁ τ₂ P₁ Q₁ P₂ Q₂ ⟨J, sur, low, dia⟩
  simp only [inverts_iff]
  rintro ⟨p₁, q₁, l₁, n₁, h₁⟩ ⟨p₂, q₂, l₂, n₂, h₂⟩
  let l : Module.Dual ℂ τ.V := TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ l₁ l₂) ∘ₗ J
  refine ⟨(s_laurent K v).mul _ p₁ _ p₂, (s_laurent K v).mul _ q₁ _ q₂, l, fun z => ?_, fun y => ?_⟩
  · obtain ⟨y₁, a⟩ := DFunLike.ne_iff.1 n₁
    obtain ⟨y₂, b⟩ := DFunLike.ne_iff.1 n₂
    obtain ⟨y, e⟩ := sur (y₁ ⊗ₜ y₂)
    exact mul_ne_zero a b (by simpa [l, e] using DFunLike.congr_fun z y)
  have pure (y y₁ y₂) (e : J y = y₁ ⊗ₜ y₂) : ∀ᶠ r : ℝ in atTop, ∀ k, times v (P₁ * P₂) (shellInt L r fun h => l (τ.ρ h y)) k = coeff v (Q₁ * Q₂) k * l y := by
    obtain ⟨t, t0, t1, ht⟩ := exists_level τ y
    filter_upwards [h₁ y₁, h₂ y₂, exists_radius L (‖L.δ.val‖ / ‖t‖)] with r a b ⟨ρ, hρ, E⟩ k
    simp only [E] at a b ⊢
    have S (i) := split L (ρ := ρ) (c₁ := fun h => l₁ (τ₁.ρ h y₁)) (c₂ := fun h => l₂ (τ₂.ρ h y₂))
      (fun z g => by simp only [l, map_mul, LinearMap.comp_apply]; exact congrArg _ (DFunLike.congr_fun (low z) _)) i t1 (ht l) (fun a d => by simp [l, dia, e, mul_assoc])
      (by rwa [Units.val_div_eq_div_val, norm_div, div_le_comm₀ (by simp) (by simpa)]) t0
    rw [((s_series v _ p₁).2 _ p₂).1, funext fun i => (S i).2, funext (times_conv L (continuous_coef τ₁ y₁ l₁) b fun i => (S i).1), times_mul, times_comm p₁ q₂, funext a, times_mul,
      times_coeff q₂ q₁, mul_comm Q₂]
    simp [l, e, mul_assoc]
  generalize e : J y = w
  induction w generalizing y with
  | tmul y₁ y₂ => exact pure y y₁ y₂ e
  | add w w' a b =>
    obtain ⟨y₁, rfl⟩ := sur w
    obtain ⟨y₂, rfl⟩ : ∃ y₂, y = y₁ + y₂ := ⟨y - y₁, by simp⟩
    filter_upwards [a y₁ rfl, b y₂ (by simpa using e)] with r a b k
    simp only [map_add, mul_add, ← a, ← b, ← times_add, ← shellInt_add L r (continuous_coef τ y₁ l) (continuous_coef τ y₂ l)]
    rfl

end GeneralLinearForms.Deligne

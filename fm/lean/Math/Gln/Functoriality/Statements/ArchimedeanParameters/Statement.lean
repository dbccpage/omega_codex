import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg Representation
open scoped Quaternion Classical DirectSum
noncomputable section
namespace ArchimedeanLanglandsParameter
section weil
variable {F K : Type} [Field F] [Field K] [Algebra F K]
def W (τ : F →+* ℂ) : Subgroup ℍˣ :=
  Subgroup.normalizer {x : ℍˣ | ∃ z : ℂ, x.val = z} ⊓ Subgroup.centralizer {x : ℍˣ | ∃ y, x.val = τ y}
theorem W_le {τ : F →+* ℂ} {τ' : K →+* ℂ} (h : τ'.comp (algebraMap F K) = τ) : W τ' ≤ W τ :=
  inf_le_inf_left _ (Subgroup.centralizer_le fun _ ⟨y, e⟩ => ⟨algebraMap F K y, by rw [e, ← h]; rfl⟩)
variable {Γ : Subgroup ℍˣ} {V U : Type} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid U] [Module ℂ U] {n : ℕ}
def tw (s : ℝ) (ρ : Representation ℂ Γ V) : Representation ℂ Γ V where
  toFun x := ((‖x.1.val‖ ^ (2 * s) : ℝ) : ℂ) • ρ x
  map_one' := by simp
  map_mul' x y := by
    simp only [Subgroup.coe_mul, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ofReal_mul, map_mul,
      smul_mul_smul_comm]
def IsSym (k : ℕ) (ρ : Representation ℂ Γ V) (R : Representation ℂ Γ U) : Prop :=
  ∃ s : MultilinearMap ℂ (fun _ : Fin k => V) U, (∀ (σ : Equiv.Perm (Fin k)) v, s (v ∘ σ) = s v) ∧
    (∀ x v, R x (s v) = s fun i => ρ x (v i)) ∧ Submodule.span ℂ (Set.range s) = ⊤ ∧
    Module.finrank ℂ U = (Module.finrank ℂ V + k - 1).choose k
def complexQuasiCharacter (l : ℤ) (u z : ℂ) : ℂ := (z / ‖z‖) ^ l * (‖z‖ : ℂ) ^ (2 * u)
def realQuasiCharacter (e : ℕ) (u : ℂ) (x : ℝ) : ℂ := ((SignType.sign x : ℝ) : ℂ) ^ e * (|x| : ℝ) ^ u
def IsOrderedWeightBasis (ρ : Representation ℂ Γ V) (b : Module.Basis (Fin n) ℂ V) (l : Fin n → ℤ) (u : Fin n → ℂ) : Prop :=
  (∀ (x : Γ) (z : ℂ) a, x.1.val = z → ρ x (b a) = complexQuasiCharacter (l a) (u a) z • b a) ∧ Antitone fun a => (u a).re
end weil
section std
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def principalSeries (χ : Fin n → 𝕜 → ℂ) : Set (GL (Fin n) 𝕜 → ℂ) := {f | SmoothAt (.id _) f ∧
  FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ k : GL (Fin n) 𝕜, k.val ∈ unitaryGroup _ 𝕜 ∧ f' = fun g => f (g * k)}) ∧
  ∀ b g : GL (Fin n) 𝕜, b.val.BlockTriangular id → f (b * g) =
    (∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ (Module.finrank ℝ 𝕜 * (((n : ℂ) - 1) / 2 - a.val))) * f g}
def DiscreteSeriesBlockCondition (a a' : Fin n) (k : ℤ) (f : GL (Fin n) ℝ → ℂ) : Prop := ∀ r : ℝ → GL (Fin n) ℝ,
  (∀ θ, (r θ).val = 1 + (Real.cos θ - 1) • (single a a 1 + single a' a' 1) + Real.sin θ • (single a a' 1 - single a' a 1)) →
  ∀ (m : ℤ) g, |m| ≤ k → ∫ θ in (0 : ℝ)..2 * Real.pi, f (r θ * g) * exp (-(m * θ * I)) = 0
variable {Γ : Subgroup ℍˣ} {V : Type} [AddCommMonoid V] [Module ℂ V]
def IsComplexParameterOf (R : Set (GL (Fin n) ℂ → ℂ) → Prop) (ρ : Representation ℂ Γ V) : Prop :=
  ∃ b l u, IsOrderedWeightBasis ρ b l u ∧ R (principalSeries fun a => complexQuasiCharacter (l a) (u a))
def IsRealParameterOf (R : Set (GL (Fin n) ℝ → ℂ) → Prop) (ρ : Representation ℂ Γ V) : Prop :=
  ∃ (b : _) (l : _) (u : _) (e : Fin n → ℕ) (x : Γ), x.1.val = ⟨0, 0, 1, 0⟩ ∧ IsOrderedWeightBasis ρ b l u ∧
    (∀ a, (l a = 0 → ρ x (b a) = (-1 : ℂ) ^ e a • b a) ∧
      (0 < l a → ∃ a', a'.val = a.val + 1 ∧ ρ x (b a) = b a' ∧ Odd (e a + e a' + l a)) ∧
      (l a < 0 → ∃ a', a.val = a'.val + 1 ∧ 0 < l a')) ∧
    R {f | f ∈ principalSeries (fun a => realQuasiCharacter (e a) (u a + l a / 2)) ∧ ∀ a a', a'.val = a.val + 1 → 0 < l a → DiscreteSeriesBlockCondition a a' (l a) f}
end std
end ArchimedeanLanglandsParameter
end

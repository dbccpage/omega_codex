import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {A Λ J σ : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Fintype J] {d f m : ℕ}

section
variable (I : Ideal A) (H : Subgroup (Γ p))

def IsAdicallyContinuous (y : Γ p → A) : Prop := ∀ k : ℕ, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, y g - y g₀ ∈ I ^ k

structure IsMat (τ : Γ p → Matrix (Fin d) (Fin d) A) : Prop where
  one : τ 1 = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, τ (g * h) = τ g * τ h
  cts : ∀ i j, IsAdicallyContinuous I H (τ · i j)

structure IsCoc (τ : Γ p → Matrix (Fin d) (Fin d) A) (c : Γ p → Fin d → A) : Prop where
  mul : ∀ g ∈ H, ∀ h ∈ H, c (g * h) = c g + τ g *ᵥ c h
  cts : ∀ i, IsAdicallyContinuous I H (c · i)

structure IsPt (x : A →+* Qp p) : Prop where
  fin : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ a, x a ∈ E
  le : ∀ a, ‖x a‖ ≤ 1
  lt : ∀ a ∈ I, ‖x a‖ < 1

variable (ρ : Γ p → Module.End (Qp p) (Fin d → Qp p))

structure Parts [NeZero f] (n : ℕ) (t : Qp p) (c : J → Γ p → Fin d → Qp p) (y : ZMod f → J → Γ p → Fin d → Qp p) : Prop where
  mem_c : ∀ j, c j ∈ P.Z1 H ρ
  mem : ∀ ν j, y ν j ∈ P.Z1 H ρ
  sum : ∀ j, ∑ ν, y ν j - t • c j ∈ P.B1 H ρ
  expStar : ∀ (a : J → Qp p) ν, ∀ x ∈ P.Z1 H ρ, x - ∑ j, a j • c j ∈ P.B1 H ρ → ∑ j, a j • y ν j ∈ P.B1 H ρ → KerExpStar H ρ (idem p f (ν + n)) x
  exp : ∀ (a : J → Qp p) ν, ∀ x ∈ P.Z1 H ρ, x - ∑ j, a j • c j ∈ P.B1 H ρ → (ImExp H ρ (idem p f (ν + n)) x ∨ x ∈ Set.range (y ν)) →
    ∀ ν' ≠ ν, ∑ j, a j • y ν' j ∈ P.B1 H ρ

def HasExps (ν : ZMod f) (r : ℕ) : Prop :=
  ∃ e : Fin r → Γ p → Fin d → Qp p, (∀ i, e i ∈ P.Z1 H ρ ∧ ImExp H ρ (idem p f ν) (e i)) ∧ ∀ a : Fin r → Qp p, ∑ i, a i • e i ∈ P.B1 H ρ → a = 0
end

theorem IsPt.zp {I} {x : A →+* Qp p} (h : IsPt I x) (j : ℤ_[p] →+* A) (a) : x (j a) = algebraMap ℤ_[p] _ a := by
  have c : Continuous (x.comp j) := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by
    obtain rfl | n := eq_or_ne a 0
    · simp
    rw [PadicInt.unitCoeff_spec n, map_mul, norm_mul]
    refine mul_le_mul (h.le _) ?_ (norm_nonneg _) zero_le_one
    rw [map_pow, map_natCast, norm_pow, ← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap']; simp
  exact congrFun (PadicInt.denseRange_natCast.equalizer (h := algebraMap ℤ_[p] (Qp p)) c
    ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val) (by ext; simp)) a

def read {H : Subgroup (Γ p)} (k : Fin m → H × Fin d) : (Γ p → Fin d → A) →ₗ[A] Fin m → A := ⟨⟨fun c i => c (k i).1 (k i).2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def far (z : Roots p) (τ : Γ p → Matrix (Fin d) (Fin d) A) (x : A →+* Qp p) (n : ℕ) : Γ p → Module.End (Qp p) (Fin d → Qp p) :=
  ofMatrix fun g => (z.e (.ofAdd (logEps g / (p : ℚ_[p]) ^ n)) : Qp p) • (τ g).map x

variable (Λ) in
abbrev Ser : Type := PowerSeries (reesAlgebra (maximalIdeal Λ))

def value (b : ℕ) (x : Λ →+* Qp p) (t : Qp p) (F : Ser Λ) : Qp p := ∑' k, (PowerSeries.coeff k F).1.eval₂ x (t ^ b)⁻¹ * t ^ k

structure IsDisc (x : Chars p σ → Λ →+* Qp p) : Prop where
  pt : ∀ χ, IsPt (maximalIdeal Λ) (x χ)
  ex : ∃ (E : IntermediateField ℚ_[p] (Qp p)) (φ : Λ →+* MvPowerSeries σ (Qp p)), FiniteDimensional ℚ_[p] E ∧
    ∀ a, (∀ m, (φ a).coeff m ∈ E ∧ ‖(φ a).coeff m‖ ≤ 1) ∧ ∀ χ, x χ a = ev (φ a) χ

end ArtinSoluble.X.CohomologyInFamilies

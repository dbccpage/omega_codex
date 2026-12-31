import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Frobenius
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.CoefficientLinearMap

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive

def CartierFixedBasis : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → IsAdmissibleClassFunction p Δ ρ ε →
  ∃ (m : ℕ) (h : Fin m → C.F),
    (∀ i, h i ∈ Δ.FormsWithBoundedPoles 0 ∧ h i ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.CartierOperator p (h i) = h i ∧
      Δ.eh ρ ε (h i) = Fintype.card G • h i) ∧ LinearIndependent Ω h ∧
    ∀ w ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε w = Fintype.card G • w → w ∈ Submodule.span Ω (Set.range h)

def ComplementBasis : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → IsAdmissibleClassFunction p Δ ρ ε →
  ∃ (r : ℕ) (h : Fin r → C.F),
    (∀ i, h i ∈ Δ.FormsWithBoundedPoles 0 ∧ h i ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε (h i) = 0) ∧ LinearIndependent Ω h ∧
    ∀ w ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε w = 0 → w ∈ Submodule.span Ω (Set.range h)

def ClassesWithPrescribedPairing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (ι : Type) [Fintype ι] (u : ι → C.F), (∀ l, u l ∈ Δ.FormsWithBoundedPoles 0 ∧ u l ∈ C.FunctionSubfieldOver (k0 K k Ω)) →
    LinearIndependent Ω u → ∀ c : ι → Ω, (∀ l, c l ∈ k0 K k Ω) → ∀ T : Finset C.CurvePlace₂,
    ∃ ξ : C.CurvePlace₂ →₀ C.F, IsRationalRepartition k C ξ ∧ (∀ V ∈ ξ.support, V ∉ T) ∧ ∀ l, Δ.pr ξ (u l) = c l

namespace ProjectionEigenSubmodule

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
variable {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)

theorem eh_map_smul (c : Ω) (x : C.F) : Δ.eh ρ ε (c • x) = c • Δ.eh ρ ε x := by
  unfold CoordinateDerivation₂.eh; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold CoordinateDerivation₂.sh
  rw [map_smul, smul_mul_assoc, smul_comm]

theorem eh_map_add (x y : C.F) : Δ.eh ρ ε (x + y) = Δ.eh ρ ε x + Δ.eh ρ ε y := by
  unfold CoordinateDerivation₂.eh; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sh_add, smul_add]

theorem eh_map_zero : Δ.eh ρ ε 0 = 0 := by
  unfold CoordinateDerivation₂.eh; unfold CoordinateDerivation₂.sh; simp

def EigenSubmodule₂ (c : Ω) : Submodule Ω C.F where
  carrier := {w | Δ.eh ρ ε w = c • w}
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_setOf_eq] at *; rw [eh_map_add, hx, hy, smul_add]
  zero_mem' := by simp only [Set.mem_setOf_eq, eh_map_zero, smul_zero]
  smul_mem' := by
    intro a x hx; simp only [Set.mem_setOf_eq] at *; rw [eh_map_smul, hx, smul_comm]

end ProjectionEigenSubmodule

open ProjectionEigenSubmodule

theorem pairing_frobenius_eq_cartier_pow (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (w : C.F) :
    Δ.pr (FrobeniusValues p ξ) w = Δ.pr ξ (Δ.CartierOperator p w) ^ p := by
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  unfold CoordinateDerivation₂.pr
  rw [Finsupp.sum_of_support_subset (FrobeniusValues p ξ) (Finsupp.support_onFinset_subset)
    (fun V x => Δ.rs V (x * w)) (fun V _ => by rw [zero_mul]; exact residue_zero₃ hp hU hC Δ V)]
  unfold Finsupp.sum
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hne : ξ V ≠ 0 := Finsupp.mem_support_iff.1 hV
  have hfr : FrobeniusValues p ξ V = ξ V ^ p := by
    unfold FrobeniusValues; rw [Finsupp.onFinset_apply, if_neg hne]
  rw [hfr]
  have h1 := (hCa.2.2.2.2.2.2 V (ξ V ^ p * w)).1
  rw [hCa.2.1.2.1] at h1
  exact h1.symm

theorem cartier_characterSum_comm (hCa0 : CartierOperatorStatement) (hAu0 : CurveAutomorphismProperties) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (hρ : ∀ g, ρ g ∈ RationalAutomorphisms k C) (w : C.F) :
    Δ.CartierOperator p (Δ.eh ρ ε w) = Δ.eh ρ ε (Δ.CartierOperator p w) := by
  have hCa := hCa0 p K k Ω hp hU C hC Δ
  let CaA : C.F →+ C.F := AddMonoidHom.mk' (Δ.CartierOperator p) hCa.2.1.1
  unfold CoordinateDerivation₂.eh
  rw [show Δ.CartierOperator p (∑ g : G, ε g • Δ.sh (ρ g) w) = CaA (∑ g : G, ε g • Δ.sh (ρ g) w) from rfl,
    map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul]
  congr 1
  exact (hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).2.2.2.1 w

end PadicSections.G.Mv

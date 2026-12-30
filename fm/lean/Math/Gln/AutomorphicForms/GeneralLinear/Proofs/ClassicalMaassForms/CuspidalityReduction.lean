import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassCuspidalityReduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

section
variable {R : Type} [CommRing R] {n i : ℕ}
theorem uni_add (x y : Blk n i → R) : (uni (x + y) : GL (Fin n) R) = uni x * uni y := Units.ext (by
  have : blk (x + y) = blk x + blk y := Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  simp [uni, this, add_mul, mul_add, blk_mul, add_assoc])
theorem uni_map {R' : Type} [CommRing R'] (f : R →+* R') (x : Blk n i → R) :
    GeneralLinearGroup.map f (uni x) = uni (f ∘ x) := Units.ext (Matrix.ext fun a b => by
  simp only [uni, blk, GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]; split_ifs <;> simp)
end

theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad ℚ) → G ℚ n) := by
  have : Continuous (blk : (Blk n i → Ad ℚ) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem inv {n : ℕ} {Φ : G ℚ n → ℂ} (h : IsInvariantRationalUnipotentFromRow n Φ) (γ : GL (Fin n) ℚ) (g : G ℚ n) : Φ (rat γ * g) = Φ g :=
  h γ g fun a _ ha _ => absurd a.2 (not_lt.2 ha)

theorem per {n i : ℕ} {Φ : G ℚ n → ℂ} (h : IsInvariantRationalUnipotentFromRow n Φ) (g : G ℚ n) : Per fun x : Blk n i → Ad ℚ => Φ (uni x * g) := by
  intro ξ x
  have : (uni (ra ξ) : G ℚ n) = rat (uni ξ) := (uni_map _ ξ).symm
  simp only
  rw [uni_add, this, mul_assoc, inv h]

theorem main : ConverseTheoremPreliminaries.St_base → RationalParabolicDecomposition → ParabolicConjugationOnRadical → AdelisationConstantTermDichotomy := by
  intro hb hh hc _ n τ R N φ Φ hX hΦ i hi hin g
  by_cases h0 : ∀ x : Blk n i → Ad ℚ, Φ (uni x * g) = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨x₀, hx₀⟩ := h0
  have hγ : ∃ γ, MemAdelicCongruenceGroup τ R N (rat γ * (uni x₀ * g)) := by
    by_contra hn
    push Not at hn
    exact hx₀ (hX.2.2 _ hn)
  obtain ⟨γ, hy⟩ := hγ
  obtain ⟨σ, p, hσ, hp⟩ := hh n γ i (hi.trans hin) hin.le
  obtain ⟨L, hL⟩ := hc n i p hp
  have A := hb.avg ℚ (Blk n i)
  have ct : ∀ h : G ℚ n, Continuous fun x : Blk n i → Ad ℚ => Φ (uni x * h) := fun h =>
    hΦ.comp (cont_uni.mul continuous_const)
  refine ⟨σ, _, hy, ?_⟩
  have e1 : ∀ x : Blk n i → Ad ℚ, Φ (specialLinearIntToAdelic σ * uni x * (specialLinearIntToAdelic σ)⁻¹ * (rat γ * (uni x₀ * g))) = Φ (uni x * (rat p * (uni x₀ * g))) := by
    intro x
    rw [← inv hX.1 (SpecialLinearGroup.mapGL ℚ σ) (uni x * (rat p * (uni x₀ * g))), hσ, map_mul]
    congr 1
    group
  simp only [e1]
  rw [← A.lin _ L (ct (rat p * (uni x₀ * g))) (per hX.1 _), ← A.shift _ x₀ (ct g) (per hX.1 g)]
  congr 1
  funext x
  have := hL (Ad ℚ) x
  rw [uni_add, ← inv hX.1 p (uni x * uni x₀ * g)]
  congr 1
  change _ = uni (L.mat.map (algebraMap ℚ (Ad ℚ)) *ᵥ x) * _
  rw [← this]
  change rat p * _ = rat p * uni x * (rat p)⁻¹ * _
  group

end GeneralLinearForms.Proofs₂.MaassCuspidalityReduction

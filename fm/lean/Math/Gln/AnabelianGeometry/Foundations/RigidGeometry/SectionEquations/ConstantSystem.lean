import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Decomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem exists_constant_system_poleBoundedSpace (m q : ℕ) (hm : m ≤ q) : ∃ Em : Set (PoleGeneratorIndex S'.D q → Ω), (∀ e ∈ Em, ∀ p, b.j (e p) ∈ k.1) ∧
    ∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ v, x = GeneratorCombination X' q v ∧ ∀ e ∈ Em, ∑ p, e p * v p = 0 := by
  have hw : ∀ o j n, ∃ w, b.j w = S'.C.co (X'.ex (PoleGenerator X' q o)) j n := fun o j n => exists_embedding_eq_of_mem_finiteExtension b k (coeff_expansion_poleGenerator_mem_field X' q o j n)
  choose wc hwc using hw
  refine ⟨{e | ∃ j, ∃ n : ℕ, m ≤ n ∧ e = fun o => wc o j (-((n + 1 : ℕ) : ℤ))}, ?_, ?_⟩
  · rintro e ⟨j, n, -, rfl⟩ p
    rw [hwc]; exact coeff_expansion_poleGenerator_mem_field X' q p j _
  · intro x
    have key : ∀ v j (i : ℤ), b.j (∑ p, wc p j i * v p) = S'.C.co (X'.ex (GeneratorCombination X' q v)) j i := by
      intro v j i
      rw [map_sum, coeff_ex_sv_eq_sum]
      exact Finset.sum_congr rfl (fun p _ => by rw [map_mul, hwc, mul_comm])
    constructor
    · intro hx
      obtain ⟨v, rfl⟩ := exists_generatorCombination_of_poleBounded X' m q hm x hx
      refine ⟨v, rfl, ?_⟩
      rintro e ⟨j, n, hn, rfl⟩
      apply b.j.injective
      rw [key, map_zero]
      have := ((poleBounded_iff_mem_A_and_coeff_eq_zero X' m _).mp hx).2 j (n - m)
      have e2 : (n - m + m + 1 : ℕ) = n + 1 := by omega
      rw [e2] at this
      exact this
    · rintro ⟨v, rfl, hv⟩
      rw [poleBounded_iff_mem_A_and_coeff_eq_zero]
      refine ⟨ex_sv_mem_A X' q v, fun j n => ?_⟩
      rw [← key, hv _ ⟨j, n + m, Nat.le_add_left m n, rfl⟩, map_zero]

theorem coeff_expansion_eq_zero_of_poleBounded (m : ℕ) (x : F') (hx : ExpansionIsSectionAtLevel X' m x) (j : Fin (r' + 1)) (i : ℤ) (hi : i < -(m : ℤ)) : S'.C.co (X'.ex x) j i = 0 := by
  have h := ((poleBounded_iff_mem_A_and_coeff_eq_zero X' m x).mp hx).2 j (-i - m - 1).toNat
  have e : (-(((-i - m - 1).toNat + m + 1 : ℕ) : ℤ)) = i := by
    have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -i - m - 1 by omega)
    push_cast; omega
  rwa [e] at h

theorem poleBoundedSpace_mul (m₁ m₂ : ℕ) (x y : F') (hx : ExpansionIsSectionAtLevel X' m₁ x) (hy : ExpansionIsSectionAtLevel X' m₂ y) : ExpansionIsSectionAtLevel X' (m₁ + m₂) (x * y) := by
  rw [poleBounded_iff_mem_A_and_coeff_eq_zero]
  refine ⟨by rw [map_mul]; exact S'.C.A.mul_mem ((poleBounded_iff_mem_A_and_coeff_eq_zero X' m₁ x).mp hx).1 ((poleBounded_iff_mem_A_and_coeff_eq_zero X' m₂ y).mp hy).1, fun j n => ?_⟩
  have h := S'.C.mu (X'.ex x) (X'.ex y) j (-((n + (m₁ + m₂) + 1 : ℕ) : ℤ))
  rw [← map_mul] at h
  refine h.unique ?_
  convert hasSum_zero with i
  by_cases hi : i < -(m₁ : ℤ)
  · rw [coeff_expansion_eq_zero_of_poleBounded X' m₁ x hx j i hi, zero_mul]
  · rw [coeff_expansion_eq_zero_of_poleBounded X' m₂ y hy j _ (by push_cast; omega), mul_zero]

theorem coeff_mul_mem_subfield₄ (k₀ : FinitePadicSubfield l) (x y : S'.K) (hx : ∀ j n, S'.C.co x j n ∈ k₀.1) (hy : ∀ j n, S'.C.co y j n ∈ k₀.1) (j : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (x * y) j n ∈ k₀.1 := by
  have h := S'.C.mu x y j n
  have hc : IsClosed ((k₀.1 : Set ℂ_[l])) := isClosed_coeffFieldSubring k₀
  exact hc.mem_of_tendsto h (Filter.Eventually.of_forall fun s => k₀.1.sum_mem (fun i _ => k₀.1.mul_mem (hx j i) (hy j (n - i))))

theorem exists_poleGenerator_mul_eq_combination (q G0 : ℕ) (hG : ∀ p ∈ S'.D.Γ, p.2 < G0) (q₁ q₂ : ℕ) (h : q₁ + q₂ + 2 * G0 ≤ q) (p₁ p₂) :
    ∃ w : PoleGeneratorIndex S'.D q → Ω, (∀ p, b.j (w p) ∈ k.1) ∧ PoleGenerator X' q₁ p₁ * PoleGenerator X' q₂ p₂ = GeneratorCombination X' q w := by
  have hL := poleBoundedSpace_mul X' _ _ _ _ (generatorSpanPoleBound_holds l f r' k ρ R Ω κ P b S' F' M' τ' X' q₁ G0 hG p₁)
    (generatorSpanPoleBound_holds l f r' k ρ R Ω κ P b S' F' M' τ' X' q₂ G0 hG p₂)
  have hk : ∀ j n, S'.C.co (X'.ex (PoleGenerator X' q₁ p₁ * PoleGenerator X' q₂ p₂)) j n ∈ k.1 := by
    intro j n; rw [map_mul]
    exact coeff_mul_mem_subfield₄ k _ _ (coeff_expansion_poleGenerator_mem_field X' q₁ p₁) (coeff_expansion_poleGenerator_mem_field X' q₂ p₂) j n
  exact exists_rational_generatorCombination X' _ q (by omega) _ hL k hk

theorem generatorsFreeConstantSystem_holds : GeneratorsFreeConstantSystem := by
  intro l f r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' q G0 hG
  exact ⟨linearIndependent_sectionGenerators X' q, fun m hm => exists_constant_system_poleBoundedSpace X' m q hm, fun q₁ q₂ h p₁ p₂ => exists_poleGenerator_mul_eq_combination X' q G0 hG q₁ q₂ h p₁ p₂⟩
end G
end PadicSections.G.LocalCurveModels.Q

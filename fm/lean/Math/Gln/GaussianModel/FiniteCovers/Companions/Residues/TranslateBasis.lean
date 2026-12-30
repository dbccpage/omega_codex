import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.TorsionFree

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open Matrix Submodule Set
variable {G : Type} [Monoid G] {ℓ : ℕ} [Fact ℓ.Prime]

theorem Residues.finite_translates (χ : G → ℤ_[ℓ]) [FiniteDimensional ℚ_[ℓ] (translates fun σ => (χ σ : ℚ_[ℓ]))] :
    Module.Finite ℤ_[ℓ] (translates χ) := by
  let V := translates fun σ => (χ σ : ℚ_[ℓ])
  have le : translates χ ≤ (V.restrictScalars ℤ_[ℓ]).comap ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft G) :=
    span_le.2 (range_subset_iff.2 fun g => subset_span (R := ℚ_[ℓ]) ⟨g, rfl⟩)
  obtain ⟨F, l⟩ := Finset.exists_inf_le fun σ => (LinearMap.proj σ ∘ₗ V.subtype).ker
  exact .of_injective (LinearMap.funLeft ℤ_[ℓ] ℤ_[ℓ] ((↑) : F → G) ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| funext fun σ => Subtype.ext <|
      @l σ ⟨_, le x.2⟩ (mem_finsetInf.2 fun τ m => congrArg Subtype.val (congrFun z ⟨τ, m⟩))

theorem Residues.exists_basis (χ : G → ℤ_[ℓ]) [Module.Finite ℤ_[ℓ] (translates χ)] : ∃ (s : ℕ) (g : Fin s → G),
    LinearIndependent ℤ_[ℓ] (fun i σ => χ (σ * g i)) ∧ span ℤ_[ℓ] (range fun i σ => χ (σ * g i)) = translates χ := by
  have := Module.finitePresentation_of_finite ℤ_[ℓ] (translates χ)
  obtain ⟨κ, g, b, e⟩ := Module.exists_basis_of_span_of_flat (R := ℤ_[ℓ]) (M := translates χ) (fun g : G => ⟨_, subset_span ⟨g, rfl⟩⟩)
    ((span_range_subtype_eq_top_iff _ _).2 rfl)
  have := Module.Finite.finite_basis b
  obtain ⟨s, ⟨q⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨s, g ∘ q.symm, ?_⟩
  rw [show (fun i σ => χ (σ * (g ∘ q.symm) i)) = (translates χ).subtype ∘ b.reindex q by ext1; simp [e]]
  exact ⟨(b.reindex q).linearIndependent.map' _ (ker_subtype _), by rw [range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩

theorem exists_module [TopologicalSpace G] [ContinuousMul G] {χ : G → ℚ_[ℓ]} (c : Continuous χ) (d : FiniteDimensional ℚ_[ℓ] (translates χ))
    (one : ∀ σ, ‖χ σ‖ ≤ 1) : ∃ (s : ℕ) (g : Fin s → G) (act : G →ₜ* Matrix (Fin s) (Fin s) ℤ_[ℓ]) (form x : Fin s → ℤ_[ℓ]),
      (∀ σ, χ σ = (form ⬝ᵥ (act σ *ᵥ x) : ℤ_[ℓ])) ∧ (∀ i, act (g i) *ᵥ x = Pi.single i 1) ∧ ∀ y, (∀ σ, form ⬝ᵥ (act σ *ᵥ y) = 0) → y = 0 := by
  obtain ⟨f, rfl⟩ : ∃ f : G → ℤ_[ℓ], χ = fun σ => (f σ : ℚ_[ℓ]) := ⟨fun σ => ⟨_, one σ⟩, rfl⟩
  replace c : Continuous f := continuous_induced_rng.2 c
  have := Residues.finite_translates f
  obtain ⟨s, g, ind, sp⟩ := Residues.exists_basis f
  let A := Fintype.linearCombination ℤ_[ℓ] fun i σ => f (σ * g i)
  have hA (y σ) : A y σ = ∑ i, y i * f (σ * g i) := by simp [A, Fintype.linearCombination_apply]
  have inj : Function.Injective A := ind.fintypeLinearCombination_injective
  have ex (τ) : ∃ x, A x = fun σ => f (σ * τ) := by
    rw [← LinearMap.mem_range, Fintype.range_linearCombination, sp]
    exact subset_span ⟨τ, rfl⟩
  clear_value A
  choose x hx using ex
  have cx : Continuous x := (Continuous.isClosedEmbedding (continuous_pi fun _ => by simp only [hA]; fun_prop) inj).continuous_iff.2 (by
    simp only [Function.comp_def, hx]; fun_prop)
  let ρ τ := of fun k l => x (τ * g l) k
  have key (τ y σ) : A (ρ τ *ᵥ y) σ = A y (σ * τ) := by
    rw [show ρ τ *ᵥ y = ∑ l, y l • x (τ * g l) by ext1; simp [ρ, mulVec, dotProduct, mul_comm]]
    simp only [map_sum, map_smul, hx]
    simp [hA, mul_assoc]
  have ext {τ N} (h : ∀ y σ, A y (σ * τ) = A (N *ᵥ y) σ) : ρ τ = N := ext_iff_mulVec.2 fun y => inj (funext fun σ => (key ..).trans (h ..))
  have e (σ y) : (f <| g ·) ⬝ᵥ (ρ σ *ᵥ y) = A y σ := by
    rw [dotProduct_comm]
    simpa only [one_mul] using! (hA ..).symm.trans (key σ y 1)
  exact ⟨s, g, ⟨⟨⟨ρ, ext (by simp)⟩, fun _ _ => ext fun y σ => by rw [← mulVec_mulVec, key, key, mul_assoc]⟩,
    continuous_matrix fun k l => (continuous_apply k).comp (cx.comp (continuous_mul_const _))⟩, (f <| g ·), x 1,
    fun σ => congrArg _ ((e σ _).trans (by simp [hx])).symm, fun i => inj (funext fun σ => (key ..).trans (by rw [hx, hA]; simp [Pi.single_apply])),
    fun y z => inj (funext fun σ => (e σ y).symm.trans ((z σ).trans (by simp)))⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices

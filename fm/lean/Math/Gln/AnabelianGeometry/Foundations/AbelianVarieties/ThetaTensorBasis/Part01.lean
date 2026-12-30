import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.SectionProducts

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaTensorBasisPart01

def NormalizedThetaDataExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ : T.M),
    T.Gen h (k0 K k Ω) a₀ ∧ Kvc C₁ T π₁ a₀ D₀.1 e₀₁ c₀₁ ∧ Kvc C₂ T π₂ a₀ D₀.2 e₀₂ c₀₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) β₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) β₂ ∧ (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₁) ≠ 0) ∧ (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₂) ≠ 0) ∧
    (∃ (V : C₁.CurvePlace₂) (y : T.M), C₁.IsRationalPointOver (k0 K k Ω) V ∧ π₁ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₁) ≠ 0) ∧ (∃ (V : C₂.CurvePlace₂) (y : T.M), C₂.IsRationalPointOver (k0 K k Ω) V ∧ π₂ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₂) ≠ 0) ∧ e₀₁ β₁ = 1 ∧ e₀₂ β₂ = 1 ∧
    ∃ (R J : ℕ) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F) (ρ : Fin J → Fin R → Ω),
      (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
      (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
      (∀ i, (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0)) ∧ (∀ i, (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0)) ∧
      (∀ j i, ρ j i ∈ SectionRatioField₂ (k0 K k Ω) T a₀) ∧ J = Module.finrank Ω (U a₀ D₀) ∧
      ∀ t ∈ U a₀ D₀, t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
        ∑ i, ρ j i • ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (b₁ i)) ⊗ₜ[Ω]
          (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (b₂ i))))

def CommonDenominatorSection : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ a₀ : T.M, T.Gen h (k0 K k Ω) a₀ → ∀ (ι : Type) [Fintype ι] (ρ : ι → Ω),
    (∀ i, ρ i ∈ SectionRatioField₂ (k0 K k Ω) T a₀) →
    ∃ (n : ℕ) (A : T.M) (g : T.M → Ω) (f : ι → T.M → Ω), 2 ≤ n ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧
      g ∈ T.Sec (k0 K k Ω) n A ∧ g a₀ ≠ 0 ∧ ∀ i, f i ∈ T.Sec (k0 K k Ω) n A ∧ ρ i = f i a₀ / g a₀

theorem thetaBasisCount_of_normalizedData (hE : NormalizedThetaDataExists) (hQ : CommonDenominatorSection) : ThetaBasisCount.ThetaBasisWithRationalPlaces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨a₀, D₀, e₀₁, e₀₂, c₀₁, c₀₂, β₁, β₂, ha₀, hk1, hk2, hβ1, hβ2, hB1, hB2, hV1, hV2, h11, h12,
    R, J, b₁, b₂, r₁, r₂, ρ, hb, hr, hb1, hb2, hρ, hJ, hsp⟩ :=
    hE p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨n, A', g, F, hn, hA', hg, hg0, hF⟩ :=
    hQ p K k Ω hp hU h T hT a₀ ha₀ (Fin J × Fin R) (fun x => ρ x.1 x.2) (fun x => hρ x.1 x.2)
  have hfx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := by intro σ _; exact smul_zero _
  have hSb : ∀ s : Finset (Fin R), T.IsFixedOverSubfield (k0 K k Ω) (∑ i ∈ s, (b₁ i + b₂ i)) := by
    intro s σ hσ
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_add, (hb i).1 σ hσ, (hb i).2 σ hσ])
  have hPi : ∏ i' : Fin R, (T.ϑ (a₀ + b₁ i') * T.ϑ (a₀ + b₂ i')) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i).1)
      (GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i).2))
  refine ⟨a₀, D₀, e₀₁, e₀₂, c₀₁, c₀₂, β₁, β₂, 0, 0, R, J, n + 2 * (R - 1),
    A' + ∑ i, (b₁ i + b₂ i), b₁, b₂, r₁, r₂,
    fun j i X => F (j, i) X * ∏ i' ∈ Finset.univ.erase i, (T.ϑ (X + b₁ i') * T.ϑ (X + b₂ i')),
    ha₀, hk1, hk2, hβ1, hβ2, hfx0, hfx0, hB1, hB2, hV1, hV2, by omega,
    GenericFixedTheta.fixedPoint_add hA' (hSb _), hb, hr, ?_, hb1, hb2, hJ, ?_⟩
  · intro j i
    have hm := SectionProduct.sec_prod hp hU hT b₁ b₂ hb hn hA' (hF (j, i)).1 (Finset.univ.erase i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hm
    have e : A' + ∑ i, (b₁ i + b₂ i) - b₁ i - b₂ i = A' + ∑ i' ∈ Finset.univ.erase i, (b₁ i' + b₂ i') := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
    rw [e]
    exact hm
  · intro t ht
    rw [h11, h12, inv_one, inv_one, ← Algebra.TensorProduct.one_def, one_mul]
    refine Submodule.span_le.2 ?_ (hsp t ht)
    rintro _ ⟨j, rfl⟩
    have key : (∑ i, ρ j i • ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (b₁ i)) ⊗ₜ[Ω]
          (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (b₂ i)))) =
        (g a₀ * ∏ i' : Fin R, (T.ϑ (a₀ + b₁ i') * T.ϑ (a₀ + b₂ i')))⁻¹ •
          ∑ i, ((F (j, i) a₀ * ∏ i' ∈ Finset.univ.erase i, (T.ϑ (a₀ + b₁ i') * T.ϑ (a₀ + b₂ i'))) *
            T.ϑ (a₀ + 0 + b₁ i) * T.ϑ (a₀ + 0 + b₂ i)) •
            ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (b₁ i)) ⊗ₜ[Ω]
              (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (b₂ i))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul]
      congr 1
      have hp' := Finset.mul_prod_erase Finset.univ (fun i' => T.ϑ (a₀ + b₁ i') * T.ϑ (a₀ + b₂ i'))
        (Finset.mem_univ i)
      rw [(hF (j, i)).2, ← hp']
      have t1 := GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i).1
      have t2 := GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i).2
      have t3 : ∏ i' ∈ Finset.univ.erase i, (T.ϑ (a₀ + b₁ i') * T.ϑ (a₀ + b₂ i')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun i' _ => mul_ne_zero (GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i').1)
          (GenericFixedTheta.theta_generic_add_fixed_ne_zero hp hU hT ha₀ (hb i').2))
      field_simp
      ring
    beta_reduce
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end ThetaTensorBasisPart01

end PadicSections.G.Mv

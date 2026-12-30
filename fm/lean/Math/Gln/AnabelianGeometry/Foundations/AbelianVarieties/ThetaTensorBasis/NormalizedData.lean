import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.SectionRatios

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace NormalizedThetaData

section D

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def IsNormalizedThetaDataAt (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C₁ C₂ : Cv K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F)
    (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ : T.M) : Prop :=
  T.Gen h (k0 K k Ω) a₀ ∧ Kvc C₁ T π₁ a₀ D₀.1 e₀₁ c₀₁ ∧ Kvc C₂ T π₂ a₀ D₀.2 e₀₂ c₀₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) β₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) β₂ ∧ (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₁) ≠ 0) ∧ (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₂) ≠ 0) ∧
    (∃ (V : C₁.CurvePlace₂) (y : T.M), C₁.IsRationalPointOver (k0 K k Ω) V ∧ π₁ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₁) ≠ 0) ∧ (∃ (V : C₂.CurvePlace₂) (y : T.M), C₂.IsRationalPointOver (k0 K k Ω) V ∧ π₂ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₂) ≠ 0) ∧ e₀₁ β₁ = 1 ∧ e₀₂ β₂ = 1

def IsFiniteSumOfThetaTensors (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (C₁ C₂ : Cv K Ω) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a₀ : T.M) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (β₁ β₂ : T.M)
    (t : TensorFunctionField C₁ C₂) : Prop :=
  ∃ (m : ℕ) (ρ : Fin m → Ω) (b₁ b₂ : Fin m → T.M) (r₁ : Fin m → C₁.F) (r₂ : Fin m → C₂.F),
    (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
    (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
    (∀ i, (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0)) ∧ (∀ i, (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0)) ∧
    (∀ i, ρ i ∈ SectionRatioField₂ (k0 K k Ω) T a₀) ∧
    t = ∑ i, ρ i • ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (b₁ i)) ⊗ₜ[Ω]
      (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (b₂ i)))

end D

def NormalizedThetaTensorData : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ : T.M), IsNormalizedThetaDataAt K k Ω h T C₁ C₂ π₁ π₂ a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂

def NormalizedThetaDataProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ : T.M), IsNormalizedThetaDataAt K k Ω h T C₁ C₂ π₁ π₂ a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ →
    U a₀ D₀ ≤ Submodule.span Ω {t | t ∈ U a₀ D₀ ∧ IsFiniteSumOfThetaTensors K k Ω T C₁ C₂ π₁ π₂ a₀ e₀₁ e₀₂ β₁ β₂ t}

theorem ex_of (hN : NormalizedThetaTensorData) (hD : NormalizedThetaDataProperty) : ThetaTensorBasisPart01.NormalizedThetaDataExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  obtain ⟨a₀, D₀, e₀₁, e₀₂, c₀₁, c₀₂, β₁, β₂, hNA⟩ :=
    hN p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
  have hsp := hD p K k Ω hp hU h T hT C₁ C₂ hM1 hM2 Δ₁ Δ₂ π₁ π₂ hMo1 hMo2 U hG
    a₀ D₀ e₀₁ e₀₂ c₀₁ c₀₂ β₁ β₂ hNA
  obtain ⟨ha₀, hk1, hk2, hβ1, hβ2, hB1, hB2, hV1, hV2, h11, h12⟩ := hNA
  set W : Set (TensorFunctionField C₁ C₂) := {t | t ∈ U a₀ D₀ ∧ IsFiniteSumOfThetaTensors K k Ω T C₁ C₂ π₁ π₂ a₀ e₀₁ e₀₂ β₁ β₂ t} with hW
  have hK0 : K2 T π₁ π₂ a₀ D₀ := ⟨⟨e₀₁, c₀₁, hk1⟩, ⟨e₀₂, c₀₂, hk2⟩⟩
  haveI : FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ D₀) := biformSpaceFiniteDimensional_holds K Ω C₁ C₂ hM1 hM2 Δ₁ Δ₂ D₀
  haveI : FiniteDimensional Ω (U a₀ D₀) := Submodule.finiteDimensional_of_le (hG.1 a₀ D₀ ha₀ hK0).1
  obtain ⟨s, hsW, hss, hli⟩ := exists_linearIndependent Ω W
  have hsU : ∀ x ∈ s, x ∈ U a₀ D₀ := fun x hx => (hsW hx).1
  have hspan : Submodule.span Ω s = U a₀ D₀ := by
    apply le_antisymm
    · exact Submodule.span_le.2 hsU
    · rw [hss]; exact hsp
  have hli' : LinearIndependent Ω (fun x : s => (⟨x.1, hsU x.1 x.2⟩ : U a₀ D₀)) :=
    LinearIndependent.of_comp (U a₀ D₀).subtype hli
  haveI : Finite s := hli'.finite
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Module.finrank Ω (U a₀ D₀) = Fintype.card s := by
    rw [← hspan]
    have := finrank_span_eq_card hli
    rwa [Subtype.range_coe] at this
  let J := Fintype.card s
  let e₀ : s ≃ Fin J := Fintype.equivFin s
  let tj : Fin J → TensorFunctionField C₁ C₂ := fun j => (e₀.symm j).1
  have htW : ∀ j, IsFiniteSumOfThetaTensors K k Ω T C₁ C₂ π₁ π₂ a₀ e₀₁ e₀₂ β₁ β₂ (tj j) := fun j => (hsW (e₀.symm j).2).2
  choose m ρ' bb₁ bb₂ rr₁ rr₂ hbb hrr hf1 hf2 hρ' heq using htW
  let S := Σ j : Fin J, Fin (m j)
  let R := Fintype.card S
  let e : S ≃ Fin R := Fintype.equivFin S
  refine ⟨a₀, D₀, e₀₁, e₀₂, c₀₁, c₀₂, β₁, β₂, ha₀, hk1, hk2, hβ1, hβ2, hB1, hB2, hV1, hV2, h11, h12,
    R, J, fun i => bb₁ (e.symm i).1 (e.symm i).2, fun i => bb₂ (e.symm i).1 (e.symm i).2,
    fun i => rr₁ (e.symm i).1 (e.symm i).2, fun i => rr₂ (e.symm i).1 (e.symm i).2,
    fun j i => if (e.symm i).1 = j then ρ' (e.symm i).1 (e.symm i).2 else 0,
    fun i => hbb _ _, fun i => hrr _ _, fun i => hf1 _ _, fun i => hf2 _ _, ?_, hcard.symm, ?_⟩
  · intro j i
    beta_reduce
    split_ifs
    · exact hρ' _ _
    · exact zero_mem _
  · have hsum : ∀ j, (∑ i : Fin R, (if (e.symm i).1 = j then ρ' (e.symm i).1 (e.symm i).2 else 0) •
        ((rr₁ (e.symm i).1 (e.symm i).2 * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (bb₁ (e.symm i).1 (e.symm i).2)) ⊗ₜ[Ω]
          (rr₂ (e.symm i).1 (e.symm i).2 * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (bb₂ (e.symm i).1 (e.symm i).2)))) = tj j := by
      intro j
      refine (Equiv.sum_comp e.symm (fun x : S => (if x.1 = j then ρ' x.1 x.2 else 0) •
        ((rr₁ x.1 x.2 * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (bb₁ x.1 x.2)) ⊗ₜ[Ω]
          (rr₂ x.1 x.2 * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (bb₂ x.1 x.2))))).trans ?_
      rw [heq j, Fintype.sum_sigma]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    intro t ht
    have hts : t ∈ Submodule.span Ω (Set.range tj) := by
      have hr : Set.range tj = s := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩; exact (e₀.symm j).2
        · intro hx; exact ⟨e₀ ⟨x, hx⟩, by simp [tj]⟩
      rw [hr, hspan]; exact ht
    convert hts using 3
    funext j
    exact hsum j

end NormalizedThetaData

end PadicSections.G.Mv

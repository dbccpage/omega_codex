import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.LocalConditions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaVanishingPlaces {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (x : T.M) : Set C.CurvePlace₂ :=
  {V | ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + x) = 0}

theorem thetaRatioValue_eq (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a b b₁ β : T.M)
    (φ ψ φ' : C.F)
    (hφ : ∀ V y, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 → φ ∈ V.1 ∧
      C.vl V φ = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁))))
    (hψ : ∀ V y, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + (a + b₁)) * T.ϑ (y + β) ≠ 0 → ψ ∈ V.1 ∧
      C.vl V ψ = T.ϑ (y + b₁) * T.ϑ (y + (a + β)) / (T.ϑ (y + (a + b₁)) * T.ϑ (y + β)))
    (hφ' : ∀ V y, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) * T.ϑ (y + (a + β)) ≠ 0 → φ' ∈ V.1 ∧
      C.vl V φ' = T.ϑ (y + (a + b)) * T.ϑ (y + β) / (T.ϑ (y + b) * T.ϑ (y + (a + β))))
    (hfin : (ThetaVanishingPlaces C T π b ∪ ThetaVanishingPlaces C T π (a + b₁) ∪ ThetaVanishingPlaces C T π β ∪
      ThetaVanishingPlaces C T π (a + β)).Finite) : φ = ψ * φ' := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  have hdiv := hbase.2.2.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hfin.infinite_compl
  intro V' hV'
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V')
  have hV'' : π V' = ZarhinThetaJacobians.cl T y' := hy'.symm
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hV'
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hV'
  have nz : ∀ x, V' ∉ ThetaVanishingPlaces C T π x → T.ϑ (y' + x) ≠ 0 :=
    fun x hx hz => hx ⟨y', hV'', hz⟩
  have z1 := nz _ n1
  have z2 := nz _ n2
  have z3 := nz _ n3
  have z4 := nz _ n4
  obtain ⟨m1, v1⟩ := hφ V' y' hV'' (mul_ne_zero z1 z2)
  obtain ⟨m2, v2⟩ := hψ V' y' hV'' (mul_ne_zero z2 z3)
  obtain ⟨m3, v3⟩ := hφ' V' y' hV'' (mul_ne_zero z1 z4)
  have le1 : ∀ f ∈ V'.1, V'.1.valuation f ≤ V'.1.valuation (un C V') ^ (-(0 : ℤ)) := by
    intro f hf; rw [neg_zero, zpow_zero]; exact (V'.1.valuation_le_one_iff _).2 hf
  have hm := LeadingCoefficientMul₂.mul_lead C (hu V') (hcf V').1 (hcf V').2.1 (hcf V').2.2.1
    (le1 ψ m2) (le1 φ' m3)
  rw [add_zero] at hm
  have hmem : ψ * φ' ∈ V'.1 := V'.1.mul_mem _ _ m2 m3
  refine valuation_sub_lt_one_of_constCoeff_eq C (hu V') (hcf V').2.1 (hcf V').2.2.1
    ((V'.1.valuation_le_one_iff _).2 hmem) ((V'.1.valuation_le_one_iff _).2 m1) ?_
  rw [hm, ← (hcf V').2.2.2 ψ m2, ← (hcf V').2.2.2 φ' m3, ← (hcf V').2.2.2 φ m1, v1, v2, v3]
  have z5 := nz _ n2
  field_simp

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part05
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.BasePointFreeFamily

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive ProjectionEigenSubmodule

def CharacterProjectionLinearMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) :
    C.F →ₗ[Ω] C.F where
  toFun := Δ.eh ρ ε
  map_add' := eh_map_add Δ ρ ε
  map_smul' := eh_map_smul Δ ρ ε

theorem characterProjection_mem_functionsOver (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (hρ : ∀ g, ρ g ∈ RationalAutomorphisms k C) (L : IntermediateField K Ω)
    (hk : k0 K k Ω ≤ L) (w : C.F) (hw : w ∈ C.FunctionSubfieldOver L) : Δ.eh ρ ε w ∈ C.FunctionSubfieldOver L := by
  have hDe := hDe2 p K k Ω hp hU C hC Δ
  refine sum_mem fun g _ => zsmul_mem ?_ _
  unfold CoordinateDerivation₂.sh
  have hL := ((hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).2.2.2.2.2.2.1 L hk).1
  exact mul_mem ((hL w).1 hw) ((hDe.2.2.2 L).2 _ ((hL Δ.t₀).1
    (Subfield.subset_closure (Or.inl Δ.h₀))))

theorem eigenForms_mem_span_rational (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (hG : ¬ p ∣ Fintype.card G) (hρ : ∀ g, ρ g ∈ RationalAutomorphisms k C)
    (hOd : IsAdmissibleClassFunction p Δ ρ ε) (c : Ω) (hc : c = Fintype.card G ∨ c = 0) (w : C.F) (hw : w ∈ Δ.FormsWithBoundedPoles 0)
    (he : Δ.eh ρ ε w = c • w) :
    w ∈ Submodule.span Ω ({x | x ∈ Δ.FormsWithBoundedPoles 0 ∧ x ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε x = c • x}) := by
  have : CharP K p := hU.1
  have hcΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set n := Fintype.card G
  have hn0 : (n : Ω) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hG
  have hDe := hDe2 p K k Ω hp hU C hC Δ
  have hOm : Δ.FormsWithBoundedPoles 0 = Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := by
    have := (hDe.2.2.2 (k0 K k Ω)).1 0
    simpa [CoordinateDerivation₂.FormsWithBoundedPoles, Cv.nInf, Cv.IsSpannedOverSubfield] using this
  let E := CharacterProjectionLinearMap Δ ρ ε
  let P : C.F →ₗ[Ω] C.F := if c = 0 then LinearMap.id - (n : Ω)⁻¹ • E else (n : Ω)⁻¹ • E
  have hEE : ∀ x, E (E x) = (n : Ω) • E x := fun x => by
    show Δ.eh ρ ε (Δ.eh ρ ε x) = _
    rw [characterSum_characterSum hAu0 p K k Ω hp hU C hC Δ ρ ε hρ hOd, Nat.cast_smul_eq_nsmul]; rfl
  have hPw : P w = w := by
    have he' : E w = c • w := he
    by_cases h0 : c = 0
    · simp only [P, if_pos h0, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, he',
        h0, zero_smul, smul_zero, sub_zero]
    · have hcn : c = n := hc.resolve_right h0
      simp only [P, if_neg h0, LinearMap.smul_apply, he', hcn, smul_smul, inv_mul_cancel₀ hn0,
        one_smul]
  have hPx : ∀ x ∈ (Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω), P x ∈ Δ.FormsWithBoundedPoles 0 ∧
      P x ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε (P x) = c • P x := by
    rintro x ⟨hx, hxk⟩
    have hEx : E x ∈ Δ.FormsWithBoundedPoles 0 := characterSum_mem_regularForms hAu0 p K k Ω hp hU C hC Δ ρ ε hρ x hx
    have hExk : E x ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
      characterProjection_mem_functionsOver hAu0 hDe2 p K k Ω hp hU C hC Δ ρ ε hρ _ le_rfl x hxk
    have hsk : ∀ (a : Ω) (y : C.F), y ∈ C.FunctionSubfieldOver (k0 K k Ω) → a ∈ k0 K k Ω →
        a • y ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun a y hy ha => by
      rw [Algebra.smul_def]; exact mul_mem (Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)) hy
    have hnk : (n : Ω)⁻¹ ∈ k0 K k Ω := inv_mem (natCast_mem _ _)
    have hEP : E (P x) = c • P x := by
      by_cases h0 : c = 0
      · simp only [P, if_pos h0, map_sub, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.smul_apply, map_smul, hEE, smul_smul, inv_mul_cancel₀ hn0, one_smul, sub_self,
          h0, zero_smul]
      · have hcn : c = n := hc.resolve_right h0
        simp only [P, if_neg h0, LinearMap.smul_apply, map_smul, hEE, hcn]
        rw [smul_comm]
    by_cases h0 : c = 0
    · simp only [P, if_pos h0, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]
      refine ⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hEx), sub_mem hxk (hsk _ _ hExk hnk), ?_⟩
      have := hEP; simp only [P, if_pos h0, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply] at this; exact this
    · simp only [P, if_neg h0, LinearMap.smul_apply]
      refine ⟨Submodule.smul_mem _ _ hEx, hsk _ _ hExk hnk, ?_⟩
      have := hEP; simp only [P, if_neg h0, LinearMap.smul_apply] at this; exact this
  rw [hOm] at hw
  obtain ⟨m, a, b, hab⟩ := Submodule.mem_span_set'.1 hw
  rw [← hPw, ← hab, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hPx _ (b i).2))

theorem complementBasis_of_automorphism (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) : ComplementBasis := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ G _ _ ρ ε hG hρ hOd
  let S' : Submodule Ω C.F := EigenSubmodule₂ Δ ρ ε 0 ⊓ Δ.FormsWithBoundedPoles 0
  have hfd0 : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := ((hC.2.1).1 _).1
  have hfd : FiniteDimensional Ω S' := Submodule.finiteDimensional_of_le inf_le_right
  set Sx : Set C.F := {x | x ∈ Δ.FormsWithBoundedPoles 0 ∧ x ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ Δ.eh ρ ε x = (0 : Ω) • x}
  have hS : S' = Submodule.span Ω Sx := by
    apply le_antisymm
    · rintro w ⟨hw1, hw2⟩
      exact eigenForms_mem_span_rational hAu0 hDe2 p K k Ω hp hU C hC Δ ρ ε hG hρ hOd 0 (Or.inr rfl) w hw2 hw1
    · refine Submodule.span_le.2 ?_
      rintro x ⟨h1, -, h3⟩
      exact ⟨h3, h1⟩
  obtain ⟨h, hhS, hli, hsph⟩ := BasisFromSpanningSet.basis_in S' Sx hS _ rfl
  refine ⟨_, h, fun i => ⟨(hhS i).1, (hhS i).2.1, by have := (hhS i).2.2; simpa using this⟩, hli,
    ?_⟩
  intro w hw he
  rw [hsph]
  exact ⟨show Δ.eh ρ ε w = (0 : Ω) • w by rw [he, zero_smul], hw⟩

end PadicSections.G.Mv

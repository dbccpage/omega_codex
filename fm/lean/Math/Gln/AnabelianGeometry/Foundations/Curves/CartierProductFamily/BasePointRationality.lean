import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.TensorBasis
import Gln.AnabelianGeometry.Foundations.FieldTheory.FieldOfDefinition.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator

noncomputable section

open Classical

namespace PadicSections.G.BasePointRationality

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GaloisActionBiforms PadicSections.G.BiformFamilyDimension

theorem at_a0 (hDe2 : DerivationStatementTwo) (hKta : Kta) (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hm1 : Mor k C₁ T π₁) (hm2 : Mor k C₂ T π₂)
    {U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)} (hU : Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U)
    {a₀ : T.M} (ha₀ : T.Gen h (k0 K k Ω) a₀) :
    ∃ (D : C₁.Dv × C₂.Dv) (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂) (g : ι₁ → C₁.F)
      (g' : ι₂ → C₂.F) (S : Finset Ω) (r : ℕ),
      K2 T π₁ π₂ a₀ D ∧ D.1 ∈ RationallySpannedDivisors C₁ (k0 K k Ω ⊔ T.fl a₀) ∧ D.2 ∈ RationallySpannedDivisors C₂ (k0 K k Ω ⊔ T.fl a₀) ∧
      (∀ i, g i ∈ C₁.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a₀)) ∧ (∀ j, g' j ∈ C₂.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a₀)) ∧
      (∀ s ∈ S, s ^ p ^ r ∈ k0 K k Ω ⊔ T.fl a₀) ∧
      ∀ L' : IntermediateField K Ω, k0 K k Ω ⊔ T.fl a₀ ≤ L' → (S : Set Ω) ⊆ L' →
        U a₀ D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) ≤ Submodule.span Ω {t | t ∈ U a₀ D ⊓
          Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) ∧ ∃ x : ι₁ × ι₂ → Ω, (∀ k, x k ∈ L') ∧
            t = ∑ k, x k • (g k.1 ⊗ₜ[Ω] g' k.2)} := by
  set L₀ := k0 K k Ω ⊔ T.fl a₀ with hL₀
  obtain ⟨E₁, hE₁, e₁, he₁⟩ := hKta p K k Ω hp hUm C₁ h1 h T hT π₁ hm1 a₀
  obtain ⟨E₂, hE₂, e₂, he₂⟩ := hKta p K k Ω hp hUm C₂ h2 h T hT π₂ hm2 a₀
  set D : C₁.Dv × C₂.Dv := (E₁, E₂) with hD
  have hK : K2 T π₁ π₂ a₀ D := ⟨⟨e₁, he₁.1⟩, ⟨e₂, he₂.1⟩⟩
  obtain ⟨ι₁, _, g, hg, hli, hsp⟩ := PadicSections.G.BiformBasisCoordinates.exists_basis_forms_functionsOver hDe2 hp hUm h1 Δ₁ hE₁
  obtain ⟨ι₂, _, g', hg', hli', hsp'⟩ := PadicSections.G.BiformBasisCoordinates.exists_basis_forms_functionsOver hDe2 hp hUm h2 Δ₂ hE₂
  obtain ⟨-, hspan⟩ := PadicSections.G.BiformBasisCoordinates.tmul_basis_span_eq_biforms Δ₁ Δ₂ D g g' hli hli' hsp hsp'
  set X₀ := U a₀ D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) with hX₀
  have hF1 := fam_meet hTn2 hCa0 hDe2 hp hUm h1 h2 Δ₁ Δ₂ hU
  set e : ι₁ × ι₂ → TensorFunctionField C₁ C₂ := fun k => g k.1 ⊗ₜ[Ω] g' k.2 with he
  set N := Fintype.card (ι₁ × ι₂)
  set eq := Fintype.equivFin (ι₁ × ι₂)
  set φ : (Fin N → Ω) →ₗ[Ω] TensorFunctionField C₁ C₂ :=
    (Fintype.linearCombination Ω e) ∘ₗ (LinearMap.funLeft Ω Ω eq) with hφ
  have hφx : ∀ x : Fin N → Ω, φ x = ∑ k, x (eq k) • e k := fun x => by
    simp [hφ, Fintype.linearCombination_apply, LinearMap.funLeft_apply]
  set W := X₀.comap φ with hW
  obtain ⟨S, hS1, hS2⟩ := fd_of K Ω N W
  have hfixD : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L₀, σ c = c) →
      (C₁.gs σ D.1, C₂.gs σ D.2) = D := fun σ hσ => by
    rw [PadicSections.G.DivisorDegreeGaloisFixed.galoisConj_eq_self_of_mem_gl hp hUm h1 σ hσ hE₁, PadicSections.G.DivisorDegreeGaloisFixed.galoisConj_eq_self_of_mem_gl hp hUm h2 σ hσ hE₂]
  have hstab : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L₀, σ c = c) → ∀ x ∈ W, (fun i => σ (x i)) ∈ W := by
    intro σ hσ x hx
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c ((le_sup_left : k0 K k Ω ≤ L₀) hc)
    have hσfl : ∀ c ∈ T.fl a₀, σ c = c := fun c hc => hσ c ((le_sup_right : T.fl a₀ ≤ L₀) hc)
    have hy : σ • a₀ - a₀ ∈ T.Λ := hT.o5e a₀ σ hσfl
    have h4 := (hF1 a₀ D ha₀ hK).2.2.2.1 σ hσk (φ x) hx
    rw [hfixD σ hσ] at h4
    have e2 : σ • a₀ = a₀ + (σ • a₀ - a₀) := by abel
    rw [e2, (hF1 a₀ D ha₀ hK).2.1 _ hy] at h4
    show φ (fun i => σ (x i)) ∈ X₀
    have : TensorGaloisAction C₁ C₂ σ (φ x) = φ (fun i => σ (x i)) := by
      rw [hφx, hφx, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sg2_semi hTn2 hp hUm h1 h2 Δ₁ Δ₂, he, sg2_tmul hTn2 hp hUm h1 h2 Δ₁ Δ₂,
        lift_fixes_rational_functions C₁ h1 σ L₀ hσ _ (hg k.1).1, lift_fixes_rational_functions C₂ h2 σ L₀ hσ _ (hg' k.2).1]
    rw [← this]
    exact h4
  have hSfix : ∀ s ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L₀, σ c = c) → σ s = s :=
    fun s hs σ hσ => hS2 σ (hstab σ hσ) s hs
  have hrad : ∀ s ∈ S, ∃ e : ℕ, s ^ p ^ e ∈ L₀ := by
    intro s hs
    obtain ⟨L', hCl, hFx⟩ := hT.o5h a₀
    have hk0L : k0 K k Ω ≤ L' := baseFixedField_le_of_closed hUm L' hCl
    have hflL : T.fl a₀ ≤ L' :=
      PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T L' ((Products₂.c0 p K k Ω hp hUm).2.1 L' hCl).2 hT.o5f hFx
    have hL₀L : L₀ ≤ L' := sup_le hk0L hflL
    have hsL : s ∈ L' := ((Products₂.c0 p K k Ω hp hUm).2.1 L' hCl).2 s (fun σ hσ =>
      hSfix s hs σ (fun c hc => hσ c (hL₀L hc)))
    exact fixedElementHasPowerInField_holds p K k Ω hp hUm L₀ L' s le_sup_left hL₀L hsL hCl.2 (hSfix s hs)
  let er : Ω → ℕ := fun s => if hs : s ∈ S then Classical.choose (hrad s hs) else 0
  refine ⟨D, ι₁, ι₂, inferInstance, inferInstance, g, g', S, S.sup er, hK, hE₁, hE₂,
    fun i => (hg i).1, fun j => (hg' j).1, ?_, ?_⟩
  · intro s hs
    have h1s : s ^ p ^ er s ∈ L₀ := by simp only [er, dif_pos hs]; exact Classical.choose_spec (hrad s hs)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := er) hs)
    rw [hd, pow_add, pow_mul]
    exact pow_mem h1s _
  · intro L' hL' hSL t ht
    have hWsp := (hS1 L').mpr hSL
    have htO : t ∈ TensorDifferentials Δ₁ Δ₂ D := (hF1 a₀ D ha₀ hK).1 ht
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at htO
    obtain ⟨c, hc⟩ := htO
    set x : Fin N → Ω := fun i => c (eq.symm i)
    have hφc : φ x = t := by rw [hφx, ← hc]; simp [x]
    have hxW : x ∈ W := by show φ x ∈ X₀; rw [hφc]; exact ht
    rw [hWsp] at hxW
    have hmap : Submodule.map φ (Submodule.span Ω {x | x ∈ W ∧ ∀ i, x i ∈ L'}) ≤
        Submodule.span Ω {t | t ∈ X₀ ∧ ∃ x : ι₁ × ι₂ → Ω, (∀ k, x k ∈ L') ∧
          t = ∑ k, x k • (g k.1 ⊗ₜ[Ω] g' k.2)} := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨y, ⟨hyW, hyL⟩, rfl⟩
      exact ⟨hyW, fun k => y (eq k), fun k => hyL _, hφx y⟩
    rw [← hφc]
    exact hmap (Submodule.mem_map_of_mem hxW)

end PadicSections.G.BasePointRationality

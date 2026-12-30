import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.DegreeLinearInLevel

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem exists_least_field_containing_pointField (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (τ : Ω)
    (hτ : Transcendental k τ) (y : T.M) (hy : IsAlgebraicOverSimpleExtension k T τ y) :
    ∃ E0 : IntermediateField k Ω, IsFunField k E0 ∧ τ ∈ E0 ∧ (∀ a ∈ T.fl y, a ∈ E0) ∧
      IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E0 ≠ 0 ∧
      ∀ E : IntermediateField k Ω, τ ∈ E → (∀ a ∈ T.fl y, a ∈ E) → E0 ≤ E := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨s, hs⟩ := hT.o5a y
  have hsfl : ∀ x ∈ (s : Set Ω), x ∈ T.fl y := by
    intro x hx; rw [← hs]; exact IntermediateField.subset_adjoin _ _ hx
  have hle : IntermediateField.adjoin k {τ} ≤ IntermediateField.adjoin k (insert τ (s : Set Ω)) :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
  have hr : IntermediateField.relfinrank (IntermediateField.adjoin k {τ})
      (IntermediateField.adjoin k (insert τ (s : Set Ω))) ≠ 0 := by
    rw [MarkedLineValuations.relfinrank_adjoin_eq_finrank_adjoin τ _ (Set.mem_insert _ _)]
    have : FiniteDimensional (IntermediateField.adjoin k {τ})
        (IntermediateField.adjoin (IntermediateField.adjoin k {τ}) (insert τ (s : Set Ω))) := by
      refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
      rcases hx with rfl | hx
      · exact isIntegral_algebraMap (x := (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ :
          IntermediateField.adjoin k {x}))
      · exact (hy x (hsfl x hx)).isIntegral
    exact (Module.finrank_pos).ne'
  refine ⟨IntermediateField.adjoin k (insert τ (s : Set Ω)), ?_, ?_, ?_, hr, ?_⟩
  · exact AdjoinRelativeDegree.fun_le (MarkedLineValuations.isFunField_adjoin_transcendental₂ (mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed₃ (k := k) (Ω := Ω)) hτ) hle hr
  · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  · intro a ha
    have hle2 : T.fl y ≤ (IntermediateField.adjoin k (insert τ (s : Set Ω))).restrictScalars K := by
      rw [← hs, IntermediateField.adjoin_le_iff]
      intro x hx
      exact (IntermediateField.mem_restrictScalars K).2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hx))
    exact (IntermediateField.mem_restrictScalars K).1 (hle2 ha)
  · intro E hτE hflE
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact hτE
    · exact hflE x (hsfl x hx)

theorem height_existsUnique_of (hC0 : C0) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hSp0 : RingHomExtendsToSpecialization) (hPj : PolarDivisorStatement)
    (hDv : Dv) : HtE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y hy
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨E0, hE0, hτ0, hfl0, hr0, hmin⟩ := exists_least_field_containing_pointField hU T hT τ hτ y hy
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  obtain ⟨N0, ψ0, hB0⟩ := exists_basePointFree_family hC0 hS0a hp hU T hT 2 0 le_rfl hFx0
  obtain ⟨d0, hd0⟩ := exists_isPolarDegree hC0 hS0a hPj hp hU T hT E0 hE0 y hfl0 hB0
  have hQ0 : ExistsFamilyOfPolarDegree E0 T y 2 0 d0 := ⟨N0, ψ0, hB0, hd0⟩
  set r0 : ℕ := IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E0 with hyp473
  have hr0q : (r0 : ℚ) ≠ 0 := by exact_mod_cast hr0
  obtain ⟨c0, a0, D0, hψ0, hD0, hdeg0⟩ := hd0
  have hinst : ∀ x, IsHt k T τ y x → (2 * d0 : ℚ) = 2 * x * r0 := by
    intro x hx
    have := hx E0 hE0 hτ0 hfl0 2 0 N0 ψ0 c0 a0 D0 hB0 hψ0 hD0
    rw [hdeg0] at this
    push_cast at this ⊢
    linarith
  refine ⟨⟨(d0 : ℚ) / r0, ?_⟩, ?_, ?_⟩
  · intro E hE hτE hflE n A N ψ c a D hB hψ hD
    have hle := hmin E hτE hflE
    obtain ⟨d1, hd1⟩ := exists_isPolarDegree hC0 hS0a hPj hp hU T hT E0 hE0 y hfl0 hB
    have hmain := two_mul_polarDegree_eq hC0 hS0a hS0b hS0c hSp0 hPj hDv hp hU T hT E0 hE0 y hfl0 d0 hQ0
      n A d1 ⟨N, ψ, hB, hd1⟩
    have hup := isPolarDegree_relfinrank_mul hC0 hS0a hPj hp hU T hT E0 E hle hE0 hE y hB hd1
    have hsame := isPolarDegree_eq_of_basePointFree hC0 hS0b hSp0 hPj hp hU T hT E hE y hflE hB hB
      (⟨c, a, D, hψ, hD, rfl⟩ : IsPolarDegree E T y ψ D.deg) hup
    have htow := IntermediateField.relfinrank_mul_relfinrank
      (IntermediateField.adjoin_simple_le_iff.2 hτ0) hle
    rw [← htow, hsame]
    have hmq : (2 * d1 : ℚ) = n * d0 := by exact_mod_cast hmain
    push_cast
    field_simp
    rw [← hyp473]
    linear_combination ((IntermediateField.relfinrank E0 E : ℚ) * (r0 : ℚ)) * hmq
  · intro x x' hx hx'
    have h1 := hinst x hx
    have h2 := hinst x' hx'
    have : (2 * r0 : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ this
    linarith
  · intro x hx
    have h1 := hinst x hx
    have ha0 : a0 ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hB0.2.2.2 y
      exact hi (by rw [hψ0, h0]; simp)
    obtain ⟨D1, ⟨hD1, hu⟩, hnn, -⟩ := hPj k Ω E0 E0 le_rfl (Fin N0) a0 hE0 hE0 ha0
    have : D0 = D1 := hu D0 hD0
    rw [← this, hdeg0] at hnn
    have hpos : (0 : ℚ) < r0 := by positivity
    have : (0 : ℚ) ≤ d0 := by exact_mod_cast hnn
    nlinarith

end PadicSections.G.ZarhinThetaJacobians

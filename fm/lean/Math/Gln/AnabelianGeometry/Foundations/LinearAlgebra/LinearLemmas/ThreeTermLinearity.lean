import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals

namespace PadicSections.G.Mv

open TensorProduct

private lemma eq_zero_of_tmul_eq_zero_right {R Y Y' : Type} [Field R] [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y'] {x : Y} {y : Y'} (hx : x ≠ 0) (h : x ⊗ₜ[R] y = 0) : y = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one R hx
  have := congrArg ((TensorProduct.lid R Y').toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id) h
  simpa [hφ] using this

private lemma eq_zero_of_tmul_eq_zero_left {R Y Y' : Type} [Field R] [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y'] {x : Y} {y : Y'} (hy : y ≠ 0) (h : x ⊗ₜ[R] y = 0) : x = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one R hy
  have := congrArg ((TensorProduct.rid R Y).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ) h
  simpa [hφ] using this

private lemma eq_zero_of_finrank_eq_of_trivial {R Y Y' : Type} [Field R] [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y'] [FiniteDimensional R Y] [FiniteDimensional R Y']
    (h : Module.finrank R Y = Module.finrank R Y') (h0 : ∀ y : Y, y = 0) : ∀ y : Y', y = 0 :=
  finrank_zero_iff_forall_zero.mp (h ▸ finrank_zero_iff_forall_zero.mpr h0)

theorem lin3_of : Lin3 := by
  intro R _ Y Y' Z Z' I _ _ _ _ _ _ _ _ _ _ _ _ hY hZ β β' hβ hβ' A B hP hAB
  have kY : ∀ (y : Y) (η : Y'), (∀ i, β i y η = 0) → y ⊗ₜ[R] η = 0 :=
    fun y η h => hβ _ (fun i => by simpa using h i)
  have kZ : ∀ (z : Z) (η : Z'), (∀ i, β' i z η = 0) → z ⊗ₜ[R] η = 0 :=
    fun z η h => hβ' _ (fun i => by simpa using h i)
  have hAB0 : ∀ y : Y, y ≠ 0 → A y = 0 → B = 0 := by
    intro y hy hAy; ext η
    exact eq_zero_of_tmul_eq_zero_right hy (kY _ _ (fun i => by rw [← hP, hAy]; simp))
  have hBA0 : ∀ η : Z', η ≠ 0 → B η = 0 → A = 0 := by
    intro η hη hBη; ext y
    exact eq_zero_of_tmul_eq_zero_left hη (kZ _ _ (fun i => by rw [hP, hBη]; simp))
  have hA0 : A = 0 → B = 0 := by
    intro hA; ext η
    by_cases hy : ∃ y : Y, y ≠ 0
    · obtain ⟨y, hy⟩ := hy; exact LinearMap.congr_fun (hAB0 y hy (by simp [hA])) η
    · push Not at hy; exact eq_zero_of_finrank_eq_of_trivial hY hy _
  have hB0 : B = 0 → A = 0 := by
    intro hB; ext y
    by_cases hη : ∃ η : Z', η ≠ 0
    · obtain ⟨η, hη⟩ := hη; exact LinearMap.congr_fun (hBA0 η hη (by simp [hB])) y
    · push Not at hη; exact eq_zero_of_finrank_eq_of_trivial hZ.symm hη _
  have iA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro y hAy; by_contra hy
    have hB := hAB0 y hy hAy
    rcases hAB with h | h
    · exact h (hB0 hB)
    · exact h hB
  have iB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro η hBη; by_contra hη
    have hA := hBA0 η hη hBη
    rcases hAB with h | h
    · exact h hA
    · exact h (hA0 hA)
  have r1 := LinearMap.finrank_le_finrank_of_injective iA
  have r2 := LinearMap.finrank_le_finrank_of_injective iB
  have eYZ : Module.finrank R Y = Module.finrank R Z := by omega
  have eZY : Module.finrank R Z' = Module.finrank R Y' := by omega
  have bA : Function.Bijective A := ⟨iA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eYZ).mp iA⟩
  have bB : Function.Bijective B := ⟨iB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eZY).mp iB⟩
  refine ⟨bA, bB, ?_⟩
  intro A' B' hP'
  let e := LinearEquiv.ofBijective A bA
  let C : Y →ₗ[R] Y := e.symm.toLinearMap ∘ₗ A'
  have hC : ∀ y, A (C y) = A' y := fun y => by
    show e (e.symm (A' y)) = A' y
    exact e.apply_symm_apply _
  have key : ∀ (y : Y) (η : Z'), (C y) ⊗ₜ[R] (B η) = y ⊗ₜ[R] (B' η) := by
    intro y η
    rw [← sub_eq_zero]
    apply hβ
    intro i
    simp only [map_sub, TensorProduct.lift.tmul]
    rw [← hP, ← hP', hC, sub_self]
  by_cases hz : ∃ η₀ : Z', η₀ ≠ 0
  · obtain ⟨η₀, hη₀⟩ := hz
    have hBη₀ : B η₀ ≠ 0 := fun h => hη₀ (iB (by rw [h, map_zero]))
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one R hBη₀
    refine ⟨φ (B' η₀), ?_, ?_⟩
    · have hCy : ∀ y, C y = φ (B' η₀) • y := by
        intro y
        have := congrArg ((TensorProduct.rid R Y).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ) (key y η₀)
        simpa [hφ] using this
      ext y
      rw [← hC, hCy, map_smul]; rfl
    · ext η
      have hCy : ∀ y, C y = φ (B' η₀) • y := by
        intro y
        have := congrArg ((TensorProduct.rid R Y).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ) (key y η₀)
        simpa [hφ] using this
      by_cases hy : ∃ y : Y, y ≠ 0
      · obtain ⟨y, hy⟩ := hy
        have h2 := key y η
        rw [hCy, TensorProduct.smul_tmul, ← sub_eq_zero, ← TensorProduct.tmul_sub] at h2
        have := eq_zero_of_tmul_eq_zero_right hy h2
        rw [sub_eq_zero] at this
        simp [this]
      · push Not at hy; exact (eq_zero_of_finrank_eq_of_trivial hY hy _).trans (eq_zero_of_finrank_eq_of_trivial hY hy _).symm
  · push Not at hz
    have hz' : ∀ z : Z, z = 0 := eq_zero_of_finrank_eq_of_trivial hZ.symm hz
    refine ⟨0, ?_, ?_⟩
    · ext y; exact (hz' _).trans (hz' _).symm
    · ext η; rw [hz η]; simp
end PadicSections.G.Mv

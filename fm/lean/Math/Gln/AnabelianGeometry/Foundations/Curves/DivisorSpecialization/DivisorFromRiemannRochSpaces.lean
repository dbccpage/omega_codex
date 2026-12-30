import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.SpecializationsAgree
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.RiemannRochLargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeZero

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem inL_inf {C : Cv K Ω} {A A' : C.Dv} {f : C.F} (h : B.InL A f) (h' : B.InL A' f) :
    B.InL (A ⊓ A') f := by
  intro V t ht
  rw [Finsupp.inf_apply]
  rcases le_total (A V) (A' V) with hle | hle
  · rw [inf_eq_left.mpr hle]; exact h V t ht
  · rw [inf_eq_right.mpr hle]; exact h' V t ht

theorem riemannRochSpace_inf_le [IsAlgClosed Ω] {C : Cv K Ω} (A A' : C.Dv) :
    B.LSp A ⊓ B.LSp A' ≤ B.LSp (A ⊓ A') := by
  intro f hf
  rw [Submodule.mem_inf] at hf
  obtain ⟨h1, h2⟩ := hf
  rw [FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃] at h1 h2 ⊢
  exact inL_inf h1 h2

end

theorem key_divisor_eq_of_riemannRoch_space_eq {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {M D : C.Dv} (N : ℕ) (hD : B.HDiv.deg D = 0) (hN : 2 * (C.g : ℤ) - 1 ≤ B.HDiv.deg M + N)
    (hMD : M ≤ D) (hLD : B.LSp (D + C.nInf N) = B.LSp (M + C.nInf N)) : M = D := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hdegM : B.HDiv.deg (M + C.nInf N) = B.HDiv.deg M + N := by
    rw [PointDivisorDegreeEll.deg_add, PointDivisorDegreeEll.deg_nInf hU hC]
  have hdegD : B.HDiv.deg (D + C.nInf N) = N := by
    rw [PointDivisorDegreeEll.deg_add, PointDivisorDegreeEll.deg_nInf hU hC, hD, zero_add]
  have hMD' : B.HDiv.deg M ≤ 0 := by
    have h0 : ∀ V, 0 ≤ (D - M) V := fun V => by
      rw [Finsupp.sub_apply]; exact sub_nonneg.mpr (hMD V)
    have hdm : B.HDiv.deg (D - M) = - B.HDiv.deg M := by rw [PointDivisorDegreeEll.deg_sub, hD, zero_sub]
    by_contra hpos
    push Not at hpos
    have hnn : 0 ≤ B.HDiv.deg (D - M) := by
      unfold B.HDiv.deg
      refine Finsupp.sum_nonneg fun V _ => mul_nonneg (h0 V) (Nat.cast_nonneg _)
    linarith
  have hrrD := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (D + C.nInf N) (by rw [hdegD]; linarith)
  have hrrM := LargeDegreeRiemannRoch.riemann_roch_of_large_degree hU C hC (M + C.nInf N) (by rw [hdegM]; linarith)
  have hℓ : C.ℓ (D + C.nInf N) = C.ℓ (M + C.nInf N) := by unfold Cv.ℓ; rw [hLD]
  rw [hℓ, hrrM, hdegM, hdegD] at hrrD
  have hdM : B.HDiv.deg (D - M) = 0 := by rw [PointDivisorDegreeEll.deg_sub, hD]; linarith
  have h0 : D - M = 0 := divisor_eq_zero_of_nonneg_of_deg_eq_zero₄ hC.1 (fun V => by
    rw [Finsupp.sub_apply]; exact sub_nonneg.mpr (hMD V)) hdM
  exact (sub_eq_zero.mp h0).symm

theorem divisor_eq_of_LSp_eq {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {D₁ D₂ : C.Dv} (hd₁ : B.HDiv.deg D₁ = 0) (hd₂ : B.HDiv.deg D₂ = 0) (N₀ : ℕ)
    (hL : ∀ N : ℕ, N₀ ≤ N → B.LSp (D₁ + C.nInf N) = B.LSp (D₂ + C.nInf N)) : D₁ = D₂ := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hinf : ∀ N : ℕ, (D₁ + C.nInf N) ⊓ (D₂ + C.nInf N) = D₁ ⊓ D₂ + C.nInf N := by
    intro N; ext V
    rw [Finsupp.inf_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.inf_apply]
    exact min_add_add_right _ _ _
  obtain ⟨N, hN₀, hNg⟩ : ∃ N : ℕ, N₀ ≤ N ∧ 2 * (C.g : ℤ) - 1 ≤ B.HDiv.deg (D₁ ⊓ D₂) + N := by
    refine ⟨N₀ + 2 * C.g + (-(B.HDiv.deg (D₁ ⊓ D₂))).toNat, by omega, ?_⟩
    push_cast
    have := Int.self_le_toNat (-(B.HDiv.deg (D₁ ⊓ D₂)))
    linarith
  have hsub : B.LSp (D₁ + C.nInf N) ≤ B.LSp (D₁ ⊓ D₂ + C.nInf N) := by
    have := riemannRochSpace_inf_le (C := C) (D₁ + C.nInf N) (D₂ + C.nInf N)
    rw [hinf, ← hL N hN₀, inf_idem] at this
    exact this
  have hge1 : B.LSp (D₁ ⊓ D₂ + C.nInf N) ≤ B.LSp (D₁ + C.nInf N) :=
    RiemannRochExistencePlaces.riemannRochSpace_mono₁₃ C (fun V => by
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.inf_apply]; have := min_le_left (D₁ V) (D₂ V); omega)
  have hge2 : B.LSp (D₁ ⊓ D₂ + C.nInf N) ≤ B.LSp (D₂ + C.nInf N) :=
    RiemannRochExistencePlaces.riemannRochSpace_mono₁₃ C (fun V => by
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.inf_apply]; have := min_le_right (D₁ V) (D₂ V); omega)
  have e1 := key_divisor_eq_of_riemannRoch_space_eq hU hC N hd₁ hNg (fun V => by rw [Finsupp.inf_apply]; exact inf_le_left) (le_antisymm hsub hge1)
  have e2 := key_divisor_eq_of_riemannRoch_space_eq hU hC N hd₂ hNg (fun V => by rw [Finsupp.inf_apply]; exact inf_le_right)
    (le_antisymm (by rw [← hL N hN₀]; exact hsub) hge2)
  exact e1.symm.trans e2

end PadicSections.G.Mv

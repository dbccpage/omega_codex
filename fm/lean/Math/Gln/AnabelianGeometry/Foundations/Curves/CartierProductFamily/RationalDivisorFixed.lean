import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.RiemannRochSpaceInvariant

noncomputable section

open Classical

namespace PadicSections.G.DivisorDegreeGaloisFixed

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GaloisLiftRiemannRochSpace

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem deg_eq_sum {C : Cv K Ω} (hC : C.IsCurveModel) (hU : IsUniversalDomain p K k Ω) (X : C.Dv) :
    B.HDiv.deg X = X.sum fun _ n => n := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hd := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.2.1
  unfold B.HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hd V]; simp

theorem eff_zero {C : Cv K Ω} (hC : C.IsCurveModel) (hU : IsUniversalDomain p K k Ω) (E : C.Dv) (h0 : ∀ V, 0 ≤ E V)
    (hd : B.HDiv.deg E = 0) : E = 0 := by
  rw [deg_eq_sum hC hU] at hd
  unfold Finsupp.sum at hd
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => h0 V)).mp hd
  ext V
  by_cases hV : V ∈ E.support
  · exact this V hV
  · simpa using hV

theorem deg_inf {C : Cv K Ω} (hC : C.IsCurveModel) (hU : IsUniversalDomain p K k Ω) (N : ℤ) : B.HDiv.deg (C.nInf N) = N := by
  rw [deg_eq_sum hC hU]
  unfold Cv.nInf
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index rfl]

theorem galoisConj_eq_self_of_mem_gl (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    {L : IntermediateField K Ω} (hσ : ∀ c ∈ L, σ c = c) {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) :
    C.gs σ D = D := by
  have : IsAlgClosed Ω := hU.2.2.1
  set D' := C.gs σ D with hD'
  have hdeg' : B.HDiv.deg D' = B.HDiv.deg D := DivisorPushAutomorphism.deg_push (C.lift σ) D
  set M : C.Dv := Finsupp.zipWith min (min_self 0) D D' with hM
  have hM1 : ∀ V, M V ≤ D V := fun V => by simp [hM, Finsupp.zipWith_apply]
  have hM2 : ∀ V, M V ≤ D' V := fun V => by simp [hM, Finsupp.zipWith_apply]
  have hsp : ∀ N : ℤ, B.LSp (M + C.nInf N) = B.LSp (D + C.nInf N) := by
    intro N
    refine le_antisymm (RiemannRochInterpolation.riemannRochSpace_mono fun V => by simp [hM1 V]) ?_
    intro f hf
    have hf' : f ∈ B.LSp (D' + C.nInf N) := by rw [riemannRochSpace_galois_add_eq hp hU hC σ hσ hD N]; exact hf
    rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃] at hf hf' ⊢
    intro V t ht
    have e1 := hf V t ht
    have e2 := hf' V t ht
    have hMV : M V = min (D V) (D' V) := by simp [hM, Finsupp.zipWith_apply]
    simp only [Finsupp.add_apply] at e1 e2 ⊢
    rw [hMV]
    rcases le_total (D V) (D' V) with h | h
    · rw [min_eq_left h]; exact e1
    · rw [min_eq_right h]; exact e2
  have hg := hC.2.1
  have hdM : B.HDiv.deg M ≤ B.HDiv.deg D := by
    have hE : ∀ V, 0 ≤ (D - M) V := fun V => by simp [hM1 V]
    rw [deg_eq_sum hC hU, deg_eq_sum hC hU]
    have : (D - M).sum (fun _ n => n) = D.sum (fun _ n => n) - M.sum (fun _ n => n) :=
      Finsupp.sum_sub_index (fun _ _ _ => rfl)
    have h0 : 0 ≤ (D - M).sum (fun _ n => n) := Finset.sum_nonneg fun V _ => hE V
    linarith
  set N : ℤ := 2 * (C.g : ℤ) + |B.HDiv.deg M| with hN
  have norms_le_uniformBound : ∀ X : C.Dv, B.HDiv.deg M ≤ B.HDiv.deg X →
      (Module.finrank Ω (B.LSp (X + C.nInf N)) : ℤ) = B.HDiv.deg X + N + 1 - C.g := by
    intro X hX
    have := PadicSections.G.RiemannRochFunctionOrders.riemannRoch_finrank_eq_of_le_deg hC.1 C.g hg (X + C.nInf N) (by
      rw [RiemannRochInterpolation.deg_add, deg_inf hC hU]
      have := le_abs_self (B.HDiv.deg M)
      have := neg_abs_le (B.HDiv.deg M)
      linarith)
    rw [this, RiemannRochInterpolation.deg_add, deg_inf hC hU]
  have hMD : B.HDiv.deg M = B.HDiv.deg D := by
    have h1 := norms_le_uniformBound M le_rfl
    have h2 := norms_le_uniformBound D hdM
    rw [hsp N] at h1
    linarith
  have hMD' : B.HDiv.deg M = B.HDiv.deg D' := hMD.trans hdeg'.symm
  have eq1 : D - M = 0 := eff_zero hC hU _ (fun V => by simp [hM1 V]) (by
    rw [RiemannRochInterpolation.deg_sub, hMD, sub_self])
  have eq2 : D' - M = 0 := eff_zero hC hU _ (fun V => by simp [hM2 V]) (by
    rw [RiemannRochInterpolation.deg_sub, ← hMD', sub_self])
  rw [sub_eq_zero] at eq1 eq2
  rw [eq2, eq1]

end PadicSections.G.DivisorDegreeGaloisFixed

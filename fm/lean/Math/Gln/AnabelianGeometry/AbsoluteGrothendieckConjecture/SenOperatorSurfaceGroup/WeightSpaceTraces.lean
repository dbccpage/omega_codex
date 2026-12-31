import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.WeightSpaceTraces
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.WeightSpaceTraces₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem galExistsC_of (hTH : SurfaceSenOperatorExists p) : GaloisSurfaceSenConjOperatorsExist p := by
  intro H0 F _ _ _ _ _ _ ρ hG N hN hNo d
  obtain ⟨-, ⟨Th, hTh⟩, -, -, hC⟩ := hTH H0 F ρ hG N hN hNo
  obtain ⟨⟨c, hc⟩, -, -⟩ := hC d
  exact ⟨Th, c, hTh, hc⟩

theorem aeval_apply_eq_eval_smul_of_eigenvector₂ {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
    (Th : Module.End ℂ_[p] M) (P : ℂ_[p][X]) (i : ℂ_[p]) (v : M) (h : Th v = i • v) :
    aeval Th P v = P.eval i • v := by
  by_cases hv : v = 0
  · simp [hv]
  exact Module.End.aeval_apply_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩)

theorem aeval_prod_X_sub_C_intCast {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
    (Th : Module.End ℂ_[p] M) (T : Finset ℤ) :
    aeval Th (∏ t ∈ T, (X - C (t : ℂ_[p]))) = aeval Th (∏ t ∈ T, (X - C t) : ℤ[X]) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, map_mul, ih]
    congr 1
    simp [map_sub, map_intCast]

theorem galois_surfaceWeightTraceVanishing_of_senTraceVanishing (hGal : GaloisSurfaceSenTraceVanishing p) (hTH : SurfaceSenOperatorExists p) : GaloisSurfaceWeightTraceVanishing p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL N hN hNo k d Th c pk hk hk1 hTh hc
    he1 he0 hmiss
  obtain ⟨-, -, -, ⟨S, hS⟩, -⟩ := hTH H0 F ρ hG N hN hNo
  set s : Finset ℂ_[p] := insert 0 (S.image fun k : ℤ => (k : ℂ_[p])) with hs
  have hkill : aeval Th (∏ j ∈ s, (X - C j)) = 0 := by
    have h1 := hS Th hTh
    by_cases h0 : (0 : ℂ_[p]) ∈ S.image fun k : ℤ => (k : ℂ_[p])
    · rw [hs, Finset.insert_eq_of_mem h0, Finset.prod_image]
      · exact h1
      · intro a _ b _ hab
        exact Int.cast_injective (α := ℂ_[p]) hab
    · rw [hs, Finset.prod_insert h0, Finset.prod_image, map_mul, h1, mul_zero]
      intro a _ b _ hab
      exact Int.cast_injective (α := ℂ_[p]) hab
  have hsum : ∀ φ, φ = ∑ i ∈ s, aeval Th (Lagrange.basis s id i) φ := by
    intro φ
    have h := Lagrange.sum_basis (s := s) (v := id) (Set.injOn_id _) ⟨0, Finset.mem_insert_self _ _⟩
    have : (∑ i ∈ s, aeval Th (Lagrange.basis s id i)) φ = φ := by
      rw [← map_sum, h, map_one]; rfl
    exact this.symm.trans (LinearMap.sum_apply _ _ _)
  have heig : ∀ i ∈ s, ∀ φ, Th (aeval Th (Lagrange.basis s id i) φ) =
      i • aeval Th (Lagrange.basis s id i) φ := by
    intro i hi φ
    have h := congrArg (fun P => aeval Th P φ) (AbsoluteGrothendieck.SenOperatorFreeProP.WeightSpaceTraces.sub_mul_basis p s i hi)
    simp only [map_mul, map_sub, aeval_X, aeval_C, hkill, mul_zero, LinearMap.zero_apply,
      Module.End.mul_apply, LinearMap.sub_apply] at h
    rw [sub_eq_zero] at h
    rw [h]; rfl
  set S' : Finset ℤ := ((S.erase k).erase 0).erase 1 with hS'
  set γ : ℤ[X] := ∏ t ∈ S', (X - C t) with hγ
  set fC : ℂ_[p][X] := X * (X - 1) * ∏ t ∈ S', (X - C (t : ℂ_[p])) with hfC
  have hfTh : aeval Th fC = Th * (Th - 1) * aeval Th γ := by
    rw [hfC, hγ, map_mul, map_mul, aeval_prod_X_sub_C_intCast]
    simp only [aeval_X, map_sub, map_one]
  have hkC0 : (k : ℂ_[p]) ≠ 0 := by exact_mod_cast hk
  have hkC1 : (k : ℂ_[p]) ≠ 1 := by exact_mod_cast hk1
  have hfk : fC.eval (k : ℂ_[p]) ≠ 0 := by
    simp only [hfC, eval_mul, eval_X, eval_sub, eval_one, eval_prod, eval_C]
    refine mul_ne_zero (mul_ne_zero hkC0 (sub_ne_zero.mpr hkC1)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro t ht
    have htk : t ≠ k := by
      intro h; rw [hS', h] at ht; simp at ht
    exact sub_ne_zero.mpr (by exact_mod_cast htk.symm)
  have hfi : ∀ i ∈ s, i ≠ (k : ℂ_[p]) → fC.eval i = 0 := by
    intro i hi hik
    simp only [hfC, eval_mul, eval_X, eval_sub, eval_one, eval_prod, eval_C]
    rw [hs, Finset.mem_insert, Finset.mem_image] at hi
    rcases hi with rfl | ⟨m, hm, rfl⟩
    · simp
    by_cases hm0 : m = 0
    · subst hm0; simp
    by_cases hm1 : m = 1
    · subst hm1; simp
    have hmk : m ≠ k := by rintro rfl; exact hik rfl
    have hmS : m ∈ S' := by
      rw [hS']; simp [hm0, hm1, hmk, hm]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmS (sub_self _))
  have hpk : pk = (fC.eval (k : ℂ_[p]))⁻¹ • aeval Th fC := by
    ext1 φ
    conv_lhs => rw [hsum φ]
    conv_rhs => rw [hsum φ]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hv := heig i hi φ
    rw [LinearMap.smul_apply, aeval_apply_eq_eval_smul_of_eigenvector₂ p Th fC i _ hv]
    by_cases hik : i = (k : ℂ_[p])
    · rw [he1 _ (by rw [hv, hik]), hik, smul_smul, inv_mul_cancel₀ hfk, one_smul]
    · rw [he0 i _ hik hv, hfi i hi hik, zero_smul, smul_zero]
  rw [hpk, smul_mul_assoc, map_smul, hfTh,
    (hGal H0 F ρ hG Ph g gen pr ρt e hL N hN hNo γ d Th c hTh hc hmiss).2, smul_zero]

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.WeightSpaceTraces₂

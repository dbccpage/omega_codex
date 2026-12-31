import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

def th_E (ρ : H0 →* MulAut F) (N : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) : Set (ContinuousPadicComplexHoms p N) :=
  {φ | ∃ k : ℤ, isCyclotomicEigenHom p ρ N H k (φ : N → ℂ_[p])}

theorem th_coe_sum (N : Subgroup F) {ι : Type} (s : Finset ι) (c : ι → ℂ_[p])
    (f : ι → ContinuousPadicComplexHoms p N) (u : N) :
    ((∑ i ∈ s, c i • f i : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) u = ∑ i ∈ s, c i * (f i : N → ℂ_[p]) u := by
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

theorem th_basis (ρ : H0 →* MulAut F) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) (N : Subgroup F)
    (hN : IsOpen (N : Set F)) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N)] :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (ι : Type) (_ : Fintype ι) (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N))
      (w : ι → ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H N ∧
        ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p]) := by
  classical
  obtain ⟨H, hHo, hHH0, hK, hsp⟩ := hG1 N hN
  have hspan : Submodule.span ℂ_[p] (th_E ρ N H) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨n, c, ψ, k, hψ, hφ⟩ := hsp φ φ.2
    have hmem : ∀ i, (⟨ψ i, (hψ i).1⟩ : ContinuousPadicComplexHoms p N) ∈ th_E ρ N H := fun i => ⟨k i, hψ i⟩
    have e : φ = ∑ i, c i • (⟨ψ i, (hψ i).1⟩ : ContinuousPadicComplexHoms p N) := by
      apply Subtype.ext
      funext u
      rw [th_coe_sum, hφ]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem i))
  obtain ⟨b, hbE, hbspan, hli⟩ := exists_linearIndependent ℂ_[p] (th_E ρ N H)
  have hfin : b.Finite := hli.setFinite
  let _ : Fintype b := hfin.fintype
  let bs : Module.Basis b ℂ_[p] (ContinuousPadicComplexHoms p N) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hspan])
  have hw : ∀ i : b, ∃ k : ℤ, isCyclotomicEigenHom p ρ N H k ((bs i : ContinuousPadicComplexHoms p N) : N → ℂ_[p]) := by
    intro i
    rw [Module.Basis.mk_apply]
    exact hbE i.2
  choose w hw using hw
  exact ⟨H, b, inferInstance, bs, w, hHo, hHH0, hK, hw⟩

theorem th_coef (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (ρ : H0 →* MulAut F) (N : Subgroup F)
    {ι : Type} [Fintype ι] (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (hw : ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p]))
    (H' : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : ContinuousPadicComplexHoms p N) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p)))
    (hφ : isCyclotomicEigenHom p ρ N H' k (φ : N → ℂ_[p])) (i : ι) (hik : w i ≠ k) : bs.repr φ i = 0 := by
  classical
  set c := bs.repr φ with hc
  have hφsum : ∀ u : N, (φ : N → ℂ_[p]) u = ∑ j, c j * (bs j : N → ℂ_[p]) u := by
    intro u
    conv_lhs => rw [← bs.sum_repr φ]
    rw [th_coe_sum]
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 (H ⊓ H') (by rw [Subgroup.coe_inf]; exact hH.inter hH') (w i - k)
    (sub_ne_zero.2 hik) (c i) ?_
  intro σ hσ
  set σ0 : H0 := ⟨σ, hHH0 hσ.1⟩ with hσ0
  have hrel : ∀ u : N, ∑ j, (c j * cyclotomicCharPow p σ (w j) - cyclotomicCharPow p σ k * σ • c j) *
      σ • (bs j : N → ℂ_[p]) u = 0 := by
    intro u
    have hu : ρ σ0 (u : F) ∈ N := (hK σ0 hσ.1 u).2 u.2
    have e1 := hφ.2 σ0 hσ.2 u hu
    have e2 : ∀ j, (bs j : N → ℂ_[p]) ⟨ρ σ0 u, hu⟩ = cyclotomicCharPow p σ (w j) * σ • (bs j : N → ℂ_[p]) u :=
      fun j => (hw j).2 σ0 hσ.1 u hu
    have L : ∑ j, c j * (bs j : N → ℂ_[p]) ⟨ρ σ0 u, hu⟩ =
        ∑ j, c j * cyclotomicCharPow p σ (w j) * σ • (bs j : N → ℂ_[p]) u := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e2 j]; ring
    have R : σ • ∑ j, c j * (bs j : N → ℂ_[p]) u = ∑ j, σ • c j * σ • (bs j : N → ℂ_[p]) u := by
      rw [padicInertia_smul_sum]
      exact Finset.sum_congr rfl fun j _ => padicInertia_smul_mul σ _ _
    have S : ∑ j, (c j * cyclotomicCharPow p σ (w j) - cyclotomicCharPow p σ k * σ • c j) *
        σ • (bs j : N → ℂ_[p]) u = ∑ j, c j * cyclotomicCharPow p σ (w j) * σ • (bs j : N → ℂ_[p]) u
          - cyclotomicCharPow p σ k * ∑ j, σ • c j * σ • (bs j : N → ℂ_[p]) u := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [S, ← L, ← R, ← hφsum u, ← hφsum ⟨ρ σ0 u, hu⟩]
    exact sub_eq_zero.2 e1
  have hz : ∑ j, (σ⁻¹ • (c j * cyclotomicCharPow p σ (w j) - cyclotomicCharPow p σ k * σ • c j)) • bs j
      = 0 := by
    apply Subtype.ext
    funext u
    rw [th_coe_sum]
    have := congrArg (fun x : ℂ_[p] => σ⁻¹ • x) (hrel u)
    simp only [padicInertia_smul_sum, padicInertia_smul_mul, inertia_inv_smul_smul, padicInertia_smul_zero] at this
    exact this
  have hi := Fintype.linearIndependent_iff.1 bs.linearIndependent _ hz i
  have ha := eq_zero_of_padicInertia_smul_eq_zero σ⁻¹ hi
  have e := chiPow_add σ (-k) k
  rw [neg_add_cancel, chiPow_zero] at e
  have e' := chiPow_add σ (-k) (w i)
  rw [show w i - k = -k + w i by ring, ← e']
  linear_combination (-(cyclotomicCharPow p σ (-k))) * ha - (σ • c i) * e

def th_Th {N : Subgroup F} {ι : Type} (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ) :
    Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) :=
  bs.constr ℂ_[p] fun i => ((w i : ℤ) : ℂ_[p]) • bs i

theorem th_spec (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (ρ : H0 →* MulAut F) (N : Subgroup F)
    {ι : Type} [Fintype ι] (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (hw : ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p])) :
    ThSpec p ρ N (th_Th bs w) := by
  intro H' k φ hH' _ _ hφ
  have hc := th_coef hD0 ρ N bs w H hH hHH0 hK hw H' k φ hH' hφ
  conv_lhs => rw [← bs.sum_repr φ]
  conv_rhs => rw [← bs.sum_repr φ]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, th_Th, Module.Basis.constr_basis]
  by_cases h : w i = k
  · rw [h, smul_comm]
  · rw [hc i h, zero_smul, zero_smul, smul_zero]

theorem th_unique (ρ : H0 →* MulAut F) (N : Subgroup F) {ι : Type}
    (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (hw : ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p]))
    (Th Th' : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (h1 : ThSpec p ρ N Th) (h2 : ThSpec p ρ N Th') :
    Th = Th' :=
  bs.ext fun i => by rw [h1 H (w i) (bs i) hH hHH0 hK (hw i), h2 H (w i) (bs i) hH hHH0 hK (hw i)]

theorem th_poly (ρ : H0 →* MulAut F) (N : Subgroup F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (bs : Module.Basis ι ℂ_[p] (ContinuousPadicComplexHoms p N)) (w : ι → ℤ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H N) (hw : ∀ i, isCyclotomicEigenHom p ρ N H (w i) (bs i : N → ℂ_[p]))
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hTh : ThSpec p ρ N Th) :
    aeval Th (∏ k ∈ Finset.univ.image w, (X - C (k : ℂ_[p]))) = 0 := by
  classical
  apply bs.ext
  intro i
  have hk : w i ∈ Finset.univ.image w := Finset.mem_image_of_mem w (Finset.mem_univ i)
  rw [← Finset.prod_erase_mul _ _ hk, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
    LinearMap.sub_apply, hTh H (w i) (bs i) hH hHH0 hK (hw i), Module.algebraMap_end_apply,
    sub_self, map_zero, LinearMap.zero_apply]

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence

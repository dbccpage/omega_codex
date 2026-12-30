import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.QuotientDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem wt_w_mono {U : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} (h : H' ≤ H) {k : ℤ} {φ : U → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ U H k φ) : isCyclotomicEigenHom p ρ U H' k φ :=
  ⟨hφ.1, fun σ hσ u hu => hφ.2 σ (h hσ) u hu⟩

theorem wt_w_mem (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0)
    {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]} (h0 : φ ≠ 0) (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) {n : ℕ}
    (c : Fin n → ℂ_[p]) (ψ : Fin n → (⊤ : Subgroup F) → ℂ_[p]) (w : Fin n → ℤ)
    (hψ : ∀ i, isCyclotomicEigenHom p ρ ⊤ H (w i) (ψ i)) (he : φ = fun u => ∑ i, c i * ψ i u) : ∃ i, w i = k := by
  classical
  by_contra hne
  have hcore := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight (diffQuotientLimitZero_of_ne_two hp) H hH (X := (⊤ : Subgroup F))
    (Fin.cons k w : Fin (n + 1) → ℤ) (Fin.cons φ ψ : Fin (n + 1) → (⊤ : Subgroup F) → ℂ_[p])
    (by
      intro σ hσ z
      refine ⟨⟨ρ ⟨σ, hH0 hσ⟩ (z : F), Subgroup.mem_top _⟩, fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hφ.2 ⟨σ, hH0 hσ⟩ hσ z (Subgroup.mem_top _)
      · exact (hψ i).2 ⟨σ, hH0 hσ⟩ hσ z (Subgroup.mem_top _))
    _ (Fin.cons 1 (fun i => - c i) : Fin (n + 1) → ℂ_[p]) le_rfl
    (by
      intro z
      have := congrFun he z
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib]
      rw [this]
      ring)
  have hle := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p])
    (φ := fun _ : Fin (n + 1) => ℂ_[p]) 0))).2 ?_ hcore
  · have h1 := LinearMap.mem_ker.1 hle
    simp at h1
  · rintro d ⟨hd, k0, hk0, -⟩
    refine LinearMap.mem_ker.2 ?_
    show d 0 = 0
    by_contra hd0
    have hk : k = k0 := hk0 0 hd0
    have hz : ∀ i : Fin n, d i.succ = 0 := fun i => by
      by_contra hi
      exact hne ⟨i, (hk0 i.succ hi).trans hk.symm⟩
    apply h0
    funext z
    have := hd z
    simp only [Fin.sum_univ_succ, Fin.cons_zero, hz, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hd0

theorem wt_w_cusp [IsTopologicalGroup F] [T2Space F] {n : ℕ} {x : Fin n → F} (hM : Marked p ρ x)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ) (σ : H0) (c : Fin n) :
    φ (iso0_t (ρ σ (x c))) = cyclotomicCharPow p σ 1 * φ (iso0_t (x c)) := by
  obtain ⟨e, he, he1, hs⟩ := hM c
  obtain ⟨t, ht⟩ := hs σ
  obtain ⟨hu, h⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.hom_conj_padic_power_mul p ⊤ isOpen_univ hφ e he 1 1 (Subgroup.mem_top _) (inertiaCyclotomicCharVal p σ)
  have e1 : iso0_t (ρ σ (x c)) = (iso0_t t⁻¹)⁻¹ * ⟨_, hu⟩ * iso0_t t⁻¹ :=
    Subtype.ext (by simp [iso0_t, ht])
  have e2 : (⟨1 * e (Multiplicative.ofAdd 1) * 1⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) = iso0_t (x c) :=
    Subtype.ext (by simp [iso0_t, he1])
  rw [e1, wt_quo_conj hφ, h, e2]
  simp only [cyclotomicCharPow, zpow_one]

theorem wt_w_val [IsTopologicalGroup F] [T2Space F] {n : ℕ} {x : Fin n → F} (hM : Marked p ρ x)
    {H : Subgroup (padicInertiaSubgroup p)} (hH0 : H ≤ H0) {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H) (c : Fin n) :
    φ (iso0_t (x c)) = cyclotomicCharPow p σ (k - 1) * σ • φ (iso0_t (x c)) := by
  have h1 := wt_w_cusp hM hφ.1 ⟨σ, hH0 hσ⟩ c
  have h2 : φ (iso0_t (ρ ⟨σ, hH0 hσ⟩ (x c))) = cyclotomicCharPow p σ k * σ • φ (iso0_t (x c)) :=
    hφ.2 ⟨σ, hH0 hσ⟩ hσ (iso0_t (x c)) (Subgroup.mem_top _)
  have h3 := congrArg (fun z => cyclotomicCharPow p σ (-1) * z) (h1.symm.trans h2)
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h3
  rw [show k - 1 = -1 + k by ring]
  exact h3

end
end AbsoluteGrothendieck.CurveSurfaceGroup

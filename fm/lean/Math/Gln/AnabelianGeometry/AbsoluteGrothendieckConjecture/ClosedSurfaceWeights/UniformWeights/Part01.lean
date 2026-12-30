import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem u0_wt_ext [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {d x : F} (hd : d ∈ V) (hx : x ∈ V) {u : ℤ_[p]}
    (hu : ∀ lam, IsHom p V lam → lam x = u * lam d)
    {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) :
    φ ⟨x, hx⟩ = (rankOneBaseCp p).ι u * φ ⟨d, hd⟩ := by
  obtain ⟨π, hπ, hπe⟩ := u0_h2_dual p hS
  rw [u0_h2_span p hV hS hπ hπe hφ ⟨x, hx⟩, u0_h2_span p hV hS hπ hπe hφ ⟨d, hd⟩,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j x) = _
  rw [hu _ (hπ j), map_mul]
  show _ = (rankOneBaseCp p).ι u * (φ (Sum.elim a b j) * (rankOneBaseCp p).ι (π j d))
  ring

theorem u0_wt_alg {A B C U X Y sX sY : ℂ_[p]} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : A * sX = U * X) (hB : B * sY = U * Y) (hC : C * A = B) :
    sX * Y = C * (X * sY) := by
  have h : A * B * (sX * Y - C * (X * sY)) = 0 := by
    linear_combination (Y * B) * hA - (C * X * A) * hB - (X * U * Y) * hC
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 (mul_ne_zero hA0 hB0)
  · exact sub_eq_zero.1 h1

theorem u0_wt_two (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) [IsTopologicalGroup F] [CompactSpace F]
    {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) {V : Subgroup F} (hV : IsOpen (V : Set F))
    {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b) {d : F} (hd : d ∈ V)
    {H1 : Subgroup (padicInertiaSubgroup p)} (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hH1H0 : H1 ≤ H0)
    (hH1K : actionPreservesSubgroup p ρ H1 V)
    (hrel : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 →
      ∃ u : ℤ_[p], ∀ lam, IsHom p V lam → lam (ρ σ d) = u * lam d)
    {H H' : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hH' : IsOpen (H' : Set (padicInertiaSubgroup p))) {k k' : ℤ} {φ φ' : V → ℂ_[p]}
    (hφ : isCyclotomicEigenHom p ρ V H k φ) (hφ' : isCyclotomicEigenHom p ρ V H' k' φ')
    (h0 : φ ⟨d, hd⟩ ≠ 0) (h0' : φ' ⟨d, hd⟩ ≠ 0) : k = k' := by
  by_contra hne
  have hopen : IsOpen ((H1 ⊓ H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hH1.inter hH).inter hH'
  have hc := tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 (H1 ⊓ H ⊓ H') hopen (k' - k) (by omega)
    (φ ⟨d, hd⟩ * (φ' ⟨d, hd⟩)⁻¹) ?_
  · rcases mul_eq_zero.1 hc with h1 | h1
    · exact h0 h1
    · exact h0' (inv_eq_zero.1 h1)
  intro σ hσ
  have hσ1 : σ ∈ H1 := hσ.1.1
  have hσH : σ ∈ H := hσ.1.2
  have hσH' : σ ∈ H' := hσ.2
  set σ0 : H0 := ⟨σ, hH1H0 hσ1⟩ with hσ0
  have hσσ : (σ0 : padicInertiaSubgroup p) = σ := rfl
  have hx : ρ σ0 d ∈ V := (hH1K σ0 hσ1 d).2 hd
  obtain ⟨u, hu⟩ := hrel σ0 hσ1
  have e1 := u0_wt_ext p hV hS hd hx hu hφ.1
  have e1' := u0_wt_ext p hV hS hd hx hu hφ'.1
  have e2 := hφ.2 σ0 hσH ⟨d, hd⟩ hx
  have e2' := hφ'.2 σ0 hσH' ⟨d, hd⟩ hx
  have hs : ∀ y : ℂ_[p], σ • y = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ y :=
    fun y => rfl
  have hA : cyclotomicCharPow p σ k * (σ • φ ⟨d, hd⟩) = (rankOneBaseCp p).ι u * φ ⟨d, hd⟩ := by
    rw [← e1]; simp only [e2, hσσ, cyclotomicCharPow]
  have hB : cyclotomicCharPow p σ k' * (σ • φ' ⟨d, hd⟩) = (rankOneBaseCp p).ι u * φ' ⟨d, hd⟩ := by
    rw [← e1']; simp only [e2', hσσ, cyclotomicCharPow]
  have hC : cyclotomicCharPow p σ (k' - k) * cyclotomicCharPow p σ k = cyclotomicCharPow p σ k' := by
    rw [chiPow_add]; congr 1; ring
  have hsY : σ • φ' ⟨d, hd⟩ ≠ 0 := by
    rw [hs]; exact (map_ne_zero _).2 h0'
  have key := u0_wt_alg p (chiPow_ne σ k) (chiPow_ne σ k') hA hB hC
  rw [hs, map_mul, map_inv₀, ← hs, ← hs]
  rw [eq_comm, ← mul_assoc]
  field_simp
  linear_combination -key
end

theorem u0_wt_main : existsUniqueWeightOnOpen p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL d hd V hV hdV
  classical
  have hD0 := diffQuotientLimitZero_of_ne_two (p := p) hGal.1
  obtain ⟨g', a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hGal.2.2.1 hGal.2.2.2.1 V hV
  obtain ⟨H1, hH1, hH1H0, hH1K, hrel⟩ := hd V hV hdV
  by_cases hex : ∃ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : V → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      isCyclotomicEigenHom p ρ V H k φ ∧ φ ⟨d, hdV⟩ ≠ 0
  · obtain ⟨H, k, φ, hH, hφ, h0⟩ := hex
    refine ⟨k, fun H' k' φ' hy hH' _ _ hφ' h0' => ?_⟩
    exact (u0_wt_two p hD0 ρ hV hS hdV hH1 hH1H0 hH1K hrel hH hH' hφ hφ' h0 h0').symm
  · refine ⟨0, fun H' k' φ' hy hH' _ _ hφ' h0' => ?_⟩
    exact absurd ⟨H', k', φ', hH', hφ', h0'⟩ hex

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

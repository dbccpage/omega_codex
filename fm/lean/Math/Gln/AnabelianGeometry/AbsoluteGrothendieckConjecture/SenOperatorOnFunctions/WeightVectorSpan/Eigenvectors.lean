import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.Coordinates
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cyclotomicCharPow_ne_zero₂ (σ : padicInertiaSubgroup p) (k : ℤ) : cyclotomicCharPow p σ k ≠ 0 := by
  have := (Units.map (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι.toMonoidHom (inertiaCyclotomicChar p σ ^ k)).ne_zero
  rw [Units.coe_map] at this
  exact this

theorem eigenvector_mem_span_weightVectors (hp : p ≠ 2) (hR : ReductionProperty p) {X : Type} (a : padicInertiaSubgroup p → X → X)
    (T : Module.End ℂ_[p] (X → ℂ_[p])) (hT : IsSen p a T) (S : Submodule ℂ_[p] (X → ℂ_[p]))
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hSF : (S : Set (X → ℂ_[p])) ⊆ Fn p a)
    (hst : ∀ σ ∈ H, ∀ f ∈ S, (fun y => σ⁻¹ • f (a σ y)) ∈ S) (g : X → ℂ_[p]) (hgS : g ∈ S)
    (k : ℤ) (hk : T g = (k : ℂ_[p]) • g) :
    ∃ G : Subgroup (padicInertiaSubgroup p), IsOpen (G : Set (padicInertiaSubgroup p)) ∧ G ≤ H ∧
      g ∈ Submodule.span ℂ_[p] {f' | f' ∈ S ∧ ∃ k, WtA p a G k f'} := by
  obtain ⟨m, H1, ν, B, d, hD, hs, rfl⟩ := exists_spanning_coordinates p hR a g (hSF hgS)
  obtain ⟨Θ, hΘ⟩ := continuousRep_has_derivative (p := p) (Fin m) H1 B hp hD.1 hD.2.1
  have hTd := hT (Fin m) H1 ν B Θ hD hΘ d
  have he : ∀ j, ∑ i, d i * Θ i j = (k : ℂ_[p]) * d j := by
    have h0 : co p (fun j => ∑ i, d i * Θ i j - (k : ℂ_[p]) * d j) ν = 0 := by
      funext y
      have := congrFun (hTd.symm.trans hk) y
      simp only [co, Pi.smul_apply, smul_eq_mul] at this
      simp only [co, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [this, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => by ring
    intro j
    exact sub_eq_zero.1 (congrFun (eq_zero_of_coordCombination_eq_zero p ν hs _ h0) j)
  obtain ⟨H', hH'o, hH'1, hK⟩ := left_eigenvector_eq_sum_weight_covectors p hp H1 B Θ hD.1 hD.2.1 hΘ k
  obtain ⟨n, c, t, hc, hdt⟩ := hK d he
  let G : Subgroup (padicInertiaSubgroup p) := H' ⊓ H
  have hGo : IsOpen (G : Set (padicInertiaSubgroup p)) := by
    simp only [G, Subgroup.coe_inf]; exact hH'o.inter hH
  have hfw : ∀ σ ∈ G, ∀ y, ∀ l, co p (c l) ν (a σ y) =
      cyclotomicCharPow p σ k * (σ • co p (c l) ν y) := fun σ hσ y l =>
    co_wt p a H1 ν B hD k (c l) σ (hH'1 hσ.1) (hc l σ hσ.1) y
  let Φ : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] (X → ℂ_[p]) :=
    ∑ l, (LinearMap.proj l : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).smulRight (co p (c l) ν)
  have hΦ : ∀ v, Φ v = ∑ l, v l • co p (c l) ν := fun v => by simp [Φ]
  have hΦy : ∀ v y, Φ v y = ∑ l, v l * co p (c l) ν y := fun v y => by
    rw [hΦ]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let W : Submodule ℂ_[p] (Fin n → ℂ_[p]) := S.comap Φ
  have hstW : ∀ σ ∈ G, ∀ v ∈ W, (fun l => σ • v l) ∈ W := by
    intro σ hσ v hv
    have hσi : σ⁻¹ ∈ G := inv_mem hσ
    have h1 := hst σ⁻¹ hσi.2 _ hv
    have hs' : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
      fun _ => rfl
    have hinv : ∀ x : ℂ_[p], MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (σ⁻¹ • x) = x :=
      fun x => smul_inv_smul σ x
    have hfix : MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (cyclotomicCharPow p σ⁻¹ k) =
        cyclotomicCharPow p σ⁻¹ k := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix _ σ _
    have heq : (fun y => σ⁻¹⁻¹ • (Φ v) (a σ⁻¹ y)) =
        cyclotomicCharPow p σ⁻¹ k • Φ (fun l => σ • v l) := by
      funext x
      simp only [inv_inv, hΦy, hfw σ⁻¹ hσi x, Pi.smul_apply, smul_eq_mul]
      simp only [hs', map_sum, map_mul, hinv, hfix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq] at h1
    have := S.smul_mem (cyclotomicCharPow p σ⁻¹ k)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (cyclotomicCharPow_ne_zero₂ p σ⁻¹ k), one_smul] at this
  have hgt : co p d ν = Φ t := by rw [hdt, coordCombination_sum, hΦ]
  have htW : t ∈ W := by
    show Φ t ∈ S
    rw [← hgt]; exact hgS
  obtain ⟨r, y, s, hy, hts⟩ := stableSubspaceSpannedByFixed_holds (p := p) (Fin n) G W hstW t htW
  refine ⟨G, hGo, inf_le_right, ?_⟩
  rw [hgt, hts, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hy q).1, k, fun σ hσ x => ?_⟩)
  have hs' : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
    fun _ => rfl
  have hyf : ∀ j, MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (y q j) = y q j :=
    (hy q).2 σ hσ
  rw [hΦy, hΦy]
  simp only [hfw σ hσ x]
  simp only [hs', map_sum, map_mul, hyf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Derivation.SpanUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem eq_zero_of_sum_mul_magnus_eq_zero {F : Type} [Group F] [TopologicalSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (e : W0 R 4 → ℂ_[p])
    (he : ∀ v, ∑ w, e w * padicIntToComplexPadic p (μ v w.1) = 0) : e = 0 := by
  have hsp := der_span p F R b μ hμ 4
  set L := Fintype.linearCombination ℂ_[p] e
  have hle : Submodule.span ℂ_[p] (Set.range (mu0 p μ 4)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, Fintype.linearCombination_apply, mu0,
      smul_eq_mul]
    rw [← he v]
    exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  rw [hsp] at hle
  funext w'
  have h1 := hle (Submodule.mem_top (x := Pi.single w' (1 : ℂ_[p])))
  simp only [LinearMap.mem_ker, L, Fintype.linearCombination_apply_single, one_smul] at h1
  exact h1

theorem eigenform_of_magnus_combination_weight (hp2 : p ≠ 2) (hL : CovectorEigenform p) {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
    [TopologicalSpace F] (ρ : H0 →* MulAut F) {R : ℕ} {b : Fin R → (⊤ : Subgroup F)}
    {μ : F → List (Fin R) → ℤ_[p]} (hμ : IsMagnusSeries₂ p b μ) (H1 : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix (W0 R 4) (W0 R 4) ℤ_[p]) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hle1 : H1 ≤ H0)
    (hB : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H1 → ∀ (v : F) (w : W0 R 4),
      μ (ρ σ v) w.1 = ∑ w', B σ w w' * μ v w'.1)
    (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hD : isSenDerivMatrix p H1 (repMatrixComplexPadic p B) Θ)
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (d : W0 R 4 → ℂ_[p]) (k : ℤ)
    (hW : HasCyclotomicWeightOn p ρ H k (fun v => ∑ w, d w * padicIntToComplexPadic p (μ v w.1))) :
    ∀ w', ∑ w, d w * Θ w w' = (k : ℂ_[p]) * d w' := by
  refine hL (W0 R 4) H1 (H ⊓ H1) B Θ d k hp2 (by rw [Subgroup.coe_inf]; exact hHo.inter hH1)
    inf_le_right hD ?_
  intro σ hσ
  set σ' : H0 := ⟨σ, hle1 hσ.2⟩
  have h0 := eq_zero_of_sum_mul_magnus_eq_zero p hμ (fun w' => ∑ j, d j * repMatrixComplexPadic p B σ j w' - cyclotomicCharPow p σ k * (σ • d w'))
    (fun v => by
      have e := hW σ' hσ.1 v
      simp only [hB σ' hσ.2, map_sum, map_mul, Finset.mul_sum] at e
      have hs : σ • (∑ w, d w * padicIntToComplexPadic p (μ v w.1)) = ∑ w, σ • d w * padicIntToComplexPadic p (μ v w.1) := by
        rw [show σ • (∑ w, d w * padicIntToComplexPadic p (μ v w.1)) =
          MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ w, d w * padicIntToComplexPadic p (μ v w.1)) from rfl,
          map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_mul]
        show σ • d w * σ • padicIntToComplexPadic p (μ v w.1) = _
        rw [inertia_smul_padicIntToComplexPadic]
      have hs' : (σ' : padicInertiaSubgroup p) = σ := rfl
      rw [hs', hs, Finset.mul_sum, Finset.sum_comm] at e
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [sub_eq_zero]
      refine Eq.trans ?_ (e.trans ?_)
      · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [repMatrixComplexPadic]; ring
      · exact Finset.sum_congr rfl fun w _ => by ring)
  intro j'
  have := congrFun h0 j'
  simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors

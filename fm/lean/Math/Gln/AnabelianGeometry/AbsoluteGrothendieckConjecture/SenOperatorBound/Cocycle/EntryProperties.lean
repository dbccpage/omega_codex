import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.MatrixEntries
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K] [MulSemiringAction (padicInertiaSubgroup p) K]
  {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {R : ℕ}
variable (ι : ℤ_[p] →+* K) (c : K) (ρ : H0 →* MulAut F) (b : Fin R → (⊤ : Subgroup F))
  (μ : F → List (Fin R) → ℤ_[p])

theorem co_E_mul (hP : PolynomialFunctionStatement p) [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hPr : ProP p F) (hF : IsFreeProPBasis p ⊤ R b) (hM : IsMagnusSeries₂ p b μ)
    (hA : isJointlyContinuousAction p H0 F ρ) (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖)
    (hfix : ∀ (σ : padicInertiaSubgroup p) (z : ℤ_[p]), σ • ι z = ι z) (hc0 : 0 < ‖c‖) (σ τ : H0)
    (i j : List (Fin R)) : co_E p ι c ρ b μ (σ * τ) i j = ∑ k : W0 R i.length,
      co_E p ι c ρ b μ σ i k.1 * (σ : padicInertiaSubgroup p) • co_E p ι c ρ b μ τ k.1 j := by
  have ht : Continuous (ρ σ) := hA.comp (continuous_const.prodMk continuous_id)
  have hs : ∀ g : padicInertiaSubgroup p, (g • c) ≠ 0 := fun g => by
    rw [← norm_pos_iff, hiso]; exact hc0
  rw [co_E, map_mul ρ, co_A_mul p hP hPr hF hM _ _ ht, map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := hs ((σ : padicInertiaSubgroup p) * τ)
  have h3 := hs σ
  rw [mul_smul] at h2
  simp only [co_E, Subgroup.coe_mul, mul_smul, div_eq_mul_inv, smul_mul', smul_inv'', smul_pow', hfix,
    map_mul]
  field_simp

theorem co_E_cont (hM : IsMagnusSeries₂ p b μ) (hA : isJointlyContinuousAction p H0 F ρ)
    (hiso : ∀ (σ : padicInertiaSubgroup p) (x : K), ‖σ • x‖ = ‖x‖) (hcs : Continuous fun σ : padicInertiaSubgroup p => σ • c)
    (hι : ∀ z, ‖ι z‖ ≤ ‖z‖) (hc0 : 0 < ‖c‖) (w : List (Fin R)) (i : Fin R) :
    Continuous fun σ : H0 => co_E p ι c ρ b μ σ w [i] := by
  have h1 : Continuous fun σ : H0 => ρ σ (b i : F) :=
    hA.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun σ : H0 => AA p b μ (ρ σ) w [i] := by
    simp only [AA, bw, List.map_cons, List.map_nil, dif, mul_one]
    exact ((hM.1 w).comp h1).sub continuous_const
  have hιc : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 (by simpa using hι)
  have h3 : Continuous fun σ : H0 => ((σ : padicInertiaSubgroup p) • c) := hcs.comp continuous_subtype_val
  unfold co_E
  exact ((hιc.comp h2).mul continuous_const).div (h3.pow _)
    (fun σ => pow_ne_zero _ (by rw [← norm_pos_iff, hiso]; exact hc0))

theorem co_E_one (h0 : MagnusCoordinateDifferences p) (hM : IsMagnusSeries₂ p b μ) (hc0 : 0 < ‖c‖) (w : List (Fin R)) (i : Fin R) :
    co_E p ι c ρ b μ 1 w [i] = if w = [i] then 1 else 0 := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  rw [co_E, map_one ρ, co_A_one p h0 hM]
  split_ifs with h
  · subst h; simp [hc]
  · simp
end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle

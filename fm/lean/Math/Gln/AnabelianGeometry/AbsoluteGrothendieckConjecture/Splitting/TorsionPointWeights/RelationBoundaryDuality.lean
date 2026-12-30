import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.LinearTermsTrivialCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.KoszulVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem formMatrix_mulVec_relation_apply (A : ChainFormData p) (hA : A.Ok) (r : Fin A.R) : (A.B *ᵥ A.ρ) r = th p (-A.δ r) - 1 := by
  have h := hA.2.2.1 (Pi.single r 1)
  have e : (fun j => inv p A.h ((Pi.single r 1 : A.P) j)) = Pi.single r 1 := by
    funext j
    by_cases hj : j = r
    · subst hj; simp [ap_inv_one]
    · simp [hj, ap_inv_zero]
  have e2 : A.d (Pi.single r 1) = th p (A.δ r) - 1 := by
    simp [ChainFormData.d, L0.dZ, Pi.single_apply]
  rw [ChainFormData.b, e, e2, single_dotProduct, one_mul, ap_inv_sub, ap_inv_th, ap_inv_one] at h
  exact h

theorem exists_boundary_minor_ne_zero (A : ChainFormData p) (hA : A.Ok) {i j : Fin A.h} (hij : i ≠ j) :
    ∃ a b, A.δ a i * A.δ b j - A.δ b i * A.δ a j ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  obtain ⟨c, hc⟩ := hA.1 (Pi.single i 1)
  obtain ⟨d, hd⟩ := hA.1 (Pi.single j 1)
  have h1 := congrFun hc i
  have h2 := congrFun hc j
  have h3 := congrFun hd j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at h1 h2 h3
  have : (∑ a, c a * A.δ a i) * (∑ b, d b * A.δ b j) = (∑ a, c a * A.δ a j) * (∑ b, d b * A.δ b i) := by
    simp only [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    linear_combination (c a * d b) * hn a b
  rw [← h1, ← h2, ← h3] at this
  simp at this

theorem lin_top (A : ChainFormData p) (hA : A.Ok) (h2 : 2 ≤ A.h) (S : Submodule ℂ_[p] (Fin A.R → ℂ_[p]))
    (hS : ∀ a : A.P, a ⬝ᵥ A.ρ = 0 → (∀ r, MvPowerSeries.constantCoeff (a r) = 0) → ∀ i,
      (fun r => padicIntToComplexPadic p (lin p (a r) i)) ∈ S) (x : Fin A.R → ℂ_[p]) : x ∈ S := by
  let E := torsionEvalHom (p := p) (h := A.h) ap_tor_one
  have hE : ∀ f, E f = padicIntToComplexPadic p (MvPowerSeries.constantCoeff f) := fun f =>
    (torsionEvalHom_apply _ f).trans ((DeterminantFactorization.w64_EV p A.h).1 f)
  let B0 := A.B.map E
  have hB0 : IsUnit B0.det := by
    have := hA.2.1.map E
    rwa [RingHom.map_det] at this
  let D : A.P := fun r => th p (-A.δ r) - 1
  have hD0 : ∀ r, MvPowerSeries.constantCoeff (D r) = 0 := fun r => by
    simp only [D, map_sub, map_one, ap_th_grp, ((DeterminantFactorization.w64_GR p A.h).2.2.1 _).1, sub_self]
  have hD1 : ∀ r i, lin p (D r) i = -A.δ r i := fun r i => by
    have := congrFun ((DeterminantFactorization.w64_GR p A.h).2.2.1 (-A.δ r)).2 i
    simp only [D, DeterminantFactorization.lin, map_sub, ap_th_grp] at this ⊢
    rw [this, MvPowerSeries.coeff_one, if_neg (by simp)]
    simp
  have hk : ∀ i l j, koszulVector₃ (fun r => padicIntToComplexPadic p (-A.δ r i)) l j ∈ S.comap B0.vecMulLinear := by
    intro i l j
    have hc : ∀ r, MvPowerSeries.constantCoeff (koszulVector₃ D l j r) = 0 := fun r => by
      simp only [koszulVector₃, Pi.sub_apply, Pi.single_apply, map_sub]
      split_ifs <;> simp [hD0]
    have h := hS (koszulVector₃ D l j ᵥ* A.B) (by
      rw [← dotProduct_mulVec, show A.B *ᵥ A.ρ = D from funext (formMatrix_mulVec_relation_apply A hA), kos_dot])
      (fun r => by simp [vecMul, dotProduct, map_sum, hc]) i
    rw [Submodule.mem_comap, vecMulLinear_apply]
    convert h using 1
    funext t
    simp only [vecMul, dotProduct, linearCoeff_finset_sum, linearCoeff_mul, hc, zero_mul, zero_add, padicIntToComplexPadic, map_sum, map_mul, B0,
      map_apply, hE]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm]
    congr 1
    have hs : ∀ f g : padicIntMvPowerSeries p A.h, lin p (f - g) i = lin p f i - lin p g i := fun f g => by simp [DeterminantFactorization.lin]
    have h0 : lin p (0 : padicIntMvPowerSeries p A.h) i = 0 := by simp [DeterminantFactorization.lin]
    simp only [koszulVector₃, Pi.sub_apply, Pi.single_apply, hs, map_sub]
    split_ifs <;> simp only [hD1, h0, map_zero]
  obtain ⟨a, b, hab⟩ := exists_boundary_minor_ne_zero A hA (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
  have := top_of_kos2 _ _ _ a b (by
    intro h
    apply hab
    apply DeterminantFactorization.CocycleSupports.padicIntToComplexPadic_injective
    simp only [padicIntToComplexPadic, map_neg, map_sub, map_mul, map_zero] at h ⊢
    linear_combination h) (hk ⟨0, by omega⟩) (hk ⟨1, by omega⟩) (x ᵥ* B0⁻¹)
  rwa [Submodule.mem_comap, vecMulLinear_apply, vecMul_vecMul, nonsing_inv_mul _ hB0, vecMul_one] at this

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Nat

variable {I J : Type} [Fintype I] [Fintype J]

def padicIntMatrixToComplexPadic (L : J → I → ℤ_[p]) : Matrix J I ℂ_[p] := Matrix.of fun j i => padicIntToComplexPadic p (L j i)

variable {p}

theorem nat_rho {H : Subgroup (padicInertiaSubgroup p)} {V : padicInertiaSubgroup p → I → I → ℂ_[p]}
    {V' : padicInertiaSubgroup p → J → J → ℂ_[p]} {L : J → I → ℤ_[p]}
    (hL : ∀ σ ∈ H, ∀ j i, ∑ i', padicIntToComplexPadic p (L j i') * V σ i' i = ∑ j', V' σ j j' * padicIntToComplexPadic p (L j' i))
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) (v : I → ℂ_[p]) :
    semilinearMatrixAction p V' σ (padicIntMatrixToComplexPadic p L *ᵥ v) = padicIntMatrixToComplexPadic p L *ᵥ semilinearMatrixAction p V σ v := by
  funext j
  have hf : ∀ x : ℤ_[p], σ • padicIntToComplexPadic p x = padicIntToComplexPadic p x := fun x =>
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x
  have e1 : ∀ j', σ • (padicIntMatrixToComplexPadic p L *ᵥ v) j' = ∑ i, padicIntToComplexPadic p (L j' i) * σ • v i := by
    intro j'
    show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (∑ i, padicIntToComplexPadic p (L j' i) * v i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply]
    congr 1
    exact hf _
  simp only [semilinearMatrixAction, tsum_fintype, e1]
  simp only [padicIntMatrixToComplexPadic, Matrix.mulVec, dotProduct, Matrix.of_apply, semilinearMatrixAction, tsum_fintype,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hL σ hσ j i
  calc _ = (∑ j', V' σ j j' * padicIntToComplexPadic p (L j' i)) * σ • v i := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ i', padicIntToComplexPadic p (L j i') * V σ i' i) * σ • v i := by rw [h]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem nat_diff {H H1 H2 : Subgroup (padicInertiaSubgroup p)} {V : padicInertiaSubgroup p → I → I → ℂ_[p]}
    {V' : padicInertiaSubgroup p → J → J → ℂ_[p]} {L : J → I → ℤ_[p]} (hHo : IsOpen (H : Set (padicInertiaSubgroup p)))
    (h2 : H ≤ H2)
    (hL : ∀ σ ∈ H, ∀ j i, ∑ i', padicIntToComplexPadic p (L j i') * V σ i' i = ∑ j', V' σ j j' * padicIntToComplexPadic p (L j' i))
    {v w : I → ℂ_[p]} (hv : hasSenDerivAt p H1 V v w) :
    hasSenDerivAt p H2 V' (padicIntMatrixToComplexPadic p L *ᵥ v) (padicIntMatrixToComplexPadic p L *ᵥ w) := by
  obtain ⟨-, Hv, hvo, -, hvf, hvt⟩ := hv
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hv ⊓ H, ?_, inf_le_right.trans h2, fun σ hσ hχ => ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hvo.inter hHo
  · obtain ⟨hσv, hσH⟩ := Subgroup.mem_inf.1 hσ
    rw [nat_rho hL hσH, hvf σ hσv hχ]
  · set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hv ⊓ H ∧ inertiaCyclotomicChar p σ ≠ 1} with hS
    have t : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i))
        (𝓝[S] 1) (𝓝 w) :=
      (tendsto_vectorSupNorm_sub_iff p _ _).1
        (hvt.mono_left (nhdsWithin_mono _ fun σ h => ⟨(Subgroup.mem_inf.1 h.1).1, h.2⟩))
    have hc : Continuous (Matrix.mulVecLin (padicIntMatrixToComplexPadic p L)) := LinearMap.continuous_of_finiteDimensional _
    have t2 := (hc.tendsto w).comp t
    refine (tendsto_vectorSupNorm_sub_iff p (fun σ => fun j => (cyclotomicCharCp p σ - 1)⁻¹ *
      (semilinearMatrixAction p V' σ (padicIntMatrixToComplexPadic p L *ᵥ v) j - (padicIntMatrixToComplexPadic p L *ᵥ v) j)) _).2
      (t2.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_))
    show padicIntMatrixToComplexPadic p L *ᵥ (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i)) =
      fun j => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V' σ (padicIntMatrixToComplexPadic p L *ᵥ v) j - (padicIntMatrixToComplexPadic p L *ᵥ v) j)
    rw [nat_rho hL (Subgroup.mem_inf.1 hσ.1).2]
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end Nat

theorem nat_main : SenDerivativeProperty p := by
  intro I J _ _ H H1 H2 V V' Θ Θ' L hHo h1 h2 hL hD hD'
  classical
  have key : ∀ u w, hasSenDerivAt p H1 V u w →
      padicIntMatrixToComplexPadic p L *ᵥ (Matrix.of Θ *ᵥ u) = Matrix.of Θ' *ᵥ (padicIntMatrixToComplexPadic p L *ᵥ u) := by
    intro u w hu
    have e1 := hD.1 u w (tendsto_cofinite_zero_of_finite p u) hu
    have e2 := hD'.1 _ _ (tendsto_cofinite_zero_of_finite p _) (nat_diff hHo h2 hL hu)
    rw [infiniteMatrixMulVec_eq_sum] at e1 e2
    rw [e1] at e2
    exact e2
  intro j i
  let Lf : (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (LinearMap.proj j).comp
    (Matrix.mulVecLin (padicIntMatrixToComplexPadic p L * Matrix.of Θ - Matrix.of Θ' * padicIntMatrixToComplexPadic p L))
  have hL0 : ∀ u, (tendstoZeroCofinite p u ∧ ∃ w, hasSenDerivAt p H1 V u w) → Lf u = 0 := by
    rintro u ⟨-, w, hu⟩
    show ((padicIntMatrixToComplexPadic p L * Matrix.of Θ - Matrix.of Θ' * padicIntMatrixToComplexPadic p L) *ᵥ u) j = 0
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, key u w hu, sub_self]
    rfl
  have hv := linearMap_eq_zero_of_dense_span p _ (fun v ε hε => hD.2 v (tendsto_cofinite_zero_of_finite p v) ε hε) Lf hL0 (Pi.single i 1)
  have e : Lf (Pi.single i 1) = (padicIntMatrixToComplexPadic p L * Matrix.of Θ - Matrix.of Θ' * padicIntMatrixToComplexPadic p L) j i := by
    show ((padicIntMatrixToComplexPadic p L * Matrix.of Θ - Matrix.of Θ' * padicIntMatrixToComplexPadic p L) *ᵥ Pi.single i 1) j = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [e, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_eq_zero] at hv
  simpa [padicIntMatrixToComplexPadic] using hv

end

end AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality

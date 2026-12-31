import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.WeightOneHomomorphisms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def gr_fix (H : Subgroup (padicInertiaSubgroup p)) : Subfield ℂ_[p] where
  carrier := {c | ∀ σ ∈ H, σ • c = c}
  mul_mem' := fun {a b} ha hb σ hσ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (a * b) = a * b
    rw [map_mul]
    exact congrArg₂ (· * ·) (ha σ hσ) (hb σ hσ)
  one_mem' := fun σ _ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ 1 = 1
    rw [map_one]
  add_mem' := fun {a b} ha hb σ hσ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (a + b) = a + b
    rw [map_add]
    exact congrArg₂ (· + ·) (ha σ hσ) (hb σ hσ)
  zero_mem' := fun σ _ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ 0 = 0
    rw [map_zero]
  neg_mem' := fun {a} ha σ hσ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (-a) = -a
    rw [map_neg]
    exact congrArg Neg.neg (ha σ hσ)
  inv_mem' := fun a ha σ hσ => by
    change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ a⁻¹ = a⁻¹
    rw [map_inv₀]
    exact congrArg Inv.inv (ha σ hσ)

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {H1 : Subgroup (padicInertiaSubgroup p)} (ρ1 : H1 →* MulAut V)

theorem gr_eig_zero {W : Subgroup V} (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) :
    isCyclotomicEigenHom p ρ1 W H k (fun _ => 0) := by
  refine ⟨⟨continuous_const, fun u v => by simp⟩, fun σ _ u _ => ?_⟩
  have hs : (σ : padicInertiaSubgroup p) • (0 : ℂ_[p]) = 0 :=
    (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p)).map_zero
  simp only [hs, mul_zero]

theorem gr_eig_lin {W : Subgroup V} {H : Subgroup (padicInertiaSubgroup p)} {k : ℤ} {n : ℕ} (a : Fin n → ℂ_[p])
    (ψ : Fin n → W → ℂ_[p]) (ha : ∀ i, a i ∈ gr_fix p H) (hψ : ∀ i, isCyclotomicEigenHom p ρ1 W H k (ψ i)) :
    isCyclotomicEigenHom p ρ1 W H k (fun u => ∑ i, a i * ψ i u) := by
  refine ⟨⟨continuous_finset_sum _ (fun i _ => continuous_const.mul (hψ i).1.1), fun u v => ?_⟩, ?_⟩
  · simp only [(hψ _).1.2, mul_add, Finset.sum_add_distrib]
  · intro σ hσ u h
    have hs : ∀ z : ℂ_[p], (σ : padicInertiaSubgroup p) • z =
        MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p) z := fun z => rfl
    simp only
    rw [hs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψ i).2 σ hσ u h, map_mul, hs]
    have hai : MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p) (a i) = a i := ha i _ hσ
    rw [hai]
    ring

theorem gr_hom_conj {W : Subgroup V} {ψ : W → ℂ_[p]} (hψ : isContinuousHomToCp p W ψ) (t z : W) :
    ψ (t * z * t⁻¹) = ψ z := by
  rw [hψ.2, hψ.2, gr_hom_inv p hψ]
  ring

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gr_split {W : Subgroup V} {H : Subgroup (padicInertiaSubgroup p)} {n q : ℕ} (c : Fin n → ℂ_[p])
    (ψ : Fin n → W → ℂ_[p]) (hψ : ∀ i, isCyclotomicEigenHom p ρ1 W H 1 (ψ i)) (Y : Fin q → W)
    (hfix : ∀ i e, ψ i (Y e) ∈ gr_fix p H) (hkill : ∀ e, ∑ i, c i * ψ i (Y e) = 0) :
    ∃ (r : ℕ) (b : Fin r → ℂ_[p]) (φ : Fin r → W → ℂ_[p]), (∀ j, isCyclotomicEigenHom p ρ1 W H 1 (φ j)) ∧
      (∀ j e, φ j (Y e) = 0) ∧ ∀ u, ∑ i, c i * ψ i u = ∑ j, b j * φ j u := by
  classical
  set K := gr_fix p H with hK
  set S : Submodule K ℂ_[p] := Submodule.span K (Set.range c) with hS
  haveI : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range c)
  set b0 := Module.finBasis K S with hb0
  have hmem : ∀ i, c i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  let coef : Fin n → Fin (Module.finrank K S) → K := fun i j => b0.repr ⟨c i, hmem i⟩ j
  have hsm : ∀ (κ : K) (z : ℂ_[p]), κ • z = (κ : ℂ_[p]) * z := fun κ z => rfl
  have hc : ∀ i, c i = ∑ j, (coef i j : ℂ_[p]) * (b0 j : ℂ_[p]) := by
    intro i
    have h := congrArg Subtype.val (b0.sum_repr ⟨c i, hmem i⟩)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul, hsm] at h
    exact h.symm
  refine ⟨Module.finrank K S, fun j => (b0 j : ℂ_[p]),
    fun j u => ∑ i, (coef i j : ℂ_[p]) * ψ i u, fun j => ?_, fun j e => ?_, fun u => ?_⟩
  · exact gr_eig_lin p ρ1 (fun i => (coef i j : ℂ_[p])) ψ (fun i => (coef i j).2) hψ
  · set κ : Fin (Module.finrank K S) → K := fun j' =>
      ⟨∑ i, (coef i j' : ℂ_[p]) * ψ i (Y e),
        K.sum_mem fun i _ => K.mul_mem (coef i j').2 (hfix i e)⟩ with hκ
    have h0 : ∑ j', κ j' • b0 j' = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, hsm, Submodule.coe_zero]
      have := hkill e
      simp only [hc, Finset.sum_mul] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [hκ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have := Fintype.linearIndependent_iff.1 b0.linearIndependent κ h0 j
    have h1 := congrArg Subtype.val this
    simpa [hκ] using h1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups

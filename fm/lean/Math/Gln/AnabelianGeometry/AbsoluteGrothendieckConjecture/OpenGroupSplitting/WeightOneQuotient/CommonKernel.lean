import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.SaturatedLattice

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cl_iota_inj {c : ℤ_[p]} (h : (rankOneBaseCp p).ι c = 0) : c = 0 := by
  have h' : algebraMap ℚ_[p] ℂ_[p] (c : ℚ_[p]) = 0 := h
  rw [map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective, PadicInt.coe_eq_zero] at h'
  exact h'

theorem cl_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)

variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem cl_eig_mono {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ H) {k : ℤ}
    {φ : V → ℂ_[p]} (hφ : isCyclotomicEigenHom p ρ V H k φ) : isCyclotomicEigenHom p ρ V H' k φ :=
  ⟨hφ.1, fun σ hσ => hφ.2 σ (hle hσ)⟩

theorem cl_keeps_mono {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ H)
    (hK : actionPreservesSubgroup p ρ H V) : actionPreservesSubgroup p ρ H' V :=
  fun σ hσ => hK σ (hle hσ)

def cl_A {V : Subgroup F} {R : ℕ} (b : Fin R → V) : Submodule ℤ_[p] (Fin R → ℤ_[p]) where
  carrier := {a | ∀ φ ∈ HomsOfWeight₂ p ρ V 1, ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r) = 0}
  add_mem' := fun {a a'} ha ha' φ hφ => by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, ha φ hφ, ha' φ hφ, add_zero]
  zero_mem' := fun φ _ => by simp
  smul_mem' := fun c a ha φ hφ => by
    have h := ha φ hφ
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    calc ∑ r, φ (b r) * ((rankOneBaseCp p).ι c * (rankOneBaseCp p).ι (a r))
        = (rankOneBaseCp p).ι c * ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h, mul_zero]

theorem cl_A_sat {V : Subgroup F} {R : ℕ} (b : Fin R → V) (c : ℤ_[p]) (a : Fin R → ℤ_[p])
    (hc : c ≠ 0) (ha : c • a ∈ cl_A p ρ b) : a ∈ cl_A p ρ b := by
  intro φ hφ
  have h := ha φ hφ
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at h
  have h2 : (rankOneBaseCp p).ι c * ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r) = 0 := by
    rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (cl_iota_inj p h3) hc
  · exact h3

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cl_A_ab (hF : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    (v : V) : padicAbelianization hb v ∈ cl_A p ρ b ↔ ∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ v = 0 := by
  constructor
  · intro h φ hφ
    obtain ⟨H, hHo, hH0, hφe⟩ := hφ
    rw [cl_expand p hF hV hb φ hφe.1 v]
    exact h φ ⟨H, hHo, hH0, hφe⟩
  · intro h φ hφ
    obtain ⟨H, hHo, hH0, hφe⟩ := hφ
    rw [← cl_expand p hF hV hb φ hφe.1 v]
    exact h φ ⟨H, hHo, hH0, hφe⟩

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

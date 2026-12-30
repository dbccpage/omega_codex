import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Spanning

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

def commonKernelSubmodule {V : Subgroup F} {R : ℕ} (b : Fin R → V) (Φ : Set (V → ℂ_[p])) : Submodule ℤ_[p] (Fin R → ℤ_[p]) where
  carrier := {a | ∀ φ ∈ Φ, ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r) = 0}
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

theorem commonKernelSubmodule_sat {V : Subgroup F} {R : ℕ} (b : Fin R → V) (Φ : Set (V → ℂ_[p])) (c : ℤ_[p])
    (a : Fin R → ℤ_[p]) (hc : c ≠ 0) (ha : c • a ∈ commonKernelSubmodule p b Φ) : a ∈ commonKernelSubmodule p b Φ := by
  intro φ hφ
  have h := ha φ hφ
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at h
  have h2 : (rankOneBaseCp p).ι c * ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r) = 0 := by
    rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (cl_iota_inj p h3) hc
  · exact h3

theorem commonKernelSubmodule_ab (hF : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    {Φ : Set (V → ℂ_[p])} (hΦ : ∀ φ ∈ Φ, isContinuousHomToCp p V φ) (v : V) :
    padicAbelianization hb v ∈ commonKernelSubmodule p b Φ ↔ ∀ φ ∈ Φ, φ v = 0 := by
  constructor
  · intro h φ hφ
    rw [cl_expand p hF hV hb φ (hΦ φ hφ) v]
    exact h φ hφ
  · intro h φ hφ
    rw [← cl_expand p hF hV hb φ (hΦ φ hφ) v]
    exact h φ hφ

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.C2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem c2_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F}
    (hV : IsOpen (V : Set F)) (W : F → ℂ_[p]) (hc : ContinuousOn W V)
    (hadd : ∀ v ∈ V, ∀ v' ∈ V, W (v * v') = W v + W v') {ν : F} (hν : ν ∈ V) (h0 : W ν = 0) {d : F}
    (hd : d ∈ Cyc ν) : W d = 0 := by
  have hVc : IsClosed (V : Set F) := Subgroup.isClosed_of_isOpen V hV
  have hz : (Subgroup.zpowers ν : Set F) ⊆ V := (Subgroup.zpowers_le.mpr hν)
  have hcl : closure (Subgroup.zpowers ν : Set F) ⊆ V := hVc.closure_subset_iff.mpr hz
  have h1 : W 1 = 0 := by
    have := hadd 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have hn : ∀ n : ℕ, W (ν ^ n) = 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hadd _ (V.pow_mem hν n) _ hν, ih, h0, add_zero]
  have hk : ∀ k : ℤ, W (ν ^ k) = 0 := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast]; exact hn n
    · have := hadd (ν ^ n) (V.pow_mem hν n) (ν ^ n)⁻¹ (V.inv_mem (V.pow_mem hν n))
      rw [mul_inv_cancel, h1, hn n, zero_add] at this
      rw [zpow_neg, zpow_natCast]; exact this.symm
  have himg : W '' (Subgroup.zpowers ν : Set F) ⊆ {0} := by
    rintro _ ⟨e, ⟨k, rfl⟩, rfl⟩
    exact hk k
  have hd' : d ∈ closure (Subgroup.zpowers ν : Set F) := by
    have : (Cyc ν : Set F) = closure (Subgroup.zpowers ν : Set F) := Subgroup.topologicalClosure_coe
    rw [← this]; exact hd
  have h2 := (hc.mono hcl).image_closure ⟨d, hd', rfl⟩
  have h3 : closure (W '' (Subgroup.zpowers ν : Set F)) ⊆ {0} := by
    rw [← closure_singleton (x := (0 : ℂ_[p]))] ; exact closure_mono himg
  exact h3 h2

end
end AbsoluteGrothendieck.W83.C2

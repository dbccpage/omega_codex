import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.WeightOneClosed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightOneHomClosed_holds_atEveryPrime : AbsoluteGrothendieck.DeterminantFactorization.WeightOneHomClosedAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hGal hSS hH2 hW01 N hN hnc 𝒰 hC B
  by_contra hB
  push Not at hB
  have hP : ProP p F := hGal.2.2.1
  have hne : ∃ U1, U1 ∈ 𝒰 := by
    obtain ⟨U, hU, -⟩ := hC.2 ⊤ isOpen_univ
    exact ⟨U, hU⟩
  have hex : ∃ k : ℕ, ∀ U ∈ 𝒰, ¬ AbsoluteGrothendieck.DeterminantFactorization.Many p ρ ∅ N U (k + 1) := by
    cases B with
    | zero =>
      obtain ⟨U, hU⟩ := hne
      exact absurd (gr_many_zero p ρ ∅ N U) (hB U hU)
    | succ k => exact ⟨k, hB⟩
  classical
  have hmax : ∀ U ∈ 𝒰, ¬ AbsoluteGrothendieck.DeterminantFactorization.Many p ρ ∅ N U (Nat.find hex + 1) := Nat.find_spec hex
  have hU1 : ∃ U1 ∈ 𝒰, AbsoluteGrothendieck.DeterminantFactorization.Many p ρ ∅ N U1 (Nat.find hex) := by
    rcases hm : Nat.find hex with _ | k
    · obtain ⟨U, hU⟩ := hne
      exact ⟨U, hU, gr_many_zero p ρ ∅ N U⟩
    · have hlt : k < Nat.find hex := by omega
      have := Nat.find_min hex hlt
      push Not at this
      exact this
  obtain ⟨U1, hU1𝒰, hm⟩ := hU1
  obtain ⟨hU1n, hU1o⟩ := hC.1 U1 hU1𝒰
  have hU1c : IsClosed (U1 : Set F) := Subgroup.isClosed_of_isOpen U1 hU1o
  set N1 := (⁅N ⊓ U1, N ⊓ U1⁆ : Subgroup F).topologicalClosure with hyp221
  have hSG : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p F := ⟨hP, Or.inl hGal.2.2.2.1⟩
  apply not_procyclic_commutator_inf_open_normal p hSG N hnc U1 hU1o hU1n
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, e, hL⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hGal.2.1 hP hSS hGal.2.2.2.2.1 hH2
  refine AbsoluteGrothendieck.ConfigurationProductFibres.orthogonalClosedSubgroupProcyclic_holds₂ p F g a b N1 hP hSS (Subgroup.isClosed_topologicalClosure _) ?_
  intro W hW
  obtain ⟨U, hU𝒰, hUle⟩ := hC.2 (W ⊓ U1) (by rw [Subgroup.coe_inf]; exact hW.inter hU1o)
  obtain ⟨hUn, hUo⟩ := hC.1 U hU𝒰
  refine ⟨U, hUn, hUo, hUle.trans inf_le_left, ?_⟩
  intro g' a' b' hS' s s' y y' hy hy' hsy hsy'
  have hvan : ∀ (z : U) (t : F), t⁻¹ * (z : F) * t ∈ N1 → ∀ φ ∈ HomsOfWeight₂ p ρ U 1, φ z = 0 := by
    intro z t hzt φ hφ
    obtain ⟨HK, hHK, -, hK, -⟩ := hGal.2.2.2.2.2 U hUo
    have hφ' := conj_mem_weightHom p ρ hGal.2.2.2.2.1 hGal.2.1 hUo hUn hHK hK t hφ
    have hcU : t⁻¹ * (z : F) * t ∈ U := by
      have := hUn.conj_mem _ z.2 t⁻¹
      simpa using this
    have h0 := gr_kl p ρ hP hN hU1c hm (hmax U hU𝒰) hUo hUn (hUle.trans inf_le_right) _ hφ'
      (fun _ h => ((Set.mem_empty_iff_false _).1 h).elim) ⟨_, hcU⟩ hzt
    have e : AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.conjOnNormalSubgroup U hUn t ⟨_, hcU⟩ = z := Subtype.ext (by
      simp [AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.conjOnNormalSubgroup, mul_assoc])
    rwa [e] at h0
  have hwt : ∀ (z t : F), z ∈ U → t⁻¹ * z * t ∈ N1 → AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.hasWeightIn p ρ U z 0 := by
    intro z t hz hzt H k φ hzU hHo hHH0 _ hE hne
    rcases hW01 U H k φ hUo hHo hHH0 (fun h0 => hne (by rw [h0]; rfl)) hE with h | h
    · exact h
    · subst h
      exact absurd (hvan ⟨z, hzU⟩ t hzt φ ⟨H, hHo, hHH0, hE⟩) hne
  have hrel := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g_atEveryPrime p H0 F ρ hGal Ph g gen pr ρt e hL U hUo g' a' b' hS'
  exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_iso_atEveryPrime p H0 F ρ hGal Ph g gen pr ρt e hL U hUo g' a' b' hS' hrel y y' 0 0
    hy hy' (hwt y s hy hsy) (hwt y' s' hy' hsy') (by norm_num)

end

end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups

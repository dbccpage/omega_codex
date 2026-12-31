import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Multiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem eigen_hom_kills_cusp_of_weight_ne_one_atEveryPrime (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0) (k : ℤ)
    (hk : k ≠ 1) (φ : N → ℂ_[p]) (hφ : isCyclotomicEigenHom p ρ N H k φ) (d : N) (hd : (d : F) ∈ Cusp x) :
    φ d = 0 := by
  have hNc : IsClosed (N : Set F) := N.isClosed_of_isOpen hN
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hMo : IsOpen (N.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (N.normalCore_isClosed hNc)
  have hMn : N.normalCore.Normal := Subgroup.normalCore_normal N
  have hMN : N.normalCore ≤ N := N.normalCore_le
  set M := N.normalCore with hM
  let φ' : M → ℂ_[p] := fun m => φ ⟨m, hMN m.2⟩
  have hφ' : isCyclotomicEigenHom p ρ M H k φ' := by
    refine ⟨⟨hφ.1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => hφ.1.2 ⟨u, hMN u.2⟩ ⟨v, hMN v.2⟩⟩, ?_⟩
    intro σ hσ u h
    exact hφ.2 σ hσ ⟨u, hMN u.2⟩ (hMN h)
  have hkill := CuspWeights.eigenhomKillsCusps_holds_atEveryPrime p (vanishingOfLocalVanishing_holds₂_atEveryPrime p) H0 F ρ g n α β x hyp M H k φ' hMn hMo hH hHH0 hφ' hk
  have hj : M.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hdM : (d : F) ^ M.index ∈ M := Subgroup.pow_index_mem M _
  have hdC : (d : F) ^ M.index ∈ Cusp x := by
    obtain ⟨c, t, h⟩ := hd
    exact ⟨c, t, Subgroup.pow_mem _ h _⟩
  have h0 := hkill ⟨_, hdM⟩ hdC
  have h1 : φ (d ^ M.index) = 0 := by
    rw [← h0]
    rfl
  rw [CuspWeights.cpHom_map_pow p hφ.1] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (by exact_mod_cast h) hj
  · exact h

end

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights

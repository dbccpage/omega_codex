import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem comapProjection_continuous {Ph F : Type} [Group Ph] [Group F] [TopologicalSpace Ph]
    [TopologicalSpace F] (pr : Ph →* F) (hpr : Continuous pr) (V : Subgroup F) :
    Continuous (comapProjection pr V) :=
  continuous_induced_rng.2 (hpr.comp continuous_subtype_val)

theorem senMatrix_rows_freeCover {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (hp2 : p ≠ 2)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d)) (n : ℕ)
    (Th : Fin d × (Fin d →₀ ℕ) → Fin d × (Fin d →₀ ℕ) → ℂ_[p])
    (hUp : UpData p ρ hp2 Ph g gen pr ρt e V d gt H a U n Th)
    (ψ : V →* ℂ_[p]ˣ) (hlc : IsLocallyConstant ψ) (hψn : ∀ v, ψ v ^ (p ^ n) = 1) :
    ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ H0 ∧
      PreservesSubgroupChar p ρt Hz (V.comap pr) (ψ.comp (comapProjection pr V)) ∧
      Matrix.vecMul (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1)
          (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hp2 n)
            (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) = 0 ∧
      ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)), ∀ (k : ℤ) (H' : Subgroup (padicInertiaSubgroup p)),
        IsOpen (H' : Set (padicInertiaSubgroup p)) →
        (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H' →
          twistedEquivarianceDefect p ρt (V.comap pr) σ k φ ∈ coboundarySubmodule p (V.comap pr) (ψ.comp (comapProjection pr V))) →
        ∃ b : ℂ_[p], Matrix.vecMul (fun j => φ (gt j))
            (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hp2 n)
              (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) =
          (k : ℂ_[p]) • (fun j => φ (gt j)) + b • (fun j => (ψ (comapProjection pr V (gt j)) : ℂ_[p]) - 1) := by
  classical
  obtain ⟨hL, hVo, hF, hHo, hHH0, hK, hMod, hA3a, hA3U, hIsMat, hDer⟩ := hUp
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    rcases Nat.lt_or_ge p 3 with h | h
    · exact absurd (by omega : p = 2) hp2
    · exact h
  have hVto : IsOpen (((V.comap pr) : Subgroup Ph) : Set Ph) := hVo.preimage hL.2.2.1
  have hAct : Continuous fun q : H0 × Ph => ρt q.1 q.2 := hL.2.2.2.2.2.2.1
  have hcoord := fun l : Fin d => ((free_basis_exists_homs p Ph (V.comap pr) d gt hVto hF).2.1
    (fun i => if i = l then (1 : ℤ_[p]) else 0)).exists
  choose f hf hfg using hcoord
  have hlct : IsLocallyConstant (ψ.comp (comapProjection pr V)) :=
    hlc.comp_continuous (comapProjection_continuous pr hL.2.2.1 V)
  set ψ' : PPowerTorsionChars p (V.comap pr) n := ⟨ψ.comp (comapProjection pr V), hlct, fun v => hψn _⟩ with hψdef
  set z : Fin d → ℂ_[p] := fun k => (ψ'.1 (gt k) : ℂ_[p]) - 1 with hzdef
  have hzn : ∀ k, (1 + z k) ^ (p ^ n) = 1 := fun k => by
    have := congrArg Units.val (ψ'.2.2 (gt k))
    simpa [hzdef] using this
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hKz : actionPreservesSubgroup p ρt Hz (V.comap pr) := fun σ hσ => hK σ (hHzH hσ)
  have hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Hz → ∀ v : (V.comap pr), ∀ h : ρt σ (v : Ph) ∈ (V.comap pr),
      (ψ'.1 ⟨ρt σ (v : Ph), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ'.1 v : ℂ_[p]) := by
    intro σ hσ v h
    have hcσ : Continuous fun u : Ph => ρt σ u :=
      hAct.comp (continuous_const.prodMk continuous_id)
    rw [char_action_eq_of_matrixCongrOneModPow p ρt hF n ψ' σ (hK σ (hHzH hσ)) hcσ f hf hfg (a σ)
      (fun l i => hA3a σ (hHzH hσ) (f l) (hf l) i) (hHzF _ hσ).2 v h]
    refine (smul_root_eq_of_dvd_cyclotomicChar_sub_one p ?_ (σ : padicInertiaSubgroup p) (hHzF _ hσ).1).symm
    have := congrArg Units.val (ψ'.2.2 v)
    simpa using this
  have hIsChar : IsPPowerOrderChar p (V.comap pr) ψ'.1 := ⟨ψ'.2.1, n, ψ'.2.2⟩
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U n z Th hMod hzn hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows ρt (V.comap pr) gt ψ'.1 ψ'.2.1 n ψ'.2.2 Hz (hHzH.trans hHH0) hKz U
    (fun σ hσ => hA3U σ (hHzH hσ) ψ'.1 hIsChar) (fun σ hσ => (hHzF σ hσ).1) hkeep
  refine ⟨Hz, hHzo, hHzH.trans hHH0, ⟨hKz, hkeep⟩, ?_, fun φ hφ k H' hH'o htw => ?_⟩
  · have hH2 : IsOpen ((Hz ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]
      exact hHzo.inter hHzo
    exact (vecMul_derivative_of_weight_row p hp3 hHzo hDz (fun j => (ψ'.1 (gt j) : ℂ_[p]) - 1)
      (fun j => (ψ'.1 (gt j) : ℂ_[p]) - 1) 0 hH2 (fun _ => 0) hrows.1 (fun σ hσ => by
        rw [(hrows.1 σ hσ.1).1]
        funext j
        simp [chiPow_zero, (hrows.1 σ hσ.1).2 j])).1
  · obtain ⟨cc, hcc⟩ := hrows.2 φ k H' hφ htw
    have hH2 : IsOpen ((Hz ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf]
      exact hHzo.inter hH'o
    obtain ⟨-, b, hb⟩ := vecMul_derivative_of_weight_row p hp3 hHzo hDz _ _ k hH2 cc hrows.1 hcc
    exact ⟨b, hb⟩

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

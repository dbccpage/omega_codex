import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.EigenColumns
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_crossedHom_dual_basis_expansion (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (V : Subgroup F) (d : ℕ)
    (g : Fin d → V) (hVo : IsOpen (V : Set F)) (hF : IsFreeProPBasis p V d g) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsPPowerOrderChar p V ψ) :
    ∃ f : Fin d → V → ℂ_[p], (∀ i, f i ∈ crossedHomSubmodule p V ψ) ∧ (∀ i j, f i (g j) = if j = i then 1 else 0) ∧
      (∀ c : Fin d → ℂ_[p], ∃ φ ∈ crossedHomSubmodule p V ψ, ∀ j, φ (g j) = c j) ∧
      ∀ φ ∈ crossedHomSubmodule p V ψ, ∀ v, φ v = ∑ i, φ (g i) * f i v := by
  classical
  have hex := ((free_basis_exists_homs p) F V d g hVo hF).2.2 ψ hψ
  choose f hf using fun i : Fin d => (hex (fun j => if j = i then (1 : ℂ_[p]) else 0)).exists
  refine ⟨f, fun i => (hf i).1, fun i j => (hf i).2 j, fun c => ?_, fun φ hφ v => ?_⟩
  · obtain ⟨φ, hφ, hφg⟩ := (hex c).exists
    exact ⟨φ, hφ, hφg⟩
  · have hsum : (∑ i, φ (g i) • f i) ∈ crossedHomSubmodule p V ψ :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i).1
    have heq : φ = ∑ i, φ (g i) • f i := (hex fun j => φ (g j)).unique ⟨hφ, fun _ => rfl⟩
      ⟨hsum, fun j => by simp [Finset.sum_apply, (hf _).2]⟩
    have := congrFun heq v
    simpa [Finset.sum_apply] using this

theorem continuous_comapProjection {Ph F : Type} [Group Ph] [Group F] [TopologicalSpace Ph]
    [TopologicalSpace F] {pr : Ph →* F} (hpr : Continuous pr) (V : Subgroup F) :
    Continuous (comapProjection pr V) :=
  (hpr.comp continuous_subtype_val).subtype_mk _

def ColGrp_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : GalHypS p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    UpData p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      ∃ (m : ℕ) (xs : Fin m → V.comap pr) (Hy : Subgroup (padicInertiaSubgroup p)),
        IsOpen (Hy : Set (padicInertiaSubgroup p)) ∧
        (∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ((∀ r : V.comap pr, (r : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen → φ r = 0) ↔ ∀ t, φ (xs t) = 0)) ∧
        (∀ σ ∈ Hy, ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ∀ φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          (∀ j, φ' (gt j) = ∑ i, φ (gt i) *
            fibreMatrix p U (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) σ i j) →
          ∀ t, φ' (xs t) = cyclotomicCharCp p σ * φ (xs t)) ∧
        ∀ σ ∈ Hy, ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ∀ φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          (∀ j, φ' (gt j) = σ • φ (gt j)) → ∀ t, φ' (xs t) = σ • φ (xs t)

theorem eig_of_grp (hC : ColGrp_Cut p) : ColEig_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  obtain ⟨m, xs, Hy, hHyo, hann, heig, hfix⟩ :=
    hC H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  have hpr : Continuous pr := hU.1.2.2.1
  have hVo : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hU.2.1.preimage hpr
  have hIsChar : IsPPowerOrderChar p (V.comap pr) (ψ.comp (comapProjection pr V)) :=
    ⟨hψ.comp_continuous (continuous_comapProjection hpr V), n, fun v => hψn _⟩
  obtain ⟨f, hfZ, hfg, hrow, hexp⟩ := exists_crossedHom_dual_basis_expansion p Ph (V.comap pr) d gt hVo hU.2.2.1 _ hIsChar
  set Vz := fibreMatrix p U (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1)
  refine ⟨m, fun t i => f i (xs t), Hy, hHyo, fun t σ hσ => ⟨?_, fun j => ?_⟩, fun φ hφ => ?_⟩
  · funext k
    have hZ : (∑ j, Vz σ k j • f j) ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hfZ j)
    have h := heig σ hσ (f k) (hfZ k) _ hZ (fun j => by
      simp [Finset.sum_apply, hfg]) t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    exact h
  · have h := hfix σ hσ (f j) (hfZ j) (f j) (hfZ j) (fun l => by
      rw [hfg]
      split_ifs
      · exact (map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm
      · exact (map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)).symm) t
    exact h.symm
  · rw [hann φ hφ]
    refine forall_congr' fun t => ?_
    rw [hexp φ hφ (xs t)]
    rfl

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

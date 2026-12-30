import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.DualBasisColumns
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.FixedField

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem crossedHom_eq_smul_of_eq_on_basis (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (V : Subgroup F) (d : ℕ)
    (g : Fin d → V) (hVo : IsOpen (V : Set F)) (hF : IsFreeProPBasis p V d g) (ψ : V →* ℂ_[p]ˣ)
    (hψ : IsPPowerOrderChar p V ψ) (σ : padicInertiaSubgroup p) (hσψ : ∀ v, σ • (ψ v : ℂ_[p]) = ψ v)
    (φ : V → ℂ_[p]) (hφ : φ ∈ crossedHomSubmodule p V ψ) (φ' : V → ℂ_[p]) (hφ' : φ' ∈ crossedHomSubmodule p V ψ)
    (hg : ∀ j, φ' (g j) = σ • φ (g j)) : ∀ v, φ' v = σ • φ v := by
  have hex := ((free_basis_exists_homs p) F V d g hVo hF).2.2 ψ hψ
  have hσZ : (fun v => σ • φ v) ∈ crossedHomSubmodule p V ψ := by
    refine ⟨(AbsoluteGrothendieck.SenDataFromTilt.Claim.continuous_baseGaloisGroup_smul σ).comp hφ.1, fun v w => ?_⟩
    show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (φ (v * w)) =
      (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (φ v) +
        (ψ v : ℂ_[p]) * (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (φ w)
    rw [hφ.2 v w, map_add, map_mul]
    simp only [MulSemiringAction.toRingHom_apply]
    congr 2
    exact hσψ v
  have h := (hex fun j => σ • φ (g j)).unique ⟨hφ', hg⟩ ⟨hσZ, fun _ => rfl⟩
  exact fun v => congrFun h v

def ColGrp2_Cut : Prop :=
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
        ∀ σ ∈ Hy, ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ∀ φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          (∀ j, φ' (gt j) = ∑ i, φ (gt i) *
            fibreMatrix p U (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) σ i j) →
          ∀ t, φ' (xs t) = cyclotomicCharCp p σ * φ (xs t)

theorem grp_of_grp2 (hC : ColGrp2_Cut p) : ColGrp_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  obtain ⟨m, xs, Hy, hHyo, hann, heig⟩ :=
    hC H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  have hpr : Continuous pr := hU.1.2.2.1
  have hVo : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hU.2.1.preimage hpr
  have hIsChar : IsPPowerOrderChar p (V.comap pr) (ψ.comp (comapProjection pr V)) :=
    ⟨hψ.comp_continuous (continuous_comapProjection hpr V), n, fun v => hψn _⟩
  obtain ⟨-, -, hF, hHo, -, -, hMod, -⟩ := hU
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hH2o : IsOpen ((Hy ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHyo.inter hHzo
  refine ⟨m, xs, Hy ⊓ Hz, hH2o, hann, fun σ hσ => heig σ hσ.1, fun σ hσ φ hφ φ' hφ' hg t => ?_⟩
  have hσψ : ∀ v, σ • ((ψ.comp (comapProjection pr V) v : ℂ_[p]ˣ) : ℂ_[p]) = (ψ.comp (comapProjection pr V) v : ℂ_[p]) :=
    fun v => smul_root_eq_of_dvd_cyclotomicChar_sub_one p (by
      have := congrArg Units.val (hψn (comapProjection pr V v))
      simpa using this) σ (hHzF σ hσ.2).1
  exact crossedHom_eq_smul_of_eq_on_basis p Ph (V.comap pr) d gt hVo hF _ hIsChar σ hσψ φ hφ φ' hφ' hg (xs t)

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

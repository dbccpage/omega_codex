import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.VertexCocycle
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem mv_core (ρ : H0 →* MulAut F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hp : p ≠ 2)
    (hA : isJointlyContinuousAction p H0 F ρ) {k r : ℕ} (z : Fin k → F) (D : Fin r → Subgroup F)
    (o t : Fin k → Fin r) (a a' : Fin k → F) (gv nv : Fin r → ℕ)
    (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v)
    (hD : ∀ v, IsClosed (D v : Set F))
    (hB : ∀ s, Bdry (D (o s)) (y (o s)) ((a s)⁻¹ * z s * a s) ∧
      Bdry (D (t s)) (y (t s)) ((a' s)⁻¹ * z s * a' s))
    (hN : ∀ s u, Cyc (u * z s * u⁻¹) ≤ Cyc (z s) → u ∈ Cyc (z s))
    (hv : ∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut (D v)),
      IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ TwistOn p ρ (D v) H1 h f ρ1 ∧ ProP p (D v) ∧
        MarkSys p (α' v) (β' v) (y v) ∧ isJointlyContinuousAction p H1 (D v) ρ1 ∧ Marked p ρ1 (y v))
    {A : Type} [AddCommGroup A] (V : Subgroup F) (hV : IsOpen (V : Set F)) (φ : F → A)
    (hφ : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x + φ y)
    (hφ0 : ∀ v g, ∀ d ∈ V, g⁻¹ * d * g ∈ D v → φ d = 0)
    (q0 : Fin r × F) (τ : F) (hτ : τ ∈ V)
    (hE : Relation.EqvGen (Nbr D o t a a') q0 (q0.1, τ * q0.2)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ρ σ τ ∈ V ∧ φ (ρ σ τ) = φ τ := by
  have hex : ∀ v, ∃ fe : H0 → F, mv_Loc p ρ (D v) (y v) fe := fun v => by
    obtain ⟨H1, h, f, ρ1, hH1, hT, hP, hM, hA1, hMk⟩ := hv v
    obtain ⟨fe, hfe, -⟩ := mv_loc_of p ρ hp hA (D v) (hD v) (α' v) (β' v) (y v) H1 h f ρ1 hH1 hT hP
      hM hA1 hMk
    exact ⟨fe, hfe⟩
  choose fe hL using hex
  have key : ∀ q q', Relation.EqvGen (Nbr D o t a a') q q' →
      ∀ᶠ σ : H0 in 𝓝 (1 : H0), φ (treeVertexCocycle p ρ fe q σ) = φ (treeVertexCocycle p ρ fe q' σ) := by
    intro q q' h
    induction h with
    | rel q q' h =>
      rcases h with ⟨h1, h2⟩ | ⟨s, g, rfl, rfl⟩
      · obtain ⟨v, g⟩ := q
        obtain ⟨v', g'⟩ := q'
        have h1' : v = v' := h1
        subst h1'
        have h3 := mv_step_same p ρ D y fe hL V hV φ hφ hφ0 v g (g⁻¹ * g') h2
        rwa [mul_inv_cancel_left] at h3
      · exact mv_step_edge p ρ z D o t a a' y fe hL V hV φ hφ hφ0 hD hB hN s g
    | refl q => exact Eventually.of_forall fun _ => rfl
    | symm q q' _ ih => exact ih.mono fun _ h => h.symm
    | trans q q' q'' _ _ ih1 ih2 =>
      filter_upwards [ih1, ih2] with σ h1 h2
      exact h1.trans h2
  apply mv_sub p hH0
  filter_upwards [key _ _ hE, (hL q0.1).1 q0.2 V hV, (hL q0.1).1 (τ * q0.2) V hV] with σ h1 h2 h3
  have h2' : treeVertexCocycle p ρ fe q0 σ ∈ V := h2
  have h3' : treeVertexCocycle p ρ fe (q0.1, τ * q0.2) σ ∈ V := h3
  have e : ρ σ τ = (treeVertexCocycle p ρ fe (q0.1, τ * q0.2) σ)⁻¹ * (τ * treeVertexCocycle p ρ fe q0 σ) := by
    simp only [treeVertexCocycle, map_mul]
    group
  have hm : ρ σ τ ∈ V := by
    rw [e]
    exact V.mul_mem (V.inv_mem h3') (V.mul_mem hτ h2')
  refine ⟨hm, ?_⟩
  rw [e, hφ _ (V.inv_mem h3') _ (V.mul_mem hτ h2'), hφ _ hτ _ h2', mv_add_inv V φ hφ h3', ← h1]
  abel
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂

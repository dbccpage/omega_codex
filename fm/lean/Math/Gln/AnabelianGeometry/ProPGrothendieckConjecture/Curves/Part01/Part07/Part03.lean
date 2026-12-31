import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Punctures.WeightZeroConsequence

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.PadicSimpsonCocycles
theorem character_eq_zero_of_inertia {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {h : ProPGrothendieck.Ge M →* Q} {C}
    (G : IsProPCurveGroup p C h) (O : OpenSubgroup Q) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants (Qb p) V) {u : ProPGrothendieck.Ge M} (hu : ∀ x ∈ V, V.valuation (u.1 x - x) < 1) (m : h u ∈ O) {ψ} (f : ψ ∈ HodgeTateWeightZeroPart p h O.toSubgroup) : ψ ⟨h u, m⟩ = 0 := by
  classical
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) (⟨h u, m⟩ : O.toSubgroup))) f
  intro ψ g
  obtain ⟨_, _, t, B, π, mp, i⟩ := existsUnramifiedContinuousMap_holds p X hp M C Q h G
  have := G.1.2.2.2.1
  obtain ⟨ι, hι, -, -⟩ := exists_geometric_group_hom_aut M (AlgEquiv.refl : X.Ω ≃ₐ[Qb p] X.Ω)
  replace hι : ∀ x, ι u x = u.1 x := hι u
  obtain ⟨l, hl⟩ : ∃ l : Q → ℂ_[p], ∀ a : O.toSubgroup, l a = ψ a := ⟨fun a => if o : a ∈ O.toSubgroup then ψ ⟨a, o⟩ else 0, fun a => dif_pos a.2⟩
  have z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l := ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 (g.1.congr fun a => (hl a).symm), rfl, fun a ha b hb =>
    ⟨by simp, by simpa [← hl] using g.2.1 ⟨a, ha⟩ ⟨b, hb⟩⟩⟩
  have b := (FZ_holds₂ p X hp t B _ Q π mp X M C h _ G i O l z).1 (by rw [funext hl]; exact Submodule.subset_span g)
  have j : ι u ∈ X.PointwiseFixingSubgroup M := mem_Fx_iff_forall_apply_eq.2 fun x o => (hι x).trans (u.1.commutes ⟨x, o⟩)
  obtain ⟨w, e, e'⟩ := i _ j
  obtain rfl : u = w := Subtype.ext (AlgEquiv.ext fun x => (hι x).symm.trans (e x))
  replace v := Pl_Qb_iff_Pl_padic.1 v
  have := f3_res hp (l := l ∘ π) (affine_matrix_cocycle_comp_openSubgroup mp O z) (fun _ o => mp.ft o.1) mp.ne (fun W o => congrFun b ⟨W, o⟩) V v (ι u) ⟨j, e' ▸ m⟩
    (smul_valuationSubring_eq_iff₂.2 fun y => by rw [hι]; exact ((inertia_iff_decomposition v u.1).1 hu y).symm)
  exact (hl ⟨h u, m⟩).symm.trans ((congrArg l e').trans this)
theorem w0_of : W0 := by
  rintro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp - mc _ _ O ψ f ⟨y, m⟩ ⟨H, a, b⟩
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨V, v, rfl⟩ := mc.2.2.2.2.2.le a
  obtain ⟨u, hu, rfl⟩ := b
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  exact character_eq_zero_of_inertia hp (X := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }) G O v hu m f
end ProPGrothendieck.CurveTowers.A

import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.UnitaryStructure
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Lemmas
open scoped Topology InnerProductSpace ENNReal
open MeasureTheory Filter ContinuousLinearMap
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CuspidalSubspaceClosure
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
def incl (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) : HS hσ →ₗᵢ[ℂ] HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) :=
  ⟨Submodule.inclusion (Submodule.topologicalClosure_mono (by
    rintro _ ⟨φ, rfl⟩
    exact ⟨⟨φ.1, hσ.1 φ.2⟩, rfl⟩)), fun _ => rfl⟩
theorem incl_j (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (φ : σ) :
    incl hσ hD (jH hσ φ) = jH (cuspidalL2Space_closed_invariant hD) ⟨φ.1, hσ.1 φ.2⟩ := rfl
theorem incl_ρ (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (g : H) (x : HS hσ) :
    incl hσ hD ((lTwoClosureRep hσ hD).ρ g x) = (LC 𝒩 hD).ρ g (incl hσ hD x) := by
  have c1 : Continuous fun x => incl hσ hD ((lTwoClosureRep hσ hD).ρ g x) :=
    (incl hσ hD).continuous.comp ((lTwoClosureRep hσ hD).ρ g).continuous
  have c2 : Continuous fun x => (LC 𝒩 hD).ρ g (incl hσ hD x) :=
    ((LC 𝒩 hD).ρ g).continuous.comp (incl hσ hD).continuous
  refine congrFun ((denseRange_jH hσ).equalizer c1 c2 (funext fun φ => ?_)) x
  show incl hσ hD (π0 hσ g (jH hσ φ)) = π0 _ g (incl hσ hD (jH hσ φ))
  rw [π0_j hσ hD, incl_j, incl_j, π0_j _ hD]
  rfl
theorem incl_range (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) {y}
    (hy : y ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ) : ∃ x, incl hσ hD x = y := by
  have cl : IsClosed (LinearMap.range (incl hσ hD).toLinearMap : Set (HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD))) :=
    (incl hσ hD).isometry.isClosedEmbedding.isClosed_range
  refine Submodule.topologicalClosure_minimal _ ?_ cl hy
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨jH hσ ⟨φ.1, hφ⟩, rfl⟩
theorem hom_back {G : Type} [Group G] [TopologicalSpace G] (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) (X : URep G) (j : G →* H) {T} (hT : T ∈ BoundedIntertwiners X (LC 𝒩 hD) j)
    (T0 : T ≠ 0) (hz : ∀ u, T u ∈ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ) : BoundedIntertwiners X (ur (hsURep h hD hΓ)) j ≠ ⊥ := by
  set U := incl h.1 hD with hU
  let A : HS (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) →L[ℂ] HS h.1 := adjoint U.toContinuousLinearMap
  have AU : ∀ x, A (U x) = x := fun x => ext_inner_right ℂ fun y => by
    rw [adjoint_inner_left]
    exact U.inner_map_map x y
  refine (Submodule.ne_bot_iff _).2 ⟨A ∘L T, fun g u => ?_, fun z => T0 (ContinuousLinearMap.ext fun u => ?_)⟩
  · obtain ⟨x, hx⟩ := incl_range h.1 hD (hz u)
    show A (T (X.ρ g u)) = (lTwoClosureRep h.1 hD).ρ (j g) (A (T u))
    rw [hT g u, ← hx, ← hU, AU, ← incl_ρ h.1 hD, ← hU, AU]
  · obtain ⟨x, hx⟩ := incl_range h.1 hD (hz u)
    have e := DFunLike.congr_fun z u
    have e' : A (T u) = 0 := e
    rw [← hx, ← hU, AU] at e'
    rw [← hx, e', map_zero]
    rfl
end hs
section dat
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL
def cuspClosureDatum {π : Cusp K (Fin n)} {c : ℝ} [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ]
    {D : Set (GA K (Fin n))} (h : CuspRep (Gam K n c) (AdelicUnipotentRadicals K n) μ D π.1) (hD : IsFundamentalDomain (Gam K n c) D μ)
    (hΓ : ∀ Q : Set (GA K (Fin n)), IsCompact Q → (Q ∩ Gam K n c).Finite) (hf : μ D < ⊤)
    (hs : Smoother (Gam K n c) (AdelicUnipotentRadicals K n) μ D) : Dat π :=
  haveI := WhittakerFunctionals.right_of_lattice μ hD hf
  { s := 0
    E := hsURep h hD hΓ
    i := jH h.1
    inj := hilbertEmbedding_injective h.1 hD
    dense := denseRange_jH h.1
    eqv := fun g φ => by
      rw [zero_mul, Complex.exp_zero, one_smul]
      exact (π0_j h.1 hD g φ).symm
    compactApproximateIdentity₂ := ⟨μ, inferInstance, compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs⟩
    conv := fun X _ _ _ _ _ ν _ p hp α hα φ => by
      obtain ⟨m, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
      refine ⟨⟨_, m⟩, rfl, ?_⟩
      simp only [zero_mul, Complex.exp_zero, mul_one]
      exact e.symm }
end dat
end UnitaryBaseChange.CuspidalSubspaceClosure

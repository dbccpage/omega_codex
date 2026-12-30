import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ExtensionsWithoutNodes.OuterModelStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.FrameOfWeilLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Weights.WeightsAndLocalLawStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.LocalLaw

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth

open Filter Topology AnabelianReciprocityLaw AnabelianReciprocityLaw.Weights Eigenforms.Smooth
open Eigenforms (HasNode)

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p}

theorem exists_outerModel (h : ProPGrothendieck.MarkedSurfaceGroups.ActsAsOnCurve p (localAction X ι) (localConstants X ι) Set.univ {p} {{1}}) :
    ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] k ∧ Nonempty (OuterModel p X ι k) := by
  obtain ⟨k, finite, Ω, _, _, _, F, S, θ, h, ⟨⟨fg, trdeg, constants, algebraic, -⟩, hc, hs, hker, -, hI⟩, outer⟩ := h
  let C : FieldCurve k := { Ω, F, fg, trdeg, constants, algebraic, cusps := ∅, finite := Set.finite_empty }
  have hS : h.ker = ProPGrothendieck.NuS F ∅ {p} := by
    refine hker.trans (congrArg sInf (Set.ext fun U => ⟨fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV _ s hs => ?_⟩,
      fun hU => ⟨hU.1, hU.2.1, hU.2.2.1, fun V hV _ => hU.2.2.2 V hV id⟩⟩))
    exact Subgroup.mem_sInf.1
      (hker.le ((Set.eq_of_mem_singleton (hI.superset ⟨V, hV, rfl⟩)).subset ⟨s, hs, rfl⟩)) U hU
  refine ⟨k, finite, ⟨C, rfl, θ, h, hc, hs, fun s => (Subgroup.ext_iff.1 hS s).trans (mem_proKernel_iff C s),
    fun (s : Gal(Ω/F)) e he => ?_⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(PadicAlgCl p/k), ∀ y, θ (σ y) = s (θ y) :=
    let _ := θ.toAlgebra
    have := IsScalarTower.of_algHom θ
    ⟨_, (s.restrictScalars k).restrictNormal_commutes (PadicAlgCl p)⟩
  exact outer s σ _ hσ
    ⟨⟨(e, σ.restrictScalars ℚ_[p]), fun y => θ.injective ((he y).trans (hσ _).symm)⟩, trivial, rfl, rfl⟩

theorem potentially_curve [NumberField K] (law : Dyadic.Weights.LocalLaw p) (hX : Dyadic.Weights.Frame p g X)
    (hι : ¬HasNode X ι) : ProPGrothendieck.MarkedSurfaceGroups.ActsAsOnCurve p (localAction X ι) (localConstants X ι) Set.univ {p} {{1}} := by
  obtain ⟨a, b, hab⟩ := hX.generators
  obtain ⟨μ, ⟨-, hμ⟩, cyclotomic⟩ := hX.cyclotomic a b hab
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (localGroup X ι) := {}
  have hodgeTate : Dyadic.Weights.IsHodgeTate (localGeometric X ι) (localAction X ι) (localConstants X ι) :=
    { continuous_inclusion := continuous_localGeometric X ι
      injective := localGeometric_injective X ι
      continuous := continuous_localConstants X ι
      isOpen := ((isOpen_decomposition ι).isOpenMap_subtype_val.comp (isOpenMap_localProj X ι)).isOpen_range
      ker := ((localProj X ι).ker_comp_of_injective _ (decomposition ι).subtype_injective).trans (ker_localProj X ι)
      conj := localGeometric_localAction X ι
      weights := hX.weights ι (localGroup X ι) (localAction X ι) rfl fun _ _ => rfl }
  obtain ⟨R, hR⟩ := (eventually_localGroup X ι).1 <|
    ((X.continuous.comp (continuous_localInclusion X ι)).tendsto' 1 1 X.proj.map_one).eventually cyclotomic
  refine law ⟨X.Δ, g, a, b, hX.surface.1, hab⟩ (localGroup X ι) _ _ _ hodgeTate
    ⟨R.comap _ (continuous_localInclusion X ι), fun e he => ⟨?_, fun l m hl hm => ?_⟩⟩
    fun _ hy h => hι (hasNode_of_finite_orbit hy h)
  · exact ((IsTopologicalGroup.continuous_conj e.1.1).comp continuous_subtype_val).subtype_mk _
  exact (hμ e.1.1 (localAction X ι e) (fun _ => rfl) l m hl hm).trans <|
    congrArg (fun u : ℤ_[p]ˣ => u * ProPGrothendieck.om p a b l m) ((hR e he).trans (cyclotomicCharacter_eq_local ι e.2))

theorem outerModelOfNoNode (law : Dyadic.Weights.LocalLaw p) (framed : Dyadic.Weights.WeilIsFramed p) :
    OuterModelOfNoNode p :=
  fun g K _ _ X _ hX hι => exists_outerModel (potentially_curve law (framed g K X hX) hι)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Smooth

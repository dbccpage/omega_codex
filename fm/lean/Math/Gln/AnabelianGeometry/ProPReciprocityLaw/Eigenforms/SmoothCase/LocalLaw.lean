import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.Completion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.GaloisDescent
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.GeometricallyProPModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.FunctionFieldStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Weights.Frame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ExactCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.MaximalCyclicOrbits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open Filter Topology IntermediateField AnabelianReciprocityLaw AnabelianReciprocityLaw.Weights

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p)

def localGeometric : X.Δ →* localGroup X ι :=
  (localProj X ι).ker.subtype.comp (localKerEquiv X ι).symm.toMonoidHom

def localAction : localGroup X ι →* MulAut X.Δ := MulAut.conjNormal.comp (localInclusion X ι)

def localConstants : localGroup X ι →* AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p := (decomposition ι).subtype.comp (localProj X ι)

theorem continuous_localGeometric : Continuous (localGeometric X ι) :=
  (localKerEquiv X ι).symm.continuous.subtype_val

theorem continuous_localConstants : Continuous (localConstants X ι) := (continuous_localProj X ι).subtype_val

theorem localGeometric_injective : Function.Injective (localGeometric X ι) :=
  Subtype.val_injective.comp (localKerEquiv X ι).symm.injective

theorem ker_localProj : (localProj X ι).ker = (localGeometric X ι).range :=
  le_antisymm (fun z hz => ⟨localKerEquiv X ι ⟨z, hz⟩, localInclusion_injective X ι rfl⟩)
    fun _ ⟨x, hx⟩ => hx ▸ ((localKerEquiv X ι).symm x).2

theorem localGeometric_localAction (e : localGroup X ι) (x : X.Δ) :
    localGeometric X ι (localAction X ι e x) = e * localGeometric X ι x * e⁻¹ :=
  localInclusion_injective X ι rfl

variable {X ι}

theorem hasNode_of_finite_orbit {y : X.Δ} (hy : y ≠ 1) (h : ProPGrothendieck.MarkedSurfaceGroups.HasFiniteOrbitUnder (localAction X ι) Set.univ y) :
    HasNode X ι := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨R, hR⟩ := (eventually_localGroup X ι (P := (· ∈ U))).1 U.mem_nhds_one
  exact ⟨y, hy, mem_of_superset R.mem_nhds_one fun e he ⟨σ, hσ⟩ => hU ⟨(e, σ), hσ⟩ (hR _ he) trivial⟩

variable [NumberField K]

theorem potentially_curve (hX : Weights.Frame p g X) (hι : ¬HasNode X ι) :
    ProPGrothendieck.MarkedSurfaceGroups.ActsAsOnCurve p (localAction X ι) (localConstants X ι) Set.univ {p} {{1}} := by
  obtain ⟨a, b, hab⟩ := hX.generators
  obtain ⟨μ, ⟨-, hμ⟩, cyclotomic⟩ := hX.cyclotomic a b hab
  have weights : ProPGrothendieck.SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (localAction X ι ·) (localConstants X ι) Set.univ :=
    hX.weights ι (localGroup X ι) (localAction X ι) rfl fun _ _ => rfl
  have isOpen : IsOpen ((localConstants X ι).range : Set (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p)) :=
    ((isOpen_decomposition ι).isOpenMap_subtype_val.comp (isOpenMap_localProj X ι)).isOpen_range
  have inner (e) (he : localConstants X ι e = 1) : ∃ x, localAction X ι e = MulAut.conj x := by
    obtain ⟨x, rfl⟩ := (ker_localProj X ι).le (show localProj X ι e = 1 from Subtype.ext he)
    exact ⟨x, MulAut.conjNormal_val⟩
  let Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := X.Δ, g, a, b, odd := hX.odd, pro := hX.surface.1, sf := hab }
  let Z : ProPGrothendieck.SurfaceActionWeightCriterion.Ac Y :=
    { E := localGroup X ι, j := localGeometric X ι, κ := localAction X ι, pr := localConstants X ι
      con := ⟨continuous_localGeometric X ι, localGeometric_injective X ι, continuous_localConstants X ι⟩
      inn e x := ⟨localGeometric_localAction X ι e x, rfl⟩ }
  have weightOne : ProPGrothendieck.MarkedSurfaceGroups.W1 p (localAction X ι) (localConstants X ι) Set.univ := by
    have hZ : Z.Lo ⊤ := ⟨isClosed_univ, le_top, by rwa [← MonoidHom.range_eq_map], fun e _ => inner e⟩
    obtain ⟨R, hR⟩ := (eventually_localGroup X ι).1 <|
      ((X.continuous.comp (continuous_localInclusion X ι)).tendsto' 1 1 X.proj.map_one).eventually cyclotomic
    refine (ProPGrothendieck.MarkedSurfaceGroups.h1_holds p Y Z ⊤ hZ (ProPGrothendieck.MarkedSurfaceGroups.closed_weights_of_weights weights)).1.2
      ⟨R.comap _ (continuous_localInclusion X ι), fun e _ he => (ProPGrothendieck.SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m hl hm => ?_⟩
    exact (hμ e.1.1 (localAction X ι e) (fun _ => rfl) l m hl hm).trans <|
      congrArg (fun u : ℤ_[p]ˣ => u * ProPGrothendieck.om p a b l m) ((hR e he).trans (cyclotomicCharacter_eq_local ι e.2))
  exact ProPGrothendieck.MarkedSurfaceGroups.l0_of ProPGrothendieck.MarkedSurfaceGroups.h1_holds p X.Δ (localGroup X ι) (localGeometric X ι) _ _ hX.odd
    (continuous_localGeometric X ι) (localGeometric_injective X ι) (continuous_localConstants X ι) isOpen rfl
    (localGeometric_localAction X ι) inner g a b (fun U ho _ => hX.surface.1 ⟨U, ho⟩) hab weights weightOne
    fun _ hy h => hι (hasNode_of_finite_orbit hy.1 h)

theorem nonempty_model (hX : Weights.Frame p g X) (hι : ¬HasNode X ι) (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] L] [Algebra K L] (hK : ∀ x, ι (algebraMap K _ x) = algebraMap K L x)
    (hL : decomposition ι = L.fixingSubgroup) : Nonempty (ProModel p X L) := by
  have : ProPGrothendieck.MeasureValuedCocycles.Pf (localGroup X ι) := {}
  obtain ⟨φ, hφ⟩ : ∃ φ : decomposition ι ≃* Gal(PadicAlgCl p/L), ∀ σ : decomposition ι, ⇑σ.1 = φ σ :=
    ⟨(MulEquiv.subgroupCongr hL).trans L.fixingSubgroupEquiv, fun _ => rfl⟩
  let π := (φ : decomposition ι →* Gal(PadicAlgCl p/L)).comp (localProj X ι)
  have hπ (e) : ⇑(localConstants X ι e) = π e := hφ _
  have hs : Function.Surjective π := φ.surjective.comp (localProj_surjective X ι)
  have hc : Continuous π := continuous_krullTopology_of_eventually_fixed π fun x =>
    (((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).preimage (continuous_localConstants X ι)).eventually_mem
      (x := 1) rfl).mono fun e he => (congrFun (hπ e) x).symm.trans he
  have exact : ProPGrothendieck.TowerLevels₃.IsGaloisExtensionBy (localGeometric X ι) π (localAction X ι) :=
    ⟨continuous_localGeometric X ι, localGeometric_injective X ι, hc, π.range_eq_top.2 hs ▸ isOpen_univ,
      (MonoidHom.ker_mulEquiv_comp _ φ).trans (ker_localProj X ι), localGeometric_localAction X ι⟩
  exact nonempty_proModel ι hK (j := localGeometric X ι) (π := π) (localInclusion X ι)
    (continuous_localInclusion X ι) (fun _ => rfl) (fun e y => (e.2 y).trans (congrFun (hπ e) _)) <|
    curve_descends hX.odd ⟨L, _, inferInstance, fg_of_noetherian _, ⟨.id _⟩⟩ exact hs
      (continuous_localConstants X ι) hπ (potentially_curve hX hι)

theorem modelOfNoNode (framed : Weights.WeilIsFramed p) : ModelOfNoNode p := by
  intro g K _ _ X ι hX hι
  obtain ⟨L, _, hK, hL⟩ := exists_completion (ι.comp (algebraMap K _))
  let algebra := ((ι.comp (algebraMap K _)).codRestrict L hK).toAlgebra
  exact ⟨L, algebra, ‹_›, fun _ => rfl, nonempty_model (framed g K X hX) hι L (fun _ => rfl) hL⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth

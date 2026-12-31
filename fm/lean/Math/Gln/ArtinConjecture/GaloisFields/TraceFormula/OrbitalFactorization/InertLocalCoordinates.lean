import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorization.InertAntifixedAdeles
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOrbitCoordinates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace

variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (N r : ℕ)

abbrev Lc : Type := (QL.InertMiddleCoordinates N r → (g.Qi v h).y.K) × (QL.OffBlockIndex N r → (g.Qi v h).x.K)

def iL : Lc g v h N r →+ KernelCoordinateDomain g N r :=
  AddMonoidHom.prodMap (AddMonoidHom.compLeft (tH g v h) _) (AddMonoidHom.compLeft (sgH (g.Qi v h).w) _)

def pw : KernelCoordinateDomain g N r →+ (QL.InertMiddleCoordinates N r → (g.Qi v h).x.K) × (QL.OffBlockIndex N r → (g.Qi v h).x.K) :=
  AddMonoidHom.prodMap (AddMonoidHom.compLeft ((adeleComponentAddHom (g.Qi v h).w).comp (AntiInvariantAdeles g.c).subtype) _)
    (AddMonoidHom.compLeft (adeleComponentAddHom (g.Qi v h).w) _)

theorem inertProjection_eq_localProjection (b : KernelCoordinateDomain g N r) : prI g v h b = pw g v h N r b := rfl

theorem continuous_inertLocalProjection : Continuous (pw g v h N r) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun p => (continuous_evalFinitePlace _).comp (continuous_subtype_val.comp ((continuous_apply p).comp continuous_fst))
  · exact continuous_pi fun p => (continuous_evalFinitePlace _).comp ((continuous_apply p).comp continuous_snd)

theorem continuous_inertLocalInclusion : Continuous (iL g v h N r) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun p => (cont_tH g v h).comp ((continuous_apply p).comp continuous_fst)
  · exact continuous_pi fun p => (continuous_singleAdeleHom _).comp ((continuous_apply p).comp continuous_snd)

theorem pw_apply_iL (z : Lc g v h N r) : pw g v h N r (iL g v h N r z) = (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (z.1 p), z.2) := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · exact singleAdeleHom_snd_same _ _
  · exact singleAdeleHom_snd_same _ _

def X0 : AddSubgroup (KernelCoordinateDomain g N r) := (pw g v h N r).ker

theorem isClosed_vanishingAtInertPlace : IsClosed ((X0 g v h N r : AddSubgroup (KernelCoordinateDomain g N r)) : Set (KernelCoordinateDomain g N r)) :=
  isClosed_singleton.preimage (continuous_inertLocalProjection g v h N r)

instance lcX0 : LocallyCompactSpace (X0 g v h N r) :=
  (isClosed_vanishingAtInertPlace g v h N r).isClosedEmbedding_subtypeVal.locallyCompactSpace
instance scX0 : SecondCountableTopology (X0 g v h N r) :=
  inferInstanceAs (SecondCountableTopology ((X0 g v h N r : AddSubgroup (KernelCoordinateDomain g N r)) : Set (KernelCoordinateDomain g N r)))

def Phi : Lc g v h N r × X0 g v h N r →+ KernelCoordinateDomain g N r := (iL g v h N r).coprod (X0 g v h N r).subtype

theorem Phi_apply (q : Lc g v h N r × X0 g v h N r) : Phi g v h N r q = iL g v h N r q.1 + (q.2 : KernelCoordinateDomain g N r) := rfl

theorem cont_Phi : Continuous (Phi g v h N r) :=
  ((continuous_inertLocalInclusion g v h N r).comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

theorem pw_apply_Phi (q : Lc g v h N r × X0 g v h N r) :
    pw g v h N r (Phi g v h N r q) = (fun p => (g.Qi v h).δv * (g.Qi v h).e.f (q.1.1 p), q.1.2) := by
  rw [Phi_apply, map_add, pw_apply_iL, (AddMonoidHom.mem_ker).1 q.2.2, add_zero]

theorem inj_Phi : Function.Injective (Phi g v h N r) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h1 := pw_apply_Phi g v h N r q
  rw [hq, map_zero] at h1
  have hz : q.1 = 0 := by
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · have := congrFun (congrArg Prod.fst h1) p
      simp only [Prod.fst_zero, Pi.zero_apply] at this
      have h2 : (g.Qi v h).e.f (q.1.1 p) = 0 := (mul_eq_zero.1 this.symm).resolve_left (δv_ne g v h)
      exact (map_eq_zero_iff _ (g.Qi v h).e.f.injective).1 h2
    · have := congrFun (congrArg Prod.snd h1) p
      exact this.symm
  have hx : (q.2 : KernelCoordinateDomain g N r) = 0 := by
    rw [Phi_apply, hz, map_zero, zero_add] at hq; exact hq
  exact Prod.ext hz (Subtype.ext hx)

theorem surj_Phi : Function.Surjective (Phi g v h N r) := by
  intro b
  choose y hy using fun p => am_w g v h (b.1 p)
  let z : Lc g v h N r := (y, fun p => (b.2 p).2 (g.Qi v h).w)
  have hm : b - iL g v h N r z ∈ X0 g v h N r := by
    show pw g v h N r (b - iL g v h N r z) = 0
    rw [map_sub, pw_apply_iL, sub_eq_zero]
    exact Prod.ext (funext fun p => (hy p).symm) rfl
  refine ⟨(z, ⟨_, hm⟩), ?_⟩
  rw [Phi_apply]; exact add_sub_cancel _ _

end ArtinGaloisProofs.InertOrbitCoordinates

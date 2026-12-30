import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.Integrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.KirillovVectors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertLocalGlobalComparison
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

variable {k : Fld} [NumberField k] [IsCMField k]

theorem idx_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (i : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) :
    i = ⟨_, inert_place_mem_placesAbove g v h⟩ := by
  obtain ⟨i, hi⟩ := i
  have e : i = (g.Qi v h).w := by simpa [ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄, h] using hi
  subst e
  rfl

def E (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ) :
    (g.Qi v h).x.G r ≃ₜ* GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r where
  toFun a := inertPlacePoint g v h a
  invFun y := y ⟨_, inert_place_mem_placesAbove g v h⟩
  left_inv a := by simp [inertPlacePoint]
  right_inv y := by
    funext i
    obtain rfl := idx_eq g v h i
    simp [inertPlacePoint]
  map_mul' a b := by simp [inertPlacePoint, Pi.mulSingle_mul]
  continuous_toFun := by
    unfold inertPlacePoint
    refine continuous_pi fun i => ?_
    obtain rfl := idx_eq g v h i
    simp only [Pi.mulSingle_eq_same]
    exact continuous_id
  continuous_invFun := continuous_apply _

theorem E_apply (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ) (a : (g.Qi v h).x.G r) :
    E g v h r a = inertPlacePoint g v h a := rfl

theorem E_at (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ) (a : (g.Qi v h).x.G r) :
    (E g v h r a) ⟨_, inert_place_mem_placesAbove g v h⟩ = a := by
  simp [E_apply, inertPlacePoint]

instance bGT (T : Finset (RamanujanSelberg.Pl k)) (n : ℕ) : BorelSpace (GT T n) := ⟨rfl⟩

theorem q_eq (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) :
    (RamanujanSelberg.q v.1 : ℝ) = ((g.Qi v h).x.q : ℝ) := by
  rw [← (g.hi v h).1]
  rfl

theorem haar_r (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) (r : ℕ)
    (μ₀ : Measure ((g.Qi v h).x.G r)) [μ₀.IsHaarMeasure] :
    (Measure.map (E g v h r) μ₀).IsMulRightInvariant := by
  have : μ₀.IsMulRightInvariant := SymplecticTransfer.haar_right_GL (F := k) (v := (g.Qi v h).w) μ₀
  have hm : Measurable (E g v h r) := (E g v h r).continuous.measurable
  constructor
  intro y
  rw [Measure.map_map (measurable_mul_const y) hm]
  have e : (fun z => z * y) ∘ (E g v h r) = (E g v h r) ∘ (fun a => a * (E g v h r).symm y) := by
    funext a; simp
  rw [e, ← Measure.map_map hm (measurable_mul_const _),
    map_mul_right_eq_self μ₀]

theorem lc_of_inv {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] (F : G → ℂ) (U : Subgroup G)
    (hU : IsOpen (U : Set G)) (hF : ∀ a p, p ∈ U → F (a * p) = F a) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_exists_open F).2 fun a => ⟨(fun b => a * b) '' U, ?_, ⟨1, U.one_mem, mul_one a⟩, ?_⟩
  · exact isOpenMap_mul_left a _ hU
  · rintro _ ⟨p, hp, rfl⟩
    exact hF a p hp

end ArtinGaloisProofs.InertLocalGlobalComparison

import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.AdicContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem hiIn_iwasawa (x : GL (Fin N) K) : algebraMap Λ (Iwasawa Λ G) (P.hiIn Λ x) = P.hiIn (Iwasawa Λ G) x :=
  map_evalAtWeight (IsScalarTower.toAlgHom (NormalClosureIntegers K)[X] Λ (Iwasawa Λ G)) (Overconvergence.near_hi P x)

theorem coef_support {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] {φ : GL (Fin N) K → R} (hφ : P.IsCoef φ) :
    φ.support ⊆ Vec.cpt K N :=
  ContAux.support_cpt hφ

theorem coef_isCont {φ : GL (Fin N) K → Iwasawa Λ G} (hφ : P.IsCoef φ) :
    IsCont (E.𝕀 Λ) (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ φ) :=
  MeasureScalarRules.cont_map (ContAux.coef_cont (E.natCast_mem_I Λ) hφ) _ fun _ m => Ideal.mem_map_of_mem _ m

theorem near_isCont (h : ℕ) : IsCont (E.𝕀 Λ) (algebraMap (Iwasawa Λ G) (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn (Iwasawa Λ G))) :=
  MeasureScalarRules.cont_map (ContAux.near_cont F h (E.natCast_mem_I Λ)) _ fun _ m => Ideal.mem_map_of_mem _ m

variable (F S) in
theorem exists_unit_hi (s' : Bool) : ∃ γ, IsUnit (mu F s' S Λ (algebraMap Λ (E.𝔸 Λ) ∘ P.hiIn Λ) γ) :=
  mu_unit (x := 1) (ContAux.coef_cont (ContAux.natCast_mem Λ) Par.isCoef_hi) (ContAux.support_cpt Par.isCoef_hi)
    (by rw [Par.hiIn_one]; exact isUnit_one)

variable (F S) in
theorem exists_unit_near (s' : Bool) (h : ℕ) : ∃ β, IsUnit (mu F s' S Λ (algebraMap Λ (E.𝔸 Λ) ∘ (nearCen N F h).indicator (P.hiIn Λ)) β) :=
  mu_unit (x := 1) (ContAux.near_cont F h (ContAux.natCast_mem Λ)) (ContAux.near_support F h _)
    (by rw [Set.indicator_of_mem (show (1 : GL (Fin N) K) ∈ nearCen N F h from ⟨1, by rw [map_one, one_mul]; exact one_mem _⟩), Par.hiIn_one]; exact isUnit_one)

end ArtinAllFieldsProofs.AnalyticCoefficientValues

import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Defs
import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

structure UniformInfinitePlaces (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] where
  E : EE k ≃+* (ι → 𝕜)
  cont : Continuous E
  conti : Continuous E.symm
  psi : ∀ x, RankinSelbergDefinitions.psi (infiniteInclusion x) = ∏ i, ek (E x i)
  nrm : ∀ x, mixedEmbedding.norm x = ∏ i, md (E x i)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def UniformInfinitePlaces.s (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : 𝕜 →ₙ+* EE k where
  toFun x := A.E.symm (Pi.single i x)
  map_zero' := by simp
  map_add' x y := by rw [Pi.single_add, map_add]
  map_mul' x y := by rw [Pi.single_mul, map_mul]
def UniformInfinitePlaces.infinitePlaceEmbedding₃ (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : GL (Fin n) 𝕜 →* GL (Fin n) (EE k) := emb (A.s i)
def jA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : GL (Fin n) 𝕜 →* G k n := jE.comp (A.infinitePlaceEmbedding₃ i)
def UniformInfinitePlaces.gI (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : GL (Fin n) (EE k) →* GL (Fin n) 𝕜 := GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom)
def gA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : G k n →* GL (Fin n) 𝕜 := (A.gI i).comp glInfiniteComponent

def IsClosedInvariantFormSpace (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) : Prop := IsClosed (𝒰 : Set (AdelicBoundedContinuous k f.n)) ∧
  ∀ v ∈ 𝒰, (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v ∧ Continuous (fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v) ∧ ∀ x, RightTranslationOperator₂ (jE x) v ∈ 𝒰
def archVectorFieldWord (A : UniformInfinitePlaces k 𝕜 ι) (w : List (ι × Fin n × Fin n × Bool)) (v : G k n → ℂ) : G k n → ℂ :=
  w.foldr (fun p => lie (jA A p.1) (single p.2.1 p.2.2.1 (if p.2.2.2 then RCLike.I else 1))) v
def IsSmoothAtInfinity₄ (A : UniformInfinitePlaces k 𝕜 ι) (v : G k n → ℂ) : Prop := ∀ w, Continuous (archVectorFieldWord A w v) ∧ (∃ C, ∀ g, ‖archVectorFieldWord A w v g‖ ≤ C) ∧ ∀ i, SmoothAt (jA A i) (archVectorFieldWord A w v)
def HasAntiholomorphicInfinitesimalCharacter {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (v : H → ℂ) (l : Multiset ℂ) : Prop := InfAt j (fun g => conj (v g)) (l.map conj)

section
variable [MeasurableSpace 𝕜] [AdeleTopologyProperties k] (μ : Measure 𝕜)
def HasPrincipalSeriesWhittakerModel (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ) (L : ι → List CharacterEntry) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop := ∃ κ : G k n → ℂ, (∃ y, glInfiniteComponent y = 1 ∧ κ y ≠ 0) ∧
  ∀ f : ι → GL (Fin n) 𝕜 → ℂ, (∀ i, f i ∈ NormalisedPrincipalSeries (L i)) → ∃ v ∈ 𝒰, IsSmoothVector₃ v ∧ IsSmoothAtInfinity₄ A v ∧ ∀ y x, glInfiniteComponent y = 1 →
    co (c : k) 0 v (y * jE x) = κ y * ∏ i, Wf μ (c : 𝕜) (L i) (f i) (A.gI i x)
def IsArchimedeanParameterList (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (L : ι → List CharacterEntry) : Prop := (∀ i, (L i).length = f.n) ∧ ∀ v : G k f.n → ℂ, InCuspidalClass f v → ∀ i, GG μ (jA A i) (L i) v ∧
  (IsSmoothAtInfinity₄ A v → InfAt (jA A i) v ((L i : Multiset CharacterEntry).map (rA 𝕜)) ∧ HasAntiholomorphicInfinitesimalCharacter (jA A i) v ((L i : Multiset CharacterEntry).map (rB 𝕜)))
end

end GeneralLinearForms.ArchimedeanParameters

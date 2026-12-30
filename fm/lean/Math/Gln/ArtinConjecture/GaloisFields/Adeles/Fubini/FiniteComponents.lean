import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.AdelicFubini
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField MeasureTheory IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicFubiniFiniteComponents
variable {K : Type} [Field K] [NumberField K]

instance scInf : SecondCountableTopology (InfiniteAdeleRing K) :=
  have (w : InfinitePlace K) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace K, w.Completion))

theorem int_compact (w : RamanujanSelberg.Pl K) : IsCompact {x : w.adicCompletion K | Valued.v x ≤ 1} := by
  have e : {x : w.adicCompletion K | Valued.v x ≤ 1} = {x | ‖x‖ ≤ 1} := Set.ext fun x => SymplecticTransfer.mem_int_iff x
  rw [e]; exact SymplecticTransfer.isCompact_int w

theorem int_open (w : RamanujanSelberg.Pl K) : IsOpen {x : w.adicCompletion K | Valued.v x ≤ 1} :=
  Valued.isOpen_valuationSubring (w.adicCompletion K)

theorem int_closed (w : RamanujanSelberg.Pl K) : IsClosed {x : w.adicCompletion K | Valued.v x ≤ 1} :=
  (int_compact w).isClosed

theorem isOpen_isCompact_integral_finiteAdeles : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, Valued.v (x v) ≤ 1} ∧
    IsCompact {x : FiniteAdeleRing (𝓞 K) K | ∀ v, Valued.v (x v) ≤ 1} := by
  constructor
  · exact RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) fun v => Valued.isOpen_valuationSubring _
  · have (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      isCompact_iff_compactSpace.1 (int_compact v)
    have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (𝓕 := cofinite)).continuous
    rw [RestrictedProduct.range_structureMap] at h
    exact h

theorem isOpen_finiteAdeles_integral_outside (T : Finset (RamanujanSelberg.Pl K)) : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v ∉ T, Valued.v (x v) ≤ 1} :=
  RestrictedProduct.isOpen_forall_imp_mem (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (p := fun v => v ∉ T)
      fun _ => Valued.isOpen_valuationSubring _

theorem continuous_finiteAdele_eval (v : HeightOneSpectrum (𝓞 K)) : Continuous fun x : FiniteAdeleRing (𝓞 K) K => x v :=
  RestrictedProduct.continuous_eval v

def finOf (T : Finset (RamanujanSelberg.Pl K)) (y : ∀ w : T, w.1.adicCompletion K) : FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mk (fun w => if h : w ∈ T then y ⟨w, h⟩ else 0) (by
    refine (T.finite_toSet.eventually_cofinite_notMem).mono fun w hw => ?_
    simp only [dif_neg (show w ∉ T from hw)]
    exact zero_mem _)

theorem finOf_apply (T : Finset (RamanujanSelberg.Pl K)) (y : ∀ w : T, w.1.adicCompletion K) (w : T) :
    finOf T y w.1 = y w := by
  show (if h : w.1 ∈ T then y ⟨w.1, h⟩ else 0) = y w
  rw [dif_pos w.2]

theorem finOf_int (T : Finset (RamanujanSelberg.Pl K)) (y : ∀ w : T, w.1.adicCompletion K) (w : RamanujanSelberg.Pl K) (hw : w ∉ T) :
    Valued.v (finOf T y w) ≤ 1 := by
  show Valued.v (if h : w ∈ T then y ⟨w, h⟩ else (0 : w.adicCompletion K)) ≤ 1
  rw [dif_neg hw]; simp

end ArtinGaloisProofs.AdelicFubiniFiniteComponents

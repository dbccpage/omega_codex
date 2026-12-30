import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.JointEigenspace
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.ReciprocityEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

abbrev TT (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] : Finset (HeightOneSpectrum (𝓞 K)) := PlacesOverHom (algebraMap ℚ K) (ratPlaceAt p)

lemma mem_placesAboveP_iff {v : HeightOneSpectrum (𝓞 K)} : v ∈ TT p K ↔ (p : 𝓞 K) ∈ v.asIdeal := PhiModuleTheory.LocalDegreeSum.mem_T

abbrev F0 (p : ℕ) [Fact p.Prime] : Type := FinitePlaceCompletion (ratPlaceAt p)

instance algW (w : TT p K) : Algebra (F0 p) (FinitePlaceCompletion w.1) := (completionExtensionHom (mem_placesAboveP_iff.1 w.2)).toAlgebra

instance csW (w : TT p K) : ContinuousSMul (F0 p) (FinitePlaceCompletion w.1) :=
  ⟨by simp only [Algebra.smul_def]; exact ((completionExtensionHom_extends (mem_placesAboveP_iff.1 w.2)).1.comp continuous_fst).mul continuous_snd⟩

abbrev CompletionsAboveP (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] : Type := ∀ w : TT p K, FinitePlaceCompletion w.1

def io : K →+* CompletionsAboveP p K := RingHom.pi fun w => algebraMap K (FinitePlaceCompletion w.1)
lemma diagonalEmbedding_apply₂ (x : K) (w : TT p K) : io (p := p) x w = algebraMap K (FinitePlaceCompletion w.1) x := rfl

def mvT {a : G} {s : K ≃+* K} (ha : Acts a s) : TT p K ≃ TT p K :=
  Equiv.ofBijective (fun v => ⟨mv a v.1, mem_placesAboveP_iff.2 (mv_mem ha (mem_placesAboveP_iff.1 v.2))⟩)
    (Finite.injective_iff_bijective.1 fun v₁ v₂ h => Subtype.ext (mv_inj ha (congrArg Subtype.val h)))
lemma coe_movePlaceAboveP {a : G} {s : K ≃+* K} (ha : Acts a s) (v : TT p K) : (mvT ha v).1 = mv a v.1 := rfl

lemma completionTransport_algebraMap {a : G} {s : K ≃+* K} (ha : Acts a s) (v : TT p K) (c : F0 p) :
    tr ha v.1 (algebraMap (F0 p) (FinitePlaceCompletion v.1) c) = algebraMap (F0 p) (FinitePlaceCompletion (mvT ha v).1) c := by
  have h1 := Ex.comp (tr_ex ha v.1) (completionExtensionHom_extends (mem_placesAboveP_iff.1 v.2))
  have e : s.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K := RingHom.ext_rat _ _
  rw [e] at h1
  exact congrArg (fun f : F0 p →+* FinitePlaceCompletion (mv a v.1) => f c) (Ex.uniq h1 (completionExtensionHom_extends (mem_placesAboveP_iff.1 (mvT ha v).2)))

def trT {a : G} {s : K ≃+* K} (ha : Acts a s) (v : TT p K) : FinitePlaceCompletion v.1 ≃+* FinitePlaceCompletion (mvT ha v).1 := tr ha v.1

lemma completionTransportAboveP_algebraMap {a : G} {s : K ≃+* K} (ha : Acts a s) (v : TT p K) (c : F0 p) :
    trT ha v (algebraMap (F0 p) (FinitePlaceCompletion v.1) c) = algebraMap (F0 p) (FinitePlaceCompletion (mvT ha v).1) c := completionTransport_algebraMap ha v c

lemma single_smul_dep (i : TT p K) (c : F0 p) (x : FinitePlaceCompletion i.1) :
    (Pi.single i (c • x) : CompletionsAboveP p K) = c • (Pi.single i x : CompletionsAboveP p K) := by
  funext w
  by_cases h : w = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

def CompletionsTransport {a : G} {s : K ≃+* K} (ha : Acts a s) : CompletionsAboveP p K →ₗ[F0 p] CompletionsAboveP p K where
  toFun y := ∑ v, (Pi.single (mvT ha v) (trT ha v (y v)) : CompletionsAboveP p K)
  map_add' y z := by simp only [Pi.add_apply, map_add, Pi.single_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← single_smul_dep]
    congr 1
    rw [Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul, completionTransportAboveP_algebraMap]

lemma completionsAction_eq_of_forall {a : G} {s : K ≃+* K} (ha : Acts a s) (y z : CompletionsAboveP p K) (h : ∀ v, trT ha v (y v) = z (mvT ha v)) :
    CompletionsTransport ha y = z := by
  show ∑ v, (Pi.single (mvT ha v) (trT ha v (y v)) : CompletionsAboveP p K) = z
  simp_rw [h]
  rw [Equiv.sum_comp (mvT ha) (fun w => Pi.single w (z w))]
  exact Finset.univ_sum_single z

lemma SS_apply_io {a : G} {s : K ≃+* K} (ha : Acts a s) (x : K) : CompletionsTransport ha (io (p := p) x) = io (s x) :=
  completionsAction_eq_of_forall ha _ _ fun v => tr_alg ha v.1 x

lemma SS_pi_single {a : G} {s : K ≃+* K} (ha : Acts a s) (v : TT p K) (y : FinitePlaceCompletion v.1) :
    CompletionsTransport ha (Pi.single v y : CompletionsAboveP p K) = (Pi.single (mvT ha v) (trT ha v y) : CompletionsAboveP p K) := by
  show ∑ u, (Pi.single (mvT ha u) (trT ha u ((Pi.single v y : CompletionsAboveP p K) u)) : CompletionsAboveP p K) = _
  rw [Finset.sum_eq_single v (fun u _ hu => by rw [Pi.single_eq_of_ne hu, map_zero, Pi.single_zero])
    (fun h => absurd (Finset.mem_univ v) h), Pi.single_eq_same]

end ArtinGaloisProofs.PadicHomomorphismExistence

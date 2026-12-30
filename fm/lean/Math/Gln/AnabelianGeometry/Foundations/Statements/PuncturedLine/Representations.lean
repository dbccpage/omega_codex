import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.KummerFamily
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FourRamifiedPoints

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def traceSqDivDet₂ {K E : Type} [Field K] [Field E] {H : Subgroup (HE.GK K)}
    (W : H →* Matrix.GeneralLinearGroup (Fin 2) E) (g : H) : E :=
  (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) ^ 2 / Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)

def IsUnramifiedOutsideCongruenceRep (l : ℕ) [Fact l.Prime] {K E : Type} [Field K] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (S : Set (ValuationSubring K)) {H : Subgroup (HE.GK K)}
    (W : H →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g : H => (W g : Matrix (Fin 2) (Fin 2) E) i j) ∧
  (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w ∉ S → ∀ g : H,
      HE.InertAt (g : HE.GK K) w → W g = 1) ∧
  ∀ g i j, FunctionFieldLFunctionRoots.InPowMulIntegralClosure l 4 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

def RepAtU : RepresentationClauseType :=
  fun p l K _ S n bU => ∀ hl : l.Prime, haveI : Fact l.Prime := ⟨hl⟩;
  ∀ ι : (HR.kF (K := K) p)ˣ →* (FunctionFieldLFunctionRoots.EllAdicAlgClosure l)ˣ, Function.Injective ι →
  ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ A B : ℕ, 0 < A → A < l ^ b → 0 < B → B < l ^ b →
  ∃ H : Subgroup (HE.GK K), H.Normal ∧ IsOpen (H : Set (HE.GK K)) ∧
    H ≤ (HE.adjRoots (K := K) l b).fixingSubgroup ∧
    (∃ k : ℕ, H.relIndex (HE.adjRoots (K := K) l b).fixingSubgroup = l ^ k) ∧
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E) (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l)
    (W : H →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOutsideCongruenceRep l S W ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, ∀ d : ℕ, HE.DegIs p u d → ∀ D : ℕ, d ∣ D → l ^ b ∣ p ^ D - 1 →
  ∀ g : H, HE.Fr p (g : HE.GK K) u D →
  ∀ (F : Subfield (HR.kF (K := K) p)) [Fintype F], (∀ y, y ∈ F ↔ y ^ (p ^ D) = y) →
  ∀ ω : MulChar F (FunctionFieldLFunctionRoots.EllAdicAlgClosure l),
    (∀ (y : F) (hy : (y : HR.kF (K := K) p) ≠ 0), ω y = ((ι (Units.mk0 _ hy) : (FunctionFieldLFunctionRoots.EllAdicAlgClosure l)ˣ) : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) →
  ∀ t : F, (t : HR.kF (K := K) p) = GenusZeroPrimeToP.xOf (bU u) x →
    j (traceSqDivDet₂ W g) * (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) ^ D =
      characterPowerProductSum ω (A * ((p ^ D - 1) / l ^ b)) (B * ((p ^ D - 1) / l ^ b)) t *
      characterPowerProductSum ω (p ^ D - 1 - A * ((p ^ D - 1) / l ^ b)) (p ^ D - 1 - B * ((p ^ D - 1) / l ^ b)) t

end PuncturedLineFrobeniusOrbits
end G
end PadicSections

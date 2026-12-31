import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.FixedField
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.NormBounds

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

def CongruenceSubgroupPowIndex : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K],
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (L' : IntermediateField K (HE.Cl K)) (c : ℕ),
  ∃ N : Subgroup (HE.Cl K ≃ₐ[L'] HE.Cl K), N.Normal ∧
    (∃ T : Set (HE.Cl K), T.Finite ∧ ∀ g : HE.Cl K ≃ₐ[L'] HE.Cl K, (∀ t ∈ T, g t = t) → g ∈ N) ∧
    Finite ((HE.Cl K ≃ₐ[L'] HE.Cl K) ⧸ N) ∧
    (∃ a : ℕ, Nat.card ((HE.Cl K ≃ₐ[L'] HE.Cl K) ⧸ N) = l ^ a) ∧
    (∀ g : HE.Cl K ≃ₐ[L'] HE.Cl K, normalizedRepMatrix j W s (AlgEquiv.restrictScalars K g) = 1 → g ∈ N) ∧
    ∀ g ∈ N, ∀ i k, ‖(normalizedRepMatrix j W s (AlgEquiv.restrictScalars K g) - 1) i k‖ ≤
      ‖(l : EllAdicAlgClosure l)‖ ^ (c + 2)

def InertiaLiftsToClosure : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) →
  ∀ (F : IntermediateField L' (HE.Cl K)), FiniteDimensional L' F → IsGalois L' F →
  ∀ W : ValuationSubring F, W ≠ ⊤ → ∀ τ ∈ galoisInertiaSet L' F W,
  ∃ (g : HE.Cl K ≃ₐ[L'] HE.Cl K) (s : ValuationSubring (HE.Cl K)),
    s.comap (algebraMap F (HE.Cl K)) = W ∧ HE.InertAt (AlgEquiv.restrictScalars K g) s ∧
    ∀ y : F, g (y : HE.Cl K) = ((τ y : F) : HE.Cl K)

def NormalizedRepTrivialOnInertia : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K],
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ g, HE.InertAt g w → normalizedRepMatrix j W s g = 1

theorem eq_zero_of_forall_norm_le_norm_prime_pow {l : ℕ} [Fact l.Prime] (x : EllAdicAlgClosure l) (hx : ∀ c : ℕ, ‖x‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ (c + 2)) :
    x = 0 := by
  by_contra h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hpos (ellAdicAlgClosure_norm_prime_lt_one l)
  have := hx c
  have h2 : ‖(l : EllAdicAlgClosure l)‖ ^ (c + 2) ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c :=
    pow_le_pow_of_le_one (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l).le (by omega)
  linarith

end G
end PadicSections

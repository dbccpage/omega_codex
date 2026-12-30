import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.SemidirectProduct
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.LeftTranslation
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.DenseGenerators

noncomputable section

namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

section Quot

variable {D : Type} [Group D]

lemma map_eq_of_stable (α : D ≃* D) (U : Subgroup D) (hS : Stable α U) :
    U.map α.toMonoidHom = U := by
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact (hS u).1 hu
  · intro hy; exact ⟨α.symm y, (hS _).2 (by simpa using hy), by simp⟩

def qAut (α : D ≃* D) (U : Subgroup D) [U.Normal] (hS : Stable α U) : D ⧸ U ≃* D ⧸ U :=
  QuotientGroup.congr U U α (map_eq_of_stable α U hS)

@[simp] lemma qAut_mk (α : D ≃* D) (U : Subgroup D) [U.Normal] (hS : Stable α U) (g : D) :
    qAut α U hS (g : D ⧸ U) = ((α g : D) : D ⧸ U) := rfl

def quotientTranslationRep (R : Type) [CommRing R] (U : Subgroup D) [U.Normal] (d : ℕ) :
    Representation R D ((D ⧸ U) × Fin d → R) :=
  (leftTranslationProdRep R (D ⧸ U) (Fin d)).comp (QuotientGroup.mk' U)

@[simp] lemma quotientTranslationRep_apply (R : Type) [CommRing R] (U : Subgroup D) [U.Normal] (d : ℕ) (g : D)
    (p : (D ⧸ U) × Fin d → R) (c : (D ⧸ U) × Fin d) :
    quotientTranslationRep R U d g p c = p ((g : D ⧸ U)⁻¹ * c.1, c.2) := rfl

open Classical in
def IsUniversalCocycle (l : ℕ) [Fact l.Prime] [TopologicalSpace D] (U : Subgroup D) [U.Normal] {d : ℕ}
    (x : Fin d → D) (Dc : D → ((D ⧸ U) × Fin d → ℤ_[l])) : Prop :=
  (∀ g h, Dc (g * h) = Dc g + quotientTranslationRep ℤ_[l] U d g (Dc h)) ∧
  (∀ i, Dc (x i) = Pi.single ((1 : D ⧸ U), i) 1) ∧
  ∀ m : ℕ, ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, ∀ c, PadicInt.toZModPow m (Dc v c) = 0

def generatorBoundaryMap (l : ℕ) [Fact l.Prime] (U : Subgroup D) [U.Normal] {d : ℕ} (x : Fin d → D) :
    ((D ⧸ U) × Fin d → ℤ_[l]) →ₗ[ℤ_[l]] (D ⧸ U → ℤ_[l]) :=
  epsP (fun i => (x i : D ⧸ U))

def aug (R Q : Type) [CommRing R] [Fintype Q] : (Q → R) →ₗ[R] R where
  toFun f := ∑ q, f q
  map_add' f f' := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

def rhoBar {k M : Type} [CommRing k] [AddCommGroup M] [Module k M] (ρ : Representation k D M)
    (U : Subgroup D) [U.Normal] (h : ∀ u ∈ U, ρ u = 1) : Representation k (D ⧸ U) M :=
  QuotientGroup.lift U ρ (fun u hu => h u hu)

@[simp] lemma rhoBar_mk {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : Representation k D M) (U : Subgroup D) [U.Normal] (h : ∀ u ∈ U, ρ u = 1) (g : D) :
    rhoBar ρ U h (g : D ⧸ U) = ρ g := rfl

lemma semi_rhoBar {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : Representation k D M) (U : Subgroup D) [U.Normal] (h : ∀ u ∈ U, ρ u = 1)
    (α : D ≃* D) (hS : Stable α U) (Φ : M ≃ₗ[k] M) (hΦ : ∀ g v, Φ (ρ g v) = ρ (α g) (Φ v)) :
    Semi (qAut α U hS) (rhoBar ρ U h) Φ := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g => ext v; simp [hΦ]

end Quot

section FinG

variable {R Q : Type} [CommRing R] [Group Q]

lemma semilinear_leftTranslation (a : Q ≃* Q) : Semi a (lt1 R Q) (trA a) := by
  intro q; ext f c; simp

def permRep (R : Type) [CommRing R] (a : Q ≃* Q) : Representation R (SG Q a) (Q → R) :=
  mkRep a (lt1 R Q) (trA a) (semilinear_leftTranslation a)

end FinG


section Stmts

open Classical

def twistedClassLift {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal] (hS : Stable α U) :
    sGam (D ⧸ U) (qAut α U hS) → D :=
  fun γ => α ((γ : SG (D ⧸ U) (qAut α U hS)).left.out)

def UniversalCocycleExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (d : ℕ) (x : Fin d → D), PadicSections.G.CgProL l D → PadicSections.G.CgFreeOn l x →
    ∀ (U : Subgroup D) [U.Normal], IsOpen (U : Set D) →
      ∃ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc

def StC : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (d : ℕ) (x : Fin d → D),
    Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) →
    ∀ (U : Subgroup D) [U.Normal], IsOpen (U : Set D) →
    ∀ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc →
    ∀ (α : D ≃* D), Continuous α → Continuous α.symm → ∀ (hS : Stable α U),
      ∃ s : ((D ⧸ U) × Fin d → ℤ_[l]) ≃ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l]),
        Semi (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s ∧ ∀ g, s (Dc g) = Dc (α g)

def AugmentationOnUniversalCocycle : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (d : ℕ) (x : Fin d → D),
    Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) →
    ∀ (U : Subgroup D) [U.Normal], IsOpen (U : Set D) → ∀ [Fintype (D ⧸ U)],
    ∀ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc →
    ∀ (α : D ≃* D) (hS : Stable α U)
      (s : ((D ⧸ U) × Fin d → ℤ_[l]) ≃ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l])),
      Semi (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s → (∀ g, s (Dc g) = Dc (α g)) →
      (∀ g, generatorBoundaryMap l U x (Dc g) = Pi.single (g : D ⧸ U) 1 - Pi.single 1 1) ∧
      LinearMap.range (generatorBoundaryMap l U x) = LinearMap.ker (aug ℤ_[l] (D ⧸ U)) ∧
      (∀ q, generatorBoundaryMap l U x ∘ₗ leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d) q = lt1 ℤ_[l] (D ⧸ U) q ∘ₗ generatorBoundaryMap l U x) ∧
      generatorBoundaryMap l U x ∘ₗ (s : _ →ₗ[ℤ_[l]] _) = ((trA (qAut α U hS) : (D ⧸ U → ℤ_[l]) ≃ₗ[ℤ_[l]] (D ⧸ U → ℤ_[l])) : (D ⧸ U → ℤ_[l]) →ₗ[ℤ_[l]] (D ⧸ U → ℤ_[l])) ∘ₗ generatorBoundaryMap l U x

def StDp : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Q : Type) [Group Q] [Fintype Q] (a : Q ≃* Q) (γ : sGam Q a),
    LinearMap.trace ℤ_[l] (Q → ℤ_[l]) (permRep ℤ_[l] a (sSig Q a * γ)⁻¹) =
      (if ∃ δ : sGam Q a, (δ : SG Q a) * (sSig Q a * γ) * (δ : SG Q a)⁻¹ = sSig Q a
        then (Nat.card (centralizerIn₂ (sGam Q a) (sSig Q a * γ)) : ℤ_[l]) else 0)

def AugmentationSequenceTrace : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P W : Type) [AddCommGroup P] [Module ℤ_[l] P] [Module.Free ℤ_[l] P]
    [Module.Finite ℤ_[l] P] [AddCommGroup W] [Module ℤ_[l] W] [Module.Free ℤ_[l] W]
    [Module.Finite ℤ_[l] W] (ε : P →ₗ[ℤ_[l]] W) (au : W →ₗ[ℤ_[l]] ℤ_[l]),
    Function.Surjective au → LinearMap.range ε = LinearMap.ker au →
    ∀ (f : P →ₗ[ℤ_[l]] P) (g : W →ₗ[ℤ_[l]] W), ε ∘ₗ f = g ∘ₗ ε → au ∘ₗ g = au →
    ∀ hf : (∀ p ∈ LinearMap.ker ε, f p ∈ LinearMap.ker ε),
      LinearMap.trace ℤ_[l] P f =
        LinearMap.trace ℤ_[l] (LinearMap.ker ε) (f.restrict hf) + LinearMap.trace ℤ_[l] W g - 1

def StE : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (d : ℕ) (x : Fin d → D),
    Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) →
    ∀ (U : Subgroup D) [hN : U.Normal], IsOpen (U : Set D) →
    ∀ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc →
    ∀ (α : D ≃* D) (hα' : Continuous α.symm) (hS : Stable α U) (g : D)
      (f : ((D ⧸ U) × Fin d → ℤ_[l]) →ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l])),
      (∀ u ∈ U, f (Dc u) = Dc (twConj α g u)) →
      ∀ (hf : ∀ p ∈ LinearMap.ker (generatorBoundaryMap l U x), f p ∈ LinearMap.ker (generatorBoundaryMap l U x)) (m : ℕ),
        PadicInt.toZModPow m (LinearMap.trace ℤ_[l] (LinearMap.ker (generatorBoundaryMap l U x)) (f.restrict hf)) =
          LinearMap.trace (ZMod (l ^ m)) _ (twistedConjAction α hN hS g (l ^ m) hα')

def StF : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (d : ℕ) (x : Fin d → D),
    Dense ((Subgroup.closure (Set.range x) : Subgroup D) : Set D) →
    ∀ (U : Subgroup D) [U.Normal], IsOpen (U : Set D) →
    ∀ Dc : D → ((D ⧸ U) × Fin d → ℤ_[l]), IsUniversalCocycle l U x Dc →
    ∀ (α : D ≃* D), Continuous α → Continuous α.symm → ∀ (hS : Stable α U)
      (s : ((D ⧸ U) × Fin d → ℤ_[l]) ≃ₗ[ℤ_[l]] ((D ⧸ U) × Fin d → ℤ_[l]))
      (hs : Semi (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s), (∀ g, s (Dc g) = Dc (α g)) →
    ∀ (k : Type) [CommRing k] [Algebra ℤ_[l] k], (∃ c : ℕ, (l : k) ^ c = 0) →
    ∀ (M : Type) [AddCommGroup M] [Module k M] [Module ℤ_[l] M] [IsScalarTower ℤ_[l] k M]
      [Module.Free k M] [Module.Finite k M]
      (ρ : Representation k D M) (Φ : M ≃ₗ[k] M) (hU : ∀ u ∈ U, ρ u = 1)
      (hΦ : ∀ g v, Φ (ρ g v) = ρ (α g) (Φ v))
      (T : ContinuousOneCocycles ρ →ₗ[k] ContinuousOneCocycles ρ), (∀ z g, (T z).1 (α g) = Φ (z.1 g)) →
      LinearMap.trace k _ (conjHom (sGam_normal (D ⧸ U) (qAut α U hS))
          (mkRep (qAut α U hS) (leftTranslationProdRep ℤ_[l] (D ⧸ U) (Fin d)) s hs)
          (mkRep (qAut α U hS) (rhoBar ρ U hU) Φ (semi_rhoBar ρ U hU α hS Φ hΦ))
          (sSig (D ⧸ U) (qAut α U hS))) =
        LinearMap.trace k _ T

def StA : Prop :=
  ∀ (D : Type) [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal] (hS : Stable α U),
    Function.Bijective (fun γ => ((twistedClassLift α U hS γ : D) : D ⧸ U)) ∧
    (∀ γ γ' : sGam (D ⧸ U) (qAut α U hS),
      (∃ δ : sGam (D ⧸ U) (qAut α U hS), (δ : SG (D ⧸ U) (qAut α U hS)) * (sSig (D ⧸ U) (qAut α U hS) * γ) *
        (δ : SG (D ⧸ U) (qAut α U hS))⁻¹ = sSig (D ⧸ U) (qAut α U hS) * γ') ↔ TwSim α U (twistedClassLift α U hS γ) (twistedClassLift α U hS γ')) ∧
    (∀ γ : sGam (D ⧸ U) (qAut α U hS),
      Nat.card (centralizerIn₂ (sGam _ _) (sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS)))) = twistedCentralizerCard α U (twistedClassLift α U hS γ))

end Stmts

end SemidirectIntRepresentation
end G
end PadicSections

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ThreePointStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck
section
variable (p : ℕ) [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G]
def IsOpenNormalOfPPowerIndex (O V : Subgroup Q) : Prop := O ≤ V ∧ IsOpen (O : Set Q) ∧ (O.subgroupOf V).Normal ∧ ∃ e, O.relIndex V = p ^ e
def HasTopPowerWeightWithin (r : ℕ) (R : G → (Q → Q) → Prop) (χ : G → ℤ_[p]) (V : Subgroup Q) : Prop := ∀ N, IsOpenNormalOfPPowerIndex p N V → ∃ O ≤ N, IsOpenNormalOfPPowerIndex p O V ∧
  ∃ (w : ℕ) (U : OpenSubgroup G), O.index * (r - 1) + 1 ≤ 2 * w ∧ ∀ s ∈ U, ∀ c, R s c → ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c (χ s ^ w)
def HasTopPowerWeightCofinally (r : ℕ) (R : G → (Q → Q) → Prop) (χ : G → ℤ_[p]) : Prop := ∀ W : OpenNormalSubgroup Q, ∃ V ≤ W, HasTopPowerWeightWithin p r R χ V.toSubgroup
def IsConjugationBy₂ (j : Q →* G) (s : G) (c : Q → Q) : Prop := ∀ x, j (c x) = s * j x * s⁻¹
def ConjActsOnSecondHomologyBy {g : ℕ} (a b : Fin g → Q) (j : Q →* G) (s : G) (u : ℤ_[p]) : Prop := ∀ c, IsConjugationBy₂ j s c →
  ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = u * om p a b l m
variable (K : Type) {k : Type} [Field K] [Field k] [Algebra K k] (ι : k →+* PadicAlgCl p)
def MapsIntoFinitePadicExtension₂ : Prop := FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)))
variable {K}
def IsPadicInertiaElement (σ : k ≃ₐ[K] k) : Prop := ∃ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ z, ‖z‖ ≤ 1 → ‖τ z - z‖ < 1) ∧ ∀ x, ι (σ x) = τ (ι x)
def ck (σ : k ≃ₐ[K] k) : ℤ_[p] := (cyclotomicCharacter k p σ.toRingEquiv : ℤ_[p]ˣ)
end
def ForallFreeProSigmaQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω), (((Ω ≃ₐ[L] Ω) → Prop) → Prop) → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (r : ℕ) (a : Fin r → Q) (h : Ge L →* Q),
    p ≠ 2 → p ∈ P → Cv L C → FeS P a → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (h.ker.map (Ge L).subtype).Normal →
    T p K Ω L (fun I => HasTopPowerWeightCofinally p r (fun s c => I s ∧ ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x)) fun s => (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ))
      (∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : Ge M →* Q),
        D.Finite ∧ i.ker = NuS M D P ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s)
def FreeQuotientPadicSubfieldCase : Prop := ForallFreeProSigmaQuotients fun p _ _ _ _ _ _ _ H c => ∀ ι, Lc p ι → (c ↔ H (IsInducedByPadicInertia₂ p ι))
def FreeQuotientSubPadicCase : Prop := ForallFreeProSigmaQuotients fun p _ K _ _ _ _ _ H c => IsSubPadic p K → H (fun _ => True) → c
abbrev ExtensionCondition₂ := ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (K k Q E : Type) [Field K] [Field k] [Algebra K k] [Group Q] [TopologicalSpace Q] [Group E]
  [TopologicalSpace E], (Q →* E) → (E →* (k ≃ₐ[K] k)) → Prop
def OpenSubgroupCriterion (b : Prop) (S : ExtensionCondition₂) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω)
    [Algebra.IsAlgebraic L Ω] (A : Finset Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (j : Q →* E)
    (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) (φ : (Ω ≃ₐ[L] Ω) →* E),
    p ≠ 2 → p ∈ P → (∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) → Continuous j → Function.Injective j → π.ker = j.range →
    Function.Surjective π → L = IntermediateField.adjoin K A → Continuous φ → IsOpen (φ.range : Set E) → (∀ s c, (π (φ s) c : Ω) = s c) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    S p P K _ Q E j π →
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (_ : IsAlgClosed Ω') (M : IntermediateField K Ω') (D : _) (i : (Ω' ≃ₐ[M] Ω') →* E)
      (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω), Cv M D ∧ (b → D = ∅) ∧ Continuous i ∧ Function.Surjective i ∧
      i.ker = (NuS M D P).map (Ge M).subtype ∧ (∀ (t : Ω' ≃ₐ[M] Ω') (x y : algebraicClosure K Ω'), (y : Ω') = t x → e y = π (i t) (e x)) ∧
      ∃! f : M →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : M, θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → i t = φ s
def sE : ExtensionCondition₂ := fun p _ P K _ Q E _ _ _ _ _ _ _ j π => IsSubPadic p K ∧ ∃ (g : ℕ) (a b : Fin g → Q), SfS P a b ∧
  ∃ U : OpenSubgroup E, ∀ s ∈ U, ConjActsOnSecondHomologyBy p a b j s (ck p (π s))
def sL : ExtensionCondition₂ := fun p _ P K _ Q E _ _ _ _ _ _ _ j π => ∃ ι, MapsIntoFinitePadicExtension₂ p K ι ∧ ∃ (g : ℕ) (a b : Fin g → Q), SfS P a b ∧
  ∀ U : OpenSubgroup E, ∃ s ∈ U, IsPadicInertiaElement p ι (π s) ∧ ¬ ConjActsOnSecondHomologyBy p a b j s 1
def sG : ExtensionCondition₂ := fun _ _ P K _ Q _ _ _ _ _ _ _ _ _ _ => (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ ∃ (g : ℕ) (a b : Fin g → Q), SfS P a b
def sS : ExtensionCondition₂ := fun p _ P K _ Q _ _ _ _ _ _ _ _ j π => IsSubPadic p K ∧ ∃ (r : ℕ) (a : Fin r → Q), FeS P a ∧ HasTopPowerWeightCofinally p r (IsConjugationBy₂ j) fun s => ck p (π s)
def sF : ExtensionCondition₂ := fun p _ P K _ Q _ _ _ _ _ _ _ _ j π => ∃ ι, MapsIntoFinitePadicExtension₂ p K ι ∧ ∃ (r : ℕ) (a : Fin r → Q), FeS P a ∧
  HasTopPowerWeightCofinally p r (fun s c => IsPadicInertiaElement p ι (π s) ∧ IsConjugationBy₂ j s c) fun s => ck p (π s)
def sH : ExtensionCondition₂ := fun _ _ P K _ Q _ _ _ _ _ _ _ _ _ _ => (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ ∃ (r : ℕ) (a : Fin r → Q), FeS P a
def OpenSubgroupCriterionTrueCase : Prop := OpenSubgroupCriterion True sE
def OpenSubgroupCriterionFirstCase : Prop := OpenSubgroupCriterion True sL
def OpenSubgroupCriterionSecondCase : Prop := OpenSubgroupCriterion True sG
def OpenSubgroupCriterionThirdCase : Prop := OpenSubgroupCriterion False sS
def OpenSubgroupCriterionFalseCase : Prop := OpenSubgroupCriterion False sF
def OpenSubgroupCriterionFifthCase : Prop := OpenSubgroupCriterion False sH
end ProPGrothendieck

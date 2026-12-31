import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
def PlacesOverZeroOneInfinity (x : L) : Set (ValuationSubring L) := {W | (∀ c, algebraMap K L c ∈ W) ∧ ¬ (W.valuation x = 1 ∧ W.valuation (x - 1) = 1)}
def IsBelyiFunction (x : L) : Prop := Transcendental K x ∧ ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → V.valuation x = 1 → V.valuation ((x : Ω) - 1) = 1 →
  ∀ s : Ω ≃ₐ[K] Ω, s x = x → (∀ y ∈ V, V.valuation (s y - y) < 1) → ∀ z ∈ L, s z = z
end
def BelyiTheoremForPlaces : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C,
  Cv L C → ∃ x : L, IsBelyiFunction L x ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ PlacesOverZeroOneInfinity L x
def NumberFieldExtensionCriterion (S : ∀ (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q E : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : Q →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)),
    p ≠ 2 → p ∈ P → S P Q → (∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) → Continuous j → Function.Injective j → π.ker = j.range →
    ((∃ (M : IntermediateField K Ω) (D : _) (i : (Ω ≃ₐ[M] Ω) →* E), Cv M D ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s c, (π (i s) c : Ω) = s c) ∧
        i.ker = (NuS M D P).map (Ge M).subtype) ↔
      ∃ (L : IntermediateField K Ω) (x : L) (φ : (Ω ≃ₐ[L] Ω) →* E), Cv L ∅ ∧ IsBelyiFunction L x ∧ Continuous φ ∧ Function.Surjective φ ∧ (∀ s c, (π (φ s) c : Ω) = s c) ∧
        ∀ s ∈ NuS L (PlacesOverZeroOneInfinity L x) Set.univ, φ s.1 = 1)
def FeS (P : Set ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (a : Fin r → Q) : Prop := 2 ≤ r ∧ ∀ (G : Type) [Group G] [Finite G],
  (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → ∀ α : Fin r → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α
def FreeQuotientUniqueCurveFinGen : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (r : ℕ) (a : Fin r → Q) (h : Ge L →* Q),
    p ≠ 2 → p ∈ P → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → Cv L C → FeS P a → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker →
    (h.ker.map (Ge L).subtype).Normal → ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : Ge M →* Q),
      D.Finite ∧ i.ker = NuS M D P ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
def SurfaceGroupThreePointCase : Prop := NumberFieldExtensionCriterion fun P Q _ _ => ∃ (g : ℕ) (a b : Fin g → Q), SfS P a b
def FreeGroupThreePointCase : Prop := NumberFieldExtensionCriterion fun P Q _ _ => ∃ (r : ℕ) (a : Fin r → Q), FeS P a
end ProPGrothendieck

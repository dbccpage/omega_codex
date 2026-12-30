import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (P : Set ℕ) [Group Q] [TopologicalSpace Q] {g : ℕ}
def SfS (a b : Fin g → Q) : Prop := 2 ≤ g ∧ rel a b = 1 ∧ ∀ (G : Type) [Group G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) →
  ∀ α β : Fin g → G, rel α β = 1 → ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β
def CoS (h : Ge L →* Q) : Prop := ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : Ge M →* Q, i.ker = NuS M ∅ P ∧
  ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
end
def ForallProSigmaSurfaceQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group Q]
    [TopologicalSpace Q] (g : ℕ), (Fin g → Q) → (Fin g → Q) → (Ge L →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (g : ℕ) (a b : Fin g → Q) (h : Ge L →* Q),
    p ≠ 2 → p ∈ P → Cv L C → SfS P a b → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (h.ker.map (Ge L).subtype).Normal →
    T p P K Ω Q L g a b h
def ProSigmaSurfacePadicSubfieldCase : Prop := ForallProSigmaSurfaceQuotients fun p _ P _ _ _ _ _ _ L _ _ _ a b h => ∀ ι, Lc p ι → (CoS L P h ↔ InertiaInfiniteOnSecondHomology L p a b h ι)
def PS : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ _ a b h => IsSubPadic p K →
  (∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) → CoS L P h
def FieldMapsInduceGroupMaps : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : (Ω' ≃ₐ[L'] Ω') →* E) (θ : Ω' →ₐ[K] Ω),
    p ≠ 2 → p ∈ P → IsSubPadic p K → L.FG → L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j →
    j.ker = (NuS L' C' P).map (Ge L').subtype → (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → (∀ z ∈ L', θ z ∈ L) →
    ∃ φ : (Ω ≃ₐ[L] Ω) →* E, (∀ ψ : (Ω ≃ₐ[L] Ω) → E, (∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = ψ s) ↔ ψ = φ) ∧ Continuous φ ∧ IsOpen (φ.range : Set E) ∧
      (∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → θ (t x) = s (θ x)) ∧
      (∀ ψ : (Ω ≃ₐ[L] Ω) → E, (∃ θ' : Ω' →ₐ[K] Ω, (∀ x, IsAlgebraic K x ∨ x ∈ L' → θ' x = θ x) ∧ ∀ s t, (∀ x, θ' (t x) = s (θ' x)) → j t = ψ s) ↔
        ∃ u ∈ Ge L', ∀ s, ψ s = j u * φ s * (j u)⁻¹) ∧
      ∀ (V : ValuationSubring Ω) (W : ValuationSubring L'), (∀ c, algebraMap K Ω c ∈ V) → (∀ z : L', z ∈ W ↔ θ z ∈ V) →
        (W = ⊤ ∨ W ∉ C' → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) ∧
        (IsDiscreteValuationRing (V.comap (algebraMap L Ω)) → (∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) → W = ⊤ ∨ W ∉ C')
end ProPGrothendieck

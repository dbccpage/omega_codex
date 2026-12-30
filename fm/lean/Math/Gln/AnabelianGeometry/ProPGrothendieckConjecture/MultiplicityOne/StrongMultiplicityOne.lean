import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Topology NumberField IntermediateField
section
variable (p : ℕ) {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
  (h : Ge M →* Q) (j : Q →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω))
def CarriesOuterActionAt (θ : MulAut Q) (g : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) : Prop := Continuous θ ∧ ∃ (e : E) (s : Ω ≃ₐ[M] Ω), π e = g ∧ (∀ y, (g y : Ω) = s y) ∧
  ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → j (θ (h v)) = e * j (θ (h u)) * e⁻¹
variable (M) in
def IsGroupOfFormOfCurve : Prop := ∃ (M' : IntermediateField K Ω) (i : (Ω ≃ₐ[M'] Ω) →* E), adjoin (algebraicClosure K Ω) (M' : Set Ω) = adjoin (algebraicClosure K Ω) (M : Set Ω) ∧ Cv M' ∅ ∧
  Continuous i ∧ Function.Surjective i ∧ i.ker = (MaxProPUnramifiedKernel M' ∅ p).map (Ge M').subtype ∧ ∀ s y, (π (i s) y : Ω) = s y
end
def HoldsFrobeniusAlmostEverywhere {K κ : Type} [Field K] [Field κ] [Algebra K κ] (S : Set (κ ≃ₐ[K] κ)) : Prop := ∃ n ≠ (0 : ℕ), ∀ v : Ideal (𝓞 K), v.IsMaximal → (n : 𝓞 K) ∉ v →
  ∃ w : Ideal (𝓞 κ), ∃ g ∈ S, w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 κ)) = v ∧ ∀ x y : 𝓞 κ, y.1 = g x.1 → y - x ^ Nat.card (𝓞 K ⧸ v) ∈ w
def ForAllExtensionsOfCurveGroup (T : ℕ → ℕ → (_ _ _ _ _ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (M : IntermediateField K Ω)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (g : ℕ) (a b : Fin g → Q) (h : Ge M →* Q) (j : Q →* E)
  (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)), p ≠ 2 → Cv M ∅ → IsProPSurfaceGroup p a b → Continuous h → Function.Surjective h → h.ker = MaxProPUnramifiedKernel M ∅ p → Continuous j → Function.Injective j → Continuous π →
  Function.Surjective π → π.ker = j.range → T p g (∃ ι : algebraicClosure K Ω →+* _, Lc p ι) (⊤ : IntermediateField ℚ K).FG (NumberField K) (closure {x | ∃ θ, CarriesOuterActionAt h j π θ x} ∈ 𝓝 1) (HoldsFrobeniusAlmostEverywhere {x | ∃ θ, CarriesOuterActionAt h j π θ x})
    (∀ x, ∃ θ, CarriesOuterActionAt h j π θ x) (∃ θ, ∀ᶠ x in 𝓝 1, CarriesOuterActionAt h j π θ x) (IsGroupOfFormOfCurve p M π)
def StrongMultiplicityOne₅ : Prop := ForAllExtensionsOfCurveGroup fun _ _ l f _ d _ _ o c => l ∨ f → (d ↔ c) ∧ (o ↔ c)
def MultiplicityOneAtFrobenius : Prop := ForAllExtensionsOfCurveGroup fun _ _ _ _ n _ r _ _ c => n → r → c
def MultiplicityOneBothCasesOccur : Prop := ∀ q r : ℕ, q.Prime → q ≠ 2 → 2 ≤ r → (¬ ForAllExtensionsOfCurveGroup fun p g _ _ n _ _ a _ _ => p = q → g = r → n → ¬ a) ∧ ¬ ForAllExtensionsOfCurveGroup fun p g _ _ n _ _ _ _ c => p = q → g = r → n → c
end ProPGrothendieck.MultiplicityOne₅

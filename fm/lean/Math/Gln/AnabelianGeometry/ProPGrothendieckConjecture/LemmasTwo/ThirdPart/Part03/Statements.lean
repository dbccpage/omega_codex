import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
section
variable (l : ℕ) [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
def ev (x : ConstantPreservingAutomorphisms Ω F →₀ ℤ) : End ℚ_[l] (PadicGermSpace l Ω F) := x.sum fun a c => c • ac l a
def og {r : ℕ} (s : ConstantPreservingAutomorphisms Ω F) (x : Fin r → Fin r → ConstantPreservingAutomorphisms Ω F →₀ ℤ) (n : ℕ) : End ℚ_[l] (Fin r → PadicGermSpace l Ω F) := (n : ℚ_[l])⁻¹ • LinearMap.pi fun i => ∑ j, ac l s ∘ₗ ev l (x i j) ∘ₗ LinearMap.proj j
end
def ForallGeometricOrderPData (R : ∀ (Ω : Type) [Field Ω] (Γ : Type) [Group Γ], (Γ →* RingAut Ω) → Filter Γ → (ℕ → Γ → Prop) → ∀ (O : Type) [Group O] [TopologicalSpace O], (∀ (l : ℕ) [Fact l.Prime], Γ → End ℚ_[l] (H1 l (∅ : Set O))) →
    (∀ (l : ℕ) [Fact l.Prime], Submodule ℚ_[l] (H1 l (∅ : Set O))) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω₀ Ω Q E Γ : Type) [Field K] [Field Ω₀] [Algebra K Ω₀] [IsAlgClosure K Ω₀] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [Group Γ] (j : Q →* E) (π : E →* (Ω₀ ≃ₐ[K] Ω₀))
    (O : OpenSubgroup Q) (N : Subgroup E) (d : N) (η : ∀ (l : ℕ) [Fact l.Prime], N →* End ℚ_[l] (H1 l (∅ : Set O))) (ι : Ω₀ →+* Ω) (e : Γ →* N) (g : Γ →* RingAut Ω), CorrespondenceCutsOutCohomology p j π → (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) →
    (∃ S : Finset O, Dense (Subgroup.closure (S : Set O) : Set O)) → H1 p (∅ : Set O) ≠ ⊥ → (∀ (l : ℕ) [Fact l.Prime], Nonempty (Ω →+* Qb l) ∧ ∀ (e : N) v (x y : O), j y = e * j x * e.1⁻¹ → (η l e v).1 y = v.1 x) → π d = 1 → (∃ y : O, j y = d ^ p) →
    (∀ γ, (∀ c, ι (π (e γ) c) = g γ (ι c)) ∧ ∃ (m : ℕ) (y : O), e γ * d = j y * d ^ m * e γ) → R Ω Γ g ((nhds 1).comap e) (fun l γ => l = p ∨ π (e γ) = 1) O (fun l _ γ => η l (e γ)) fun l _ => (η l d - 1).range
def ConstantsStableCovering : Prop := ∀ (k K F : Type) [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] [Algebra k F] [IsScalarTower k K F] [IsAlgClosed K] [IsAlgClosed F] [Algebra.IsAlgebraic k K] (C : IntermediateField K F), Cv C ∅ →
  ∃ (X : IntermediateField K F) (t : X), C ≤ X ∧ Cv X ∅ ∧ Transcendental K t ∧ ∀ g : RingAut K, (∀ c : k, g (algebraMap k K c) = algebraMap k K c) → ∃ (a : ConstantPreservingAutomorphisms K F) (s : RingAut X), a.1.2 = g ∧ s t = t ∧ ∀ z : X, a.1.1 z = s z
def GermsOverLargerConstants : Prop := ForallGeometricOrderPData fun Ω _ Γ _ g 𝓝 P _ _ _ η V => ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : IsAlgClosed F) (r : ℕ) (C : Fin r → IntermediateField Ω F) (X : IntermediateField Ω F) (t : X) (σ : Γ → Equiv.Perm (Fin r)) (a : Γ → Fin r → ConstantPreservingAutomorphisms Ω F) (s : Γ → ConstantPreservingAutomorphisms Ω F)
  (x : Γ → Fin r → Fin r → ConstantPreservingAutomorphisms Ω F →₀ ℤ) (n : Γ → ℕ) (J : Finset X), Cv X ∅ ∧ Transcendental Ω t ∧ s 1 = 1 ∧ (∀ i, Cv (C i) ∅ ∧ C i ≤ X) ∧ (∀ γ, n γ ≠ 0 ∧ (s γ).1.2 = g γ ∧ (s γ).1.1 t = t ∧ (∀ z, (s γ).1.1 z ∈ X ↔ z ∈ X) ∧
    ∀ i, (a γ i).1.2 = g γ ∧ (∀ z, (a γ i).1.1 z ∈ C (σ γ i) ↔ z ∈ C i) ∧ ∀ k, ∀ b ∈ (x γ i k).support, b.1.2 = 1) ∧ (∀ᶠ γ in 𝓝, σ γ = 1 ∧ ∀ b : ConstantPreservingAutomorphisms Ω F, b.1.2 = g γ → (∀ z ∈ J, b.1.1 z = z) → ∀ i, ∀ z ∈ C i, b.1.1 z = (a γ i).1.1 z) ∧
  ∀ (l : ℕ) [Fact l.Prime], ∃ (ψ : V l →ₗ[ℚ_[l]] Fin r → PadicGermSpace l Ω F) (Λ : Submodule ℤ_[l] (V l)), Function.Injective ψ ∧ Λ.FG ∧ Submodule.span ℚ_[l] (Λ : Set (V l)) = ⊤ ∧ (∀ v i, ψ v i ∈ GermSpanOfClasses l (C i)) ∧ ∀ γ o, o = og l (s γ) (x γ) (n γ) →
    (∀ y, (∀ i, y i ∈ GermSpanOfClasses l X) → o y ∈ ψ.range) ∧ (∀ v i, o (ψ v) (σ γ i) = ac l (a γ i) (ψ v i)) ∧ o '' (ψ '' Λ) = ψ '' Λ ∧ (P l γ → ∀ v v' : V l, v'.1 = η l γ v → ψ v' = o (ψ v))
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module Function ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (C : IntermediateField (Qb p) F) (d s : ConstantPreservingAutomorphisms (Qb p) F) (m : ℕ)
def NewPart : Submodule ℚ_[p] (N.PadicGermSpace p (Qb p) F) := (GermSpanOfClasses p C).map (ac p (d ^ p ^ m) - 1)
def CyclicCoveringWithTails (S : Set ℕ) : Prop := Cv C ∅ ∧ d.1.2 = 1 ∧ (∀ z, (d.1.1 z ∈ C ↔ z ∈ C) ∧ (s.1.1 z ∈ C ↔ z ∈ C)) ∧ (∀ z ∈ C, (d ^ p ^ (m + 1)).1.1 z = z ∧ (s * d).1.1 z = (d * s).1.1 z) ∧ (∃ t ∈ C, Transcendental (Qb p) t ∧ d.1.1 t = t ∧ s.1.1 t = t) ∧
  ∃ (r : ℕ) (U : Fin r → ValuationSubring F), finrank ℚ_[p] (NewPart C d m) ≤ r * (p ^ m * (p - 1)) ∧ ∀ i, (∀ j (k : ℕ), (∀ z ∈ C, (d ^ k).1.1 z ∈ U j ↔ z ∈ U i) → i = j) ∧ (∃ a ∈ S, ∀ z ∈ C, z ∈ U i → (U i).valuation (((d ^ a)⁻¹ * s).1.1 z - z) < 1) ∧
    ∃ x ∈ C, ∃ w ∈ C, (∀ c : Qb p, (algebraMap _ F c ∈ U i ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → (U i).valuation (x - algebraMap _ F c) = 1)) ∧ w ∈ U i ∧ (U i).valuation (w ^ p - w - x ^ 2) < 1 ∧ d.1.1 x = x ∧
      (∃ k : ℕ, (U i).valuation ((d ^ (p ^ m * k)).1.1 w - w - 1) < 1) ∧ ∀ z ∈ C, z ∈ U i → (d ^ p ^ m).1.1 z ∈ U i
variable {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] M)
def IsCutOutOfCurves₂ : Prop := ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (r k : ℕ) (Ψ : Fin (k + 1) → M →ₗ[ℚ_[p]] Fin r → N.PadicGermSpace p (Qb p) Ω), (Injective fun v : Fin (k + 1) → M => ∑ l, Ψ l (v l)) ∧ (∃ X, Cv X ∅ ∧ ∀ l v i, Ψ l v i ∈ GermSpanOfClasses p X) ∧
  (∃ J : Finset Ω, ∀ᶠ γ in 𝓝 1, ∀ a : ConstantPreservingAutomorphisms (Qb p) Ω, a.1.2 = π γ → (∀ z ∈ J, a.1.1 z = z) → ∀ l v i, Ψ l (g γ v) i = ac p a (Ψ l v i)) ∧
  ∀ X, Cv X ∅ → ∀ γ, ∃ A : Fin r → Fin r → RationalSpanOfAutomorphismsOver p (π γ), (∀ l v i, Ψ l (g γ v) i = ∑ j, (A i j).1 (Ψ l v j)) ∧ ∀ x ∈ GermSpanOfClasses p X, ∀ j, (fun i => (A i j).1 x) ∈ ⨆ l, (Ψ l).range
end
def ForallProjectorConditions (T : Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ M : Type) [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] M) (n m b : ℕ) (F : Fin (n + 1) → Type) [∀ a, Field (F a)] [∀ a, Algebra (Qb p) (F a)]
  [∀ a, IsAlgClosed (F a)] (C : ∀ a, IntermediateField (Qb p) (F a))
  (δ ς : ∀ a, ConstantPreservingAutomorphisms (Qb p) (F a)) (R : ∀ a, M →ₗ[ℚ_[p]] N.PadicGermSpace p (Qb p) (F a)) (d s : Γ) (σ : padicAbsGaloisGroup p) (S : Fin (n + 1) → Set ℕ) (ϖ : End ℚ_[p] M), p ≠ 2 → (∀ z, ∀ᶠ γ in 𝓝 1, π γ z = z) → π d = 1 → π s = σ.toRingEquiv →
    (∀ a, CyclicCoveringWithTails (C a) (δ a) (ς a) m (S a) ∧ (ς a).1.2 = π s ∧ (R a).range ≤ NewPart (C a) (δ a) m ∧ R a ∘ₗ g d = ac p (δ a) ∘ₗ R a ∧ R a ∘ₗ g s = ac p (ς a) ∘ₗ R a ∧ R a ∘ₗ ϖ = if a = 0 then R a else 0) → (∀ v, (∀ a, R a v = 0) → v = 0) →
    (∀ x : ∀ a, NewPart (C a) (δ a) m, ∃ v, ∀ a, R a v = x a) → (∀ a ≠ 0, ∀ x ∈ S 0, ∀ y ∈ S a, ¬ b * x ≡ b * y [MOD p ^ (m + 1)]) → (∀ U ∈ 𝓝 1, ∃ J : ∀ a, Finset (F a), ∀ (τ : padicAbsGaloisGroup p) (γ : ∀ a, ConstantPreservingAutomorphisms (Qb p) (F a)), (∀ a, (γ a).1.2 = τ.toRingEquiv ∧ ∀ z ∈ J a, (γ a).1.1 z = z) →
      ∃ e ∈ U, π e = τ.toRingEquiv ∧ ∀ a, R a ∘ₗ g e = ac p (γ a) ∘ₗ R a) → T (IsCutOutOfCurves₂ π g → ∀ᶠ e in 𝓝 1, Commute ϖ (g e)) (∀ f, (∀ᶠ e in 𝓝 1, Commute f (g e)) → Commute f (g d) → Commute f (g (s ^ b)) → Commute f ϖ)
def L8 : Prop := ForallProjectorConditions fun a _ => a
def L7 : Prop := ForallProjectorConditions fun _ c => c
def CutOutDescentToPadics : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ M H Ω : Type) [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup H] [Module ℂ_[p] H] [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] M)
  (η : Γ →* End ℂ_[p] H) (P : M →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) (z : Γ) (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω) ε k (T : Fin k → _), IsCurveMotiveRealization C (fun γ => π γ) η ⊥ ε (Set.range T) → (Injective fun v : Fin k → H => ∑ l, T l (v l)) →
    (∀ n (v : Fin n → M), LinearIndependent ℚ_[p] v → LinearIndependent ℂ_[p] (P ∘ v)) → (∀ γ v, P (g γ v) = η γ (P v)) → π z = 1 → η z ^ p = 1 →
    Submodule.span ℂ_[p] (Set.range P) = (η z - 1).range → IsCutOutOfCurves₂ π g
def T4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G E M : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] (C : Cy p G E) (n m b : ℕ) (V : Fin (n + 1) → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ_[p] (V a)] [∀ a, FiniteDimensional ℚ_[p] (V a)]
  (ρ : ∀ a, G → End ℚ_[p] (V a)) (δ ς : ∀ a, End ℚ_[p] (V a)) (R : ∀ a, M →ₗ[ℚ_[p]] V a) (g : G → End ℚ_[p] M) (d s ϖ : End ℚ_[p] M) (t : (End ℚ_[p] E)ˣ) (S : Fin (n + 1) → Set ℕ), p ≠ 2 → (∀ v, (∀ a, R a v = 0) → v = 0) →
    (∀ a ≠ 0, ∀ x ∈ S 0, ∀ y ∈ S a, ¬ b * x ≡ b * y [MOD p ^ (m + 1)]) → (∀ a, (∀ σ ∈ C.H, Bijective (ρ a σ) ∧ R a ∘ₗ g σ = ρ a σ ∘ₗ R a) ∧ R a ∘ₗ d = δ a ∘ₗ R a ∧ R a ∘ₗ s = ς a ∘ₗ R a ∧ (R a ∘ₗ ϖ = if a = 0 then R a else 0) ∧
      Polynomial.aeval (δ a) (Polynomial.cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ ∃ (r : ℕ) (L : Fin r → Submodule (RationalSubfieldOfPadics p) (V a →ₗ[ℚ_[p]] E)), finrank ℚ_[p] (V a) ≤ r * (p ^ m * (p - 1)) ∧ iSupIndep L ∧ IndependenceExtendsToPadics (⨆ i, L i) ∧
        ∀ i, L i ≠ ⊥ ∧ ∃ x ∈ S a, ∀ j ∈ L i, j ∈ C.EquivariantMaps₂ (ρ a) ∧ j ∘ₗ δ a ∈ L i ∧ (∀ k, C.q k ∘ₗ j ∈ L i) ∧ j ∘ₗ ς a = t.1 ∘ₗ j ∘ₗ δ a ^ x) → (∀ a r, finrank ℚ_[p] (V a) < r * (p ^ m * (p - 1)) → ∀ L : Fin r → Submodule (RationalSubfieldOfPadics p) (V a →ₗ[ℚ_[p]] E), IndependenceExtendsToPadics (⨆ i, L i) → (∀ i, L i ≠ ⊥ ∧ ∀ j ∈ L i, j ∈ C.EquivariantMaps₂ (ρ a) ∧ j ∘ₗ δ a ∈ L i ∧ ∀ k, C.q k ∘ₗ j ∈ L i) → ¬ iSupIndep L) ∧
      C.AttainsHomBound g ∧ (∀ v, (∀ j ∈ C.EquivariantMaps₂ g, j v = 0) → v = 0) ∧
      ∃ (N : ℕ) (c : Fin N → RationalSubfieldOfPadics p) (k l : Fin N → ℕ), ∀ j ∈ C.EquivariantMaps₂ g, j ∘ₗ ϖ = ∑ i, c i • (t⁻¹ ^ (b * k i)).1 ∘ₗ j ∘ₗ (s ^ (b * k i) * d ^ l i)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S

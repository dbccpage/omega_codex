import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial
open scoped Classical
namespace UnitarySimilitudeShimura
def Lim : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (k : Fld) (Λ : Type) (a : Λ → Ol l) (J : ℕ → Type)
  [∀ m, Fintype (J m)] (r : ∀ m, J m → Rep N (Ol l)) (b : ∀ m, J m → Λ → Ol l) (D : Set G)
  (P : G → MvPolynomial Λ (Ol l)), D ⊆ Gal k → (Gal k : Set G) ⊆ closure D →
  (∀ m j, IsRep (Gal k) (r m j)) →
  (∀ m Q, (∀ j, eval (b m j) Q = 0) → ((l : Ol l) ^ m) ∣ eval a Q) →
  (∀ d ∈ D, ∀ m j, (r m j d).val.trace = eval (b m j) (P d)) →
  (∃ E' : IntermediateField ℚ_[l] (Ql l), FiniteDimensional ℚ_[l] E' ∧
    ∀ d ∈ D, ((eval a (P d) : Ol l) : Ql l) ∈ E') →
  ∃ R : Rep N (Ol l), IsRep (Gal k) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R) ∧
    (∀ Q : MvPolynomial (Λ ⊕ Gal k) (Ol l),
      (∀ m j, eval (Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) Q = 0) →
      eval (Sum.elim a fun g : Gal k => (R g).val.trace) Q = 0) ∧
    ∀ σ ∈ Gal k, (∀ m j, r m j σ = 1) → R σ = 1

def Carayol : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (J : Type) [Fintype J] (A' : J → Type)
  [∀ j, CommRing (A' j)] [∀ j, IsLocalRing (A' j)] (i : ∀ j, A →+* A' j) [∀ j, IsLocalHom (i j)]
  (Γ : Type) [Group Γ] (N : ℕ) (r : ∀ j, Γ →* GL (Fin N) (A' j)) (t : Γ → A)
  (ρ : Γ →* GL (Fin N) (IsLocalRing.ResidueField A)),
  (∀ x, (∀ j, i j x = 0) → x = 0) → (∀ j g, i j (t g) = (r j g).val.trace) →
  Submodule.span (IsLocalRing.ResidueField A) (Set.range fun g => (ρ g).val) = ⊤ →
  (∀ g, IsLocalRing.residue A (t g) = (ρ g).val.trace) →
  ∃ R : Γ →* GL (Fin N) A, (∀ g, (R g).val.trace = t g) ∧
    (∀ g, Matrix.GeneralLinearGroup.map (IsLocalRing.residue A) (R g) = ρ g) ∧
    ∀ j, ∃ X : GL (Fin N) (A' j), ∀ g, r j g = X * Matrix.GeneralLinearGroup.map (i j) (R g) * X⁻¹

def PolyGrowth : Prop := ∀ (m D : ℕ) (c : MvPolynomial (Fin m) ℂ) (p : (Fin m → ℂ) → ℂ) (C : ℝ), c ≠ 0 →
  DifferentiableOn ℂ p {a | eval a c ≠ 0} → (∀ a, eval a c ≠ 0 → ‖p a‖ ≤ C * (1 + ‖a‖) ^ D) →
  ∃ q : MvPolynomial (Fin m) ℂ, q.totalDegree ≤ D ∧ ∀ a, eval a c ≠ 0 → p a = eval a q

def HolReg : Prop := ∀ (m D : ℕ) (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
  [Algebra ℂ B] (x : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) (f : (B →ₐ[ℂ] ℂ) → ℂ) (C : ℝ),
  Function.Injective x → x.toRingHom.Finite →
  (∀ y, ‖f y‖ ≤ C * (1 + ‖fun i => y (x (X i))‖) ^ D) →
  (∀ (U : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (B →ₐ[ℂ] ℂ)), IsOpen U →
    (∀ a ∈ U, ∀ i, s a (x (X i)) = a i) → (∀ b, DifferentiableOn ℂ (fun a => s a b) U) →
    DifferentiableOn ℂ (fun a => f (s a)) U) →
  ∃ (b c : B), c ≠ 0 ∧ ∀ y, y c ≠ 0 → f y = y b
end UnitarySimilitudeShimura

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open Module Function Polynomial IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {G E M : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] (C : Cy p G E) (g : G → End ℚ_[p] M) (L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E))
structure DeckActionConditions (S : Set G) (d : G) (m N : ℕ) : Prop where
  ac : FiniteDimensional ℚ_[p] M ∧ (∀ σ ∈ C.H, Bijective (g σ)) ∧ g 1 = 1 ∧ ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ'
  dk : S ⊆ C.I ∧ d ∈ S ∧ C.t d = 1 ∧ aeval (g d) (cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ ∀ σ ∈ C.I, Commute (g σ) (g d)
  rk : finrank ℚ_[p] M ≤ N * (p ^ m * (p - 1))
  la : IndependenceExtendsToPadics L ∧ ↑L ⊆ C.EquivariantMaps₂ g ∧ C.IsStableMapSet g C.I L
  tl : ∃ j ∈ L, j ≠ 0 ∧ ∃ γ : Fin N → S, ∀ i i', i ≠ i' → ∃ σ ∈ S, ∃ a : Fin N → ℕ, ¬ a i ≡ a i' [MOD p ^ (m + 1)] ∧ ∀ s δ, δ = d ^ a s * (γ s * σ * (γ s).1⁻¹) → j ∘ₗ g δ = C.t δ ∘ₗ j
end
def ForAllModuleConfigurations (T : ∀ (p : ℕ) [Fact p.Prime] (G E M : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M], Cy p G E → (G → End ℚ_[p] M) → Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E) → Set G → G → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G E M : Type) [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] (C : Cy p G E) g L S d m N, p ≠ 2 → DeckActionConditions C g L S d m N → T p G E M C g L S d (N * (p ^ m * (p - 1)))
def T1 : Prop := ForAllModuleConfigurations fun p _ _ E M _ _ _ _ _ C g L _ d r => finrank ℚ_[p] M = r ∧ finrank ℚ_[p] (Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E))) = 2 * r ∧ C.AttainsHomBound g ∧
  (∀ W : Submodule ℚ_[p] M, (∀ σ ∈ (C.H : Set _) ∪ C.I, ∀ x ∈ W, g σ x ∈ W) → W = ⊥ ∨ W = ⊤) ∧ ∀ f, (∀ σ ∈ (C.H : Set _) ∪ C.I, Commute f (g σ)) → f ∈ Algebra.adjoin ℚ_[p] {g d}
def T2 : Prop := ForAllModuleConfigurations fun p _ _ E M _ _ _ _ _ C g L S d _ => ∀ (U : Type) [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U] (r : ℕ) (L' : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] Fin r → U)), IndependenceExtendsToPadics L' →
  (∀ j ∈ L', ∀ i, C.q i ∘ₗ j ∈ L') → Ψ ≠ ⊥ → (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ i, (∀ v, (∀ j ∈ L', j (ψ v i) = 0) → ψ v i = 0) ∧ ∀ j ∈ L', j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ C.EquivariantMaps₂ g) →
  (∀ γ ∈ insert 1 S, ∃ B : Fin r → Fin r → End ℚ_[p] U, (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ B i k ∈ L') ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ k, B i k (ψ v k)) ∧ ∀ y k, (fun i => B i k y) ∈ ⨆ ψ ∈ Ψ, ψ.range) →
  ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', ∀ i, j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ L
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : Subfield F} (C : IntermediateField (Qb p) F) (π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p) (d : F ≃ₐ[L] F) (m : ℕ)
def IsCyclicCovering : Prop := p ≠ 2 ∧ (∃ B : Finset F, L = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) F (algebraMap _ _ c))) ∧ Cv C ∅ ∧ (∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) ∧ π d = 1 ∧
  ∃ y ≠ 0, C = adjoin _ (insert y L) ∧ y ^ p ^ (m + 1) ∈ L ∧ ∃ ζ : L, IsPrimitiveRoot ζ (p ^ (m + 1)) ∧ d y = ζ * y
def WeilElements : Set (RingAut F) := {a | ∃ γ : F ≃ₐ[L] F, a = γ.toRingEquiv ∧ ∃ n : ℕ, ∀ c, ‖c‖ ≤ 1 → ‖π γ c ^ p ^ n - c‖ < 1}
variable {C} {V : Type} [AddCommGroup V] [Module ℚ_[p] V] (ι : V →ₗ[ℚ_[p]] Ge C → ℚ_[p]) (g : (F ≃ₐ[L] F) →* End ℚ_[p] V)
def CyclicCoveringCondition : Prop := Injective ι ∧ (∀ (γ : F ≃ₐ[L] F) l, CarriesFunctionTo γ (ι l) (ι (g γ l))) ∧ ∀ l, l ∈ ι.range ↔ ∃ l₀ l₁ : PadicH1OfSubfield p C, CarriesFunctionTo ⇑(d ^ p ^ m) l₀.1 l₁.1 ∧ l = l₁.1 - l₀.1
def CyclicCoveringSecondCondition : Prop := (∀ W : Submodule ℚ_[p] V, (∀ γ, ∀ x ∈ W, g γ x ∈ W) → W = ⊥ ∨ W = ⊤) ∧ ∀ f, (∀ γ, Commute f (g γ)) → f ∈ Algebra.adjoin ℚ_[p] {g d}
variable {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {r : ℕ}
def GradedMapCondition (R : Set (ConstantPreservingAutomorphisms (Qb p) F)) (ψ : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω) : Prop := ∃ (J : Finset F) (J' : Finset Ω), ∀ s ∈ R, ∀ s' : ConstantPreservingAutomorphisms (Qb p) Ω, s.1.2 = s'.1.2 → (∀ z ∈ J, s.1.1 z = z) → (∀ z ∈ J', s'.1.1 z = z) →
  ∀ v v' : V, CarriesFunctionTo s.1.1 (ι v) (ι v') → ∀ i, ψ v' i = ac p s' (ψ v i)
def GradedMapSpaceCondition (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω)) : Prop := Ψ ≠ ⊥ ∧ (∃ X, Cv X ∅ ∧ ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ GermSpanOfClasses p X) ∧ (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ GradedMapCondition ι {s | ∀ c ∈ L, s.1.1 c = c} ψ) ∧
  ∀ X, Cv X ∅ → ∀ γ, ∃ A : Fin r → Fin r → RationalSpanOfAutomorphismsOver p (π γ), (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, (A i j).1 (ψ v j)) ∧ ∀ x ∈ GermSpanOfClasses p X, ∀ j, (fun i => (A i j).1 x) ∈ ⨆ ψ ∈ Ψ, ψ.range
def CyclicCoveringThirdCondition : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] (r : ℕ) (Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω)), GradedMapSpaceCondition π d ι g Ψ → ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ GradedMapCondition ι Set.univ ψ
end
def ForAllCyclicCoverings (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (L : Subfield F), IntermediateField (Qb p) F → ((F ≃ₐ[L] F) →* padicAbsGaloisGroup p) → (F ≃ₐ[L] F) → ℕ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] [IsAlgClosed F] L C π d m, IsCyclicCovering C π d m → T p F L C π d m
def ForAllGaloisRepresentations (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (L : Subfield F) (C : IntermediateField (Qb p) F), ((F ≃ₐ[L] F) →* padicAbsGaloisGroup p) → (F ≃ₐ[L] F) → ℕ →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V], (V →ₗ[ℚ_[p]] Ge C → ℚ_[p]) → ((F ≃ₐ[L] F) →* End ℚ_[p] V) → Prop) : Prop :=
  ForAllCyclicCoverings fun p _ F _ _ L C π d m => ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] ι g, CyclicCoveringCondition d m ι g → T p F L C π d m V ι g
def WeilElementsDense : Prop := ForAllCyclicCoverings fun _ _ F _ _ L C π d m => ∀ n, M.HasConjugateTails (Set.range fun γ : F ≃ₐ[L] F => γ.toRingEquiv) C d.toRingEquiv m n → M.HasConjugateTails (WeilElements π) C d.toRingEquiv m n
def V0 : Prop := ForAllCyclicCoverings fun p _ F _ _ L C π d m => (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[p] V) (ι : V →ₗ[ℚ_[p]] Ge C → ℚ_[p]) (g : _), CyclicCoveringCondition d m ι g) ∧ (∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
  ∀ c, c ∈ k ↔ algebraMap _ F c ∈ L) ∧ ∀ J : Finset F, ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧ ∀ σ : padicAbsGaloisGroup p, (∀ c ∈ k, σ c = c) → ∃ γ, π γ = σ ∧ ∀ z ∈ J, γ z = z
def RepresentationAuxiliaryStatement : Prop := ForAllGaloisRepresentations fun p _ _ _ _ _ C π d m V _ _ ι g => ∀ n ≠ 0, finrank ℚ_[p] V ≤ n * (p ^ m * (p - 1)) → M.HasConjugateTails (WeilElements π) C d.toRingEquiv m n → CyclicCoveringSecondCondition d g ∧ CyclicCoveringThirdCondition π d ι g
def ForAllEigenspaceData (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (L : Subfield F) (Y : Fin 1 → IntermediateField (Qb p) F) (θ : ℂ_[p]) (δ : End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p Y)), ((F ≃ₐ[L] F) → Qb p → Qb p) →
    ((F ≃ₐ[L] F) →* End ℂ_[p] (δ.eigenspace θ)) → (_ _ _ : Prop) → Prop) : Prop := ForAllGaloisRepresentations fun p _ F _ _ L C π d m V _ _ ι g => ∀ (Y : Fin 1 → IntermediateField (Qb p) F) θ (τ : (F ≃ₐ[L] F) → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p Y))
  (η : (F ≃ₐ[L] F) →* End ℂ_[p] ((τ d).eigenspace θ)), Y 0 = C → IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ γ, AbsoluteGenusZero.IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l) →
    T p F L Y θ (τ d) (fun γ => π γ) η (finrank ℚ_[p] V = finrank ℂ_[p] ((τ d).eigenspace θ) * (p ^ m * (p - 1))) (CyclicCoveringSecondCondition d g) (CyclicCoveringThirdCondition π d ι g)
def J0 : Prop := ForAllEigenspaceData fun p _ _ _ _ _ _ _ _ _ η r s _ => r ∧ (s → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤)
def J1 : Prop := ForAllEigenspaceData fun p _ F _ _ _ Y θ _ π η _ s a => s → a → ∀ (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω) ε B, AbsoluteGenusZero.IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
  ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω), ∀ g s ρ s' ρ', AbsoluteGenusZero.IsCurvePermutingAction Y g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ∀ l l', l'.1 = ρ l.1 → A l' = ρ' (A l)
def OfN : Prop := (V0 → WeilElementsDense) ∧ (J0 → J1) ∧ (V0 → WeilElementsDense → J0 → J1 → RepresentationAuxiliaryStatement → M.LC)
end ProPGrothendieck.CurveTowers.N

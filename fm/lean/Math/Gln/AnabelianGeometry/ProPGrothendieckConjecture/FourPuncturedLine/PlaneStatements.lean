import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
section
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {G Z : Type} [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l G Z) (g : G → End ℚ_[l] (Fin w → ℚ_[l])) {E : Subfield ℂ_[l]} (a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
def pl : Submodule ℂ_[l] (ℂ_[l] ⊗[ℚ_[l]] (Fin w → ℚ_[l])) := ⨅ e, End.eigenspace ((a e).baseChange ℂ_[l]) e.1
def ActsOnPlaneAs (B : End ℚ_[l] (Fin w → ℚ_[l])) (A : End ℂ_[l] (pl a)) : Prop := ∀ v, (A v).1 = B.baseChange ℂ_[l] v
def HasRankTwoOverNumberField : Prop := NumberField E ∧ finrank ℚ_[l] (a 1).range = 2 * finrank ℚ E
def ActsThroughTraceOnNewPart (m : ℕ) (θ : ℂ_[l]) (d i : End ℚ_[l] (Fin w → ℚ_[l])) : Prop := 2 * l * a 1 = (l - ∑ k ∈ Finset.range l, (d ^ l ^ m) ^ k) * (1 + i) ∧ IsPrimitiveRoot θ (l ^ (m + 1)) ∧
  E = Subfield.closure {θ + θ⁻¹} ∧ ∀ e : E, e.1 = θ + θ⁻¹ → a e = (d + d ^ (l ^ (m + 1) - 1)) * a 1
variable {U : Submodule ℚ_[l] (Fin w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z))
def lp : Set (pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z) := {f | ∃ h, ∃ j ∈ L, f = (j ∘ₗ (a 1).codRestrict U h).baseChange ℂ_[l] ∘ₗ (pl a).subtype}
def IsEndomorphismLatticeOnPart : Prop := HasRankTwoOverNumberField a ∧ IndependenceExtendsToPadics L ∧ (a 1).range ≤ U ∧ (∀ σ ∈ (C.H : Set G) ∪ C.I, g σ * a 1 = g σ ∧ (g σ).ker ≤ (a 1).ker ∧ ∀ e, Commute (g σ) (a e)) ∧ ∀ j ∈ L, (∀ i, C.q i ∘ₗ j ∈ L) ∧
  (∀ e, ∃ j' ∈ L, ∀ v v' : U, v'.1 = a e v → j' v = j v') ∧ (∀ σ ∈ C.H, ∀ v v' : U, a 1 v = v → v'.1 = g σ v → j v' = C.t σ (j v)) ∧ ∀ σ ∈ C.I, ∃ j' ∈ L, ∀ v v' : U, a 1 v = v → v'.1 = g σ v → j' v = C.t σ⁻¹ (j v')
def IsFullAndSimpleLattice : Prop := finrank ℂ_[l] (Submodule.span ℂ_[l] (lp a L)) = 4 ∧ ∀ D ≤ Submodule.span ℂ_[l] (lp a L), (∀ f ∈ D, (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ D) ∧
  ∀ σ ∈ C.I, ∀ A, ActsOnPlaneAs a (g σ) A → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A ∈ D) → D = ⊥ ∨ finrank ℂ_[l] D = 4
end
def ForallWeightedModuleData (T : ∀ (l : ℕ) [Fact l.Prime] (w : ℕ) (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (_ : Cy l G Z) (_ : G → End ℚ_[l] (Fin w → ℚ_[l])) (E : Subfield ℂ_[l]) (_ : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l]))
    (U : Submodule ℚ_[l] (Fin w → ℚ_[l])), Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : ℕ) (G Z : Type) [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] C g E a U L, IsEndomorphismLatticeOnPart C g a L → IsFullAndSimpleLattice C g a L → T l w G Z C g E a U L
def TwoFormsOfSimpleModule : Prop := ∀ (C D : Type) [Field C] [IsAlgClosed C] [AddCommGroup D] [Module C D] [FiniteDimensional C D] (R : Subfield C) (O : Set (End C D)) (A A' : Submodule R D), (∀ W : Submodule C D, (∀ f ∈ O, W.map f ≤ W) → W = ⊥ ∨ W = ⊤) →
  (∀ B ∈ ({A, A'} : Set _), finrank R B = finrank C D ∧ Submodule.span C (B : Set D) = ⊤ ∧ ∀ f ∈ O, ∀ v ∈ B, f v ∈ B) → ∃ c ≠ (0 : C), ∀ v ∈ A', c • v ∈ A
def A0 : Prop := ForallWeightedModuleData fun l _ _ G Z _ _ _ C g E a _ L => (∃ g' : G → End ℚ_[l] (a 1).range, C.AttainsHomBound g' ∧ ∀ σ ∈ C.H, ∀ v, (g' σ v).1 = g σ v) ∧ (∀ R : Subfield ℂ_[l], E ≤ R → finrank R (Submodule.span R (lp a L)) = 4) ∧
  ∀ f : pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z, f ∈ Submodule.span ℂ_[l] (lp a L) ↔ ∀ σ ∈ C.H, ∀ A, ActsOnPlaneAs a (g σ) A → f ∘ₗ A = (C.t σ).baseChange ℂ_[l] ∘ₗ f
def A1 : Prop := ForallWeightedModuleData fun l _ _ G _ _ _ _ C g _ a _ _ => finrank ℂ_[l] (pl a) = 2 → ∀ v ∈ pl a, v ≠ 0 → ∃ σ ∈ (C.H : Set G) ∪ C.I, ∀ c : ℂ_[l], (g σ).baseChange ℂ_[l] v ≠ c • v
def A2 : Prop := ForallWeightedModuleData fun l _ _ G Z _ _ _ C g E a _ L => ∀ (w' : ℕ) g' (E' : Subfield ℂ_[l]) (a' : E' →ₙ+* End ℚ_[l] (Fin w' → ℚ_[l])) (U' : Submodule ℚ_[l] (Fin w' → ℚ_[l])) (L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] Z)) (ψ : pl a ≃ₗ[ℂ_[l]] pl a'), IsEndomorphismLatticeOnPart (U := U') C g' a' L' →
  (∀ (g₀ : G → End ℚ_[l] (a 1).range) (φ : (a 1).range →ₗ[ℚ_[l]] U'), C.AttainsHomBound g₀ → (∀ x, a' 1 (φ x) = φ x ∧ ∀ σ ∈ C.H, (φ (g₀ σ x)).1 = g' σ (φ x)) → (∀ j ∈ L', j ∘ₗ φ = 0) → φ = 0) →
  (∀ σ ∈ (C.H : Set G) ∪ C.I, ∀ A, ActsOnPlaneAs a (g σ) A → ActsOnPlaneAs a' (g' σ) (ψ.conj A)) → IsFullAndSimpleLattice C g' a' L' ∧ ∀ R, E ≤ R → E' ≤ R → ∃ s : ℂ_[l]ˣ, ∀ f ∈ lp a' L', s • f ∘ₗ ψ.toLinearMap ∈ Submodule.span R (lp a L)
def A4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w m : ℕ) (B G Z : Type) [Group B] [Group G] [AddCommGroup Z] [Module ℚ_[l] Z] (C : Cy l B Z) (π : G →* B) (ρ : G →* End ℚ_[l] (Fin w → ℚ_[l])) (n : B → G) (d i : G) (E : Subfield ℂ_[l]) (a : E →ₙ+* _) θ
  (U : Submodule ℚ_[l] _) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] Z)) (γ : Fin 2 → G) (s : G) (c : Fin 2 → ℕ), l ≠ 2 → π d = 1 → π i = 1 → d ^ l ^ (m + 1) = 1 → i * i = 1 → i * d * i = d⁻¹ → HasRankTwoOverNumberField a → ActsThroughTraceOnNewPart a m θ (ρ d) (ρ i) → π.ker ≤ Subgroup.closure {d, i} →
  (∀ σ ∈ (C.H : Set B) ∪ C.I, π (n σ) = σ ∧ Commute (n σ) i ∧ (Commute (n σ) d ∨ σ ∉ C.H ∧ Commute (n σ * i) d)) → (∀ σ ∈ C.H, ∀ σ' ∈ C.H, n (σ * σ') = n σ * n σ') → IndependenceExtendsToPadics L → (∀ j ∈ L, ∀ k, C.q k ∘ₗ j ∈ L) →
  (∀ σ ∈ C.H, ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = ρ (n σ) v) ∧ ∀ j ∈ L, j ∘ₗ f = C.t σ ∘ₗ j) → (∀ δ, π δ ∈ C.I → ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = ρ δ v) ∧ ∀ j ∈ L, C.t (π δ)⁻¹ ∘ₗ j ∘ₗ f ∈ L) →
  (∀ δ ∈ insert s (Set.range γ), π δ ∈ C.I ∧ Commute δ d) → ¬ c 0 ≡ c 1 [MOD l ^ (m + 1)] → ∀ j ∈ L, j ≠ 0 → (∀ v : U, ρ (d ^ l ^ m) v = v → j v = 0) →
  (∀ k δ, δ = d ^ c k * (γ k * s ^ 2 * (γ k)⁻¹) → ∀ v v' : U, v'.1 = ρ δ v → j v' = C.t (π δ) (j v)) → IsEndomorphismLatticeOnPart C (fun σ => ρ (n σ) * a 1) a L ∧ IsFullAndSimpleLattice C (fun σ => ρ (n σ) * a 1) a L
def MemberEquations {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (n β : ℕ) (x ζ : Ω) (u y : F) (d i : RingAut F) : Prop := IntermediateField.adjoin Ω {u, y} = ⊤ ∧ Transcendental Ω u ∧ IsPrimitiveRoot ζ n ∧
  (∀ c, d (algebraMap Ω F c) = algebraMap Ω F c ∧ i (algebraMap Ω F c) = algebraMap Ω F c) ∧ d u = u ∧ d y = ζ • y ∧ i u = x • u⁻¹ ∧ ∃ c k : ℕ, x ^ c • y ^ n * (u - 1) = u ^ β * (u - algebraMap _ _ x) ∧ x ^ k • i y * y = 1
def IsAdmissibleSlope {l : ℕ} [Fact l.Prime] (x : ℚ_[l]) (β : ℕ) : Prop := x ≠ 0 ∧ x ≠ 1 ∧ ∃ z w : ℚ_[l], z * w = x ∧ β * (z + w) = β * (1 + x) + 1 - x ∧ z ≠ 1 ∧ w ≠ 1 ∧ ‖z ^ β * (z - x) * (w - 1)‖ ≠ ‖w ^ β * (w - x) * (z - 1)‖
def TT : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : ℚ_[l]) β, l ≠ 2 → IsAdmissibleSlope x β → ∀ᶠ m in Filter.atTop, ∀ (F : Type) [Field F] [Algebra (PadicAlgCl l) F] ζ (u y : F) d i (n : (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) → RingAut F)
  (P : F → ValuationSubring F → Prop), MemberEquations (l ^ (m + 1)) β (algebraMap _ (PadicAlgCl l) x) ζ u y d i → (∀ σ, n σ u = u ∧ n σ y = y ∧ ∀ c, n σ (algebraMap _ F c) = algebraMap _ F (σ c)) →
    (∀ r U, P r U ↔ ∀ c : PadicAlgCl l, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) → ∃ r s : F, Transcendental (PadicAlgCl l) r ∧ d r = r ∧
      (∃ c : PadicAlgCl l, ‖c‖ < 1 ∧ (d ^ l ^ m) s = 1 + s + c • s) ∧ (∃ U, P r U ∧ s ∈ U) ∧ (∀ U, P r U → s ∈ U → U.valuation (s ^ l - s - r ^ 2) < 1) ∧ ∃ (σ σ' : _) (c : Fin 2 → ℕ), σ ζ = ζ ∧ σ' ζ = ζ⁻¹ ∧
        (∀ e, ‖e‖ ≤ 1 → ‖σ e - e‖ < 1 ∧ ‖σ' e - e‖ < 1) ∧ ¬ c 0 ≡ c 1 [MOD l ^ (m + 1)] ∧ ∀ k δ, δ = d ^ c k * (![1, n σ' * i] k * n σ ^ 2 * (![1, n σ' * i] k)⁻¹) → δ r = r ∧ δ s = s
def OfA : Prop := (A0 → A1) ∧ (TwoFormsOfSimpleModule → A0 → A2)
end ProPGrothendieck.FourPuncturedLine.A

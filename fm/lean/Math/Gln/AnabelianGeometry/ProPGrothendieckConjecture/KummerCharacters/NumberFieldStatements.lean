import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TotallyRealSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension)
open scoped Pointwise
def EveryNumberFieldCase (l : ℕ) [Fact l.Prime] : Prop := l ≠ 2 → LogarithmMatrixZeroBlockBound l → ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [Pf E]
    (pr : E →* AbsGaloisGroup₂ k) (α β : Fin 0 → pr.ker) (x : Fin 3 → pr.ker) (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin 3)),
    ProP l pr.ker → MarkSys l α β x → Mx l s pr x → (∀ ι : Kb k →+* Qb l, G1E l pr ι) →
    (∃ y : Fin 3 → Kb k, Function.Injective y ∧ ∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) ∧ ∀ ε : ℕ+ → Kb k, Eps ε →
      ∀ y : Fin 3 → Kb k, Function.Injective y → (∀ (σ : AbsGaloisGroup₂ k) c, σ (y c) = y (s σ c)) →
        ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (j : Kb k →+* Ω),
          IsEmbeddingOverBase k j → ∃ h : ℤ_[l]ˣ, TrY l pr x ε h y j
structure MovingCuspActionData (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [Group P] [TopologicalSpace P] where
  (E P₁ E₁ : Type)
  [i1 : Group E] [i2 : TopologicalSpace E] [i3 : Pf E] [i4 : Group P₁] [i5 : TopologicalSpace P₁] [i6 : Pf P₁] [i7 : Group E₁] [i8 : TopologicalSpace E₁] [i9 : Pf E₁]
  M : CuspidalExtension.Mx (cy p ℚ Ω) 0 3 P E
  U : CuspidalExtension.AddedCusp M (MonoidHom.id E) P₁ E₁
  A : FreePair₂ p P
  ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P
  f : (Ω ≃ₐ[ℚ] Ω) → P
  μ : List (Fin 2) → P → ℚ_[p]
  hx : A.x = M.S.c 0
  hy : A.y = M.S.c 1
  ac : A.IsNormalisedAction₂ ⊤ ρ
  bl : ∀ g, A.IsNormalisedAutomorphism (ρ g, cy p ℚ Ω g) (f g)
  out : ∀ g, ∃ e, M.π e = g ∧ ∀ r, e * M.j r * e⁻¹ = M.j (ρ g r)
  wt : A.HasCarryWeights ρ
  mg : IsExponentialMagnusExpansion ![A.x (ofAdd 1), A.y (ofAdd 1)] μ
  ka : OddWeightCharactersNonzero fun i g => μ (xy (2 * i + 3)) (f g)
attribute [instance] MovingCuspActionData.i1 MovingCuspActionData.i2 MovingCuspActionData.i3 MovingCuspActionData.i4 MovingCuspActionData.i5 MovingCuspActionData.i6 MovingCuspActionData.i7 MovingCuspActionData.i8 MovingCuspActionData.i9
section
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra ℚ Ω] [Group P] [TopologicalSpace P] (T : MovingCuspActionData p Ω P)
def MovingCuspActionData.IsPointPush (q : P) (e : T.E₁) : Prop := T.U.N.π e = T.M.j q ∧ T.U.f e = T.M.j q ∧ Commute e (T.U.N.j (T.U.N.S.c (Fin.last 3) (ofAdd 1)))
def MovingCuspActionData.LiftsCompatiblyWithMovingPoint (b : MulAut P × ℤ_[p]ˣ) (β : MulAut T.P₁) : Prop := Continuous β ∧ (∀ r, T.U.φ (β r) = b.1 (T.U.φ r)) ∧
  (∀ t, β (T.U.N.S.c (Fin.last 3) (ofAdd t)) = T.U.N.S.c (Fin.last 3) (ofAdd (b.2 * t))) ∧
  (∀ i, IsConj (T.U.N.S.c i (ofAdd (b.2 : ℤ_[p]))) (β (T.U.N.S.c i (ofAdd 1)))) ∧ ∀ q e, T.IsPointPush q e → ∃ e', T.IsPointPush (b.1 q) e' ∧
    ∀ r s, e * T.U.N.j r * e⁻¹ = T.U.N.j s → e' * T.U.N.j (β r) * e'⁻¹ = T.U.N.j (β s)
def MovingCuspActionData.Z (b : MulAut P × ℤ_[p]ˣ) : Prop := IsConj (T.M.S.c 2 (ofAdd (b.2 : ℤ_[p]))) (b.1 (T.M.S.c 2 (ofAdd 1)))
def MovingCuspActionData.ConjugatesActionNear (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P) (w : Ideal (𝓞 Ω)) (b : MulAut P × ℤ_[p]ˣ) : Prop := (∃ f, T.A.IsNormalisedAutomorphism b f) ∧ T.Z b ∧
  ∃ J : Subgroup (Ω ≃ₐ[ℚ] Ω), J.relIndex (MulAction.stabilizer _ w) ≠ 0 ∧ ∀ g ∈ J, g ∈ U → ρ' g = b.1 * T.ρ g * b.1⁻¹
def MovingCuspActionData.IsLocallyConjugateAction (U : Subgroup (Ω ≃ₐ[ℚ] Ω)) (ρ' : (Ω ≃ₐ[ℚ] Ω) → MulAut P) (θ : Ideal (𝓞 Ω) → MulAut P × ℤ_[p]ˣ) : Prop := T.A.IsNormalisedAction₂ U ρ' ∧ (∀ g ∈ U, T.Z (ρ' g, cy p ℚ Ω g)) ∧
  ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → T.ConjugatesActionNear U ρ' w (θ w)
variable {K E : Type} [Field K] [Algebra ℚ K] [Algebra K Ω] [IsScalarTower ℚ K Ω] [Group E] [TopologicalSpace E] {s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (1 + 2))}
def OuterActionFromSecondAction (M : MarkedFreeProPExtension (cy p K Ω) s P E) : Prop := ∃ (T : MovingCuspActionData p Ω P) (U : Subgroup (Ω ≃ₐ[K] Ω)), (∀ i : Fin 3, IsConj (T.M.S.c i (ofAdd 1)) (M.c i (ofAdd 1))) ∧
  IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ e, M.π e ∈ U → ∃ q, ∀ r, e * M.j r * e⁻¹ = M.j (q * T.ρ ((M.π e).restrictScalars ℚ) r * q⁻¹)
end
def FreeAlgebraInjectivity : Prop := ∀ (K : Type) [Field K] [CharZero K] (m : ℕ) (α β γ : FreeAlgebra K (Fin 3)) Δ, 2 ≤ m → α ∈ Lw K (fun _ => 1) m → β ∈ Lw K (fun _ => 1) m →
  γ ∈ Lw K (fun _ => 1) m → Δ = FreeAlgebraDerivation ![⁅α, FreeAlgebra.ι K 0⁆, ⁅β, FreeAlgebra.ι K 1⁆, 0] → fl K α = 0 → fl K β = 0 →
  ⁅α, FreeAlgebra.ι K (0 : Fin 3)⁆ + ⁅β, FreeAlgebra.ι K (1 : Fin 3)⁆ = ⁅γ, FreeAlgebra.ι K (0 : Fin 3) + FreeAlgebra.ι K 1 + FreeAlgebra.ι K 2⁆ →
  ⁅Δ, dq K 0⁆ = 0 → ⁅Δ, dq K 1⁆ = 0 → Δ = 0
def ProfiniteActionFirstStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Group P] [TopologicalSpace P] [Pf P] (T : MovingCuspActionData p Ω P) (σ : MulAut P) (f : P) (β : MulAut T.P₁) (m : ℕ),
  T.A.IsNormalisedAutomorphism (σ, 1) f → T.LiftsCompatiblyWithMovingPoint (σ, 1) β → 2 ≤ m → (∀ w, w ≠ [] → w.length < m → T.μ w f = 0) →
  ∑ w : Fin m → Fin 2, T.μ (List.ofFn w) f • wd ℚ_[p] (List.ofFn w) ∈ ExtendableSpecialDerivations ℚ_[p] m
def ProfiniteActionSecondStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Group P] [TopologicalSpace P] [Pf P] (T : MovingCuspActionData p Ω P), (∀ g, ∃ β, T.LiftsCompatiblyWithMovingPoint (T.ρ g, cy p ℚ Ω g) β) ∧
  ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : Pf Γ) (r : Γ →* MulAut P × ℤ_[p]ˣ) (f : Γ → P), (∀ g, T.A.IsNormalisedAutomorphism (r g) (f g)) ∧
    Topology.IsEmbedding (fun g => (f g, (r g).2)) ∧ ∀ b, b ∈ r.range ↔ (∃ f, T.A.IsNormalisedAutomorphism b f) ∧ ∃ β, T.LiftsCompatiblyWithMovingPoint b β
def ProfiniteActionThirdStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Group P] [TopologicalSpace P] [Pf P] (T : MovingCuspActionData p Ω P) U ρ' θ (w₀ : Ideal (𝓞 Ω)),
  T.IsLocallyConjugateAction U ρ' θ → w₀.IsMaximal → (p : 𝓞 Ω) ∈ w₀ → θ w₀ = 1 → ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ β, T.LiftsCompatiblyWithMovingPoint (θ w) β
def ProfiniteActionFourthStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Group P] [TopologicalSpace P] [Pf P] (T : MovingCuspActionData p Ω P) U ρ' θ, T.IsLocallyConjugateAction U ρ' θ →
  (∀ g ∈ U, ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → θ (g • w) = (ρ' g, cy p ℚ Ω g) * θ w * (T.ρ g, cy p ℚ Ω g)⁻¹) ∧
  ∀ (g : (Ω ≃ₐ[ℚ] Ω)) η, (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → (θ (g • w)).2 = η * (θ w).2) →
    ∃ a, ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → θ (g • w) = a * θ w * (T.ρ g, cy p ℚ Ω g)⁻¹
def OuterActionOverRationals : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Group P] [TopologicalSpace P] [Pf P] (T : MovingCuspActionData p Ω P) U ρ' θ, p ≠ 2 → LogarithmMatrixZeroBlockBound p → FreeOnOddDegreeGenerators ℚ_[p] → T.IsLocallyConjugateAction U ρ' θ →
  ∃ u, ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → (θ w).2 = u
def OuterActionOverNumberField : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E P' E' : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra ℚ Ω] [IsScalarTower ℚ K Ω]
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (1 + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E'), p ≠ 2 → LogarithmMatrixZeroBlockBound p → FreeOnOddDegreeGenerators ℚ_[p] → OuterActionFromSecondAction M →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ (u : ℤ_[p]ˣ) (J : Subgroup (Ω ≃ₐ[K] Ω)) (α : P ≃ₜ* P'),
    J.relIndex (MulAction.stabilizer _ w) ≠ 0 ∧ Eqv M M' (fun _ => u) J α) → ∃ (u : ℤ_[p]ˣ) (α : P ≃ₜ* P'), Eqv M M' (fun _ => u) ⊤ α
variable (l : ℕ) [Fact l.Prime]
def RationalThreeCuspStatement : Prop := l ≠ 2 → ∀ (E : Type) [Group E] [TopologicalSpace E] [Pf E] (pr : E →* AbsGaloisGroup₂ ℚ) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb ℚ) (h : ℤ_[l]ˣ)
    (A : FreePair₂ l pr.ker) (d : AbsGaloisGroup₂ ℚ → E) (f : AbsGaloisGroup₂ ℚ → pr.ker) (μ : List (Fin 2) → pr.ker → ℚ_[l]), Eps ε → Continuous pr → IsProLTripodExtension l pr x ε h →
    A.x (ofAdd 1) = x 0 → A.y (ofAdd 1) = x 1 → (∀ g, pr (d g) = g) → (∀ g, A.IsNormalisedAutomorphism (MulAut.conjNormal (d g), cy l ℚ _ g) (f g)) →
    IsExponentialMagnusExpansion ![x 0, x 1] μ → OddWeightCharactersNonzero fun i g => μ (xy (2 * i + 3)) (f g)
def RationalExtensionExists : Prop := l ≠ 2 → ∀ ε : ℕ+ → Kb ℚ, Eps ε → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (pr : E →* AbsGaloisGroup₂ ℚ) (h : ℤ_[l]ˣ)
    (T : MovingCuspActionData l (Kb ℚ) pr.ker), Continuous pr ∧ IsProLTripodExtension l pr (fun c => T.M.S.c c (ofAdd 1)) ε h ∧ ∀ g, ∃ e, pr e = g ∧ T.ρ g = MulAut.conjNormal e
def NumberFieldUnitExists : Prop := l ≠ 2 → ∀ (k : Type) [Field k] [NumberField k] (ε : ℕ+ → Kb k), Eps ε → ∃ h : ℤ_[l]ˣ,
    ∀ (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin (1 + 2))) (E₀ E : Type) [Group E₀] [TopologicalSpace E₀] [Pf E₀] [Group E] [TopologicalSpace E] [Pf E]
      (pr₀ : E₀ →* AbsGaloisGroup₂ k) (pr : E →* AbsGaloisGroup₂ k) (x₀ : Fin 3 → pr₀.ker) (M : MarkedFreeProPExtension (cy l k (Kb k)) s pr.ker E) (U : Subgroup (AbsGaloisGroup₂ k)) (θ : pr.ker ≃* pr₀.ker),
      Continuous pr₀ → IsProLTripodExtension l pr₀ x₀ ε h → (∀ e, M.π e = pr e) → (∀ q, M.j q = q) → IsOpen (U : Set (AbsGaloisGroup₂ k)) →
      AbsoluteGrothendieck.GenusZeroProLGluing.Iso U pr₀ pr x₀ (fun c => M.c c (ofAdd 1)) θ → OuterActionFromSecondAction M
omit [Fact l.Prime] in
def F3 : Prop := ∀ (K : Type) [Field K] [CharZero K], FreeOnOddDegreeGenerators K
end ProPGrothendieck.KummerCharacters₂

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField
open Multiplicative NumberField Filter Module ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped Pointwise commutatorElement
structure MovingFourthPointWithInvolution {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] (χ : B →* ℤ_[p]ˣ) where
  (P E Q D : Type)
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : Pf P] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E] [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : Pf Q] [d1 : Group D] [d2 : TopologicalSpace D] [d3 : Pf D]
  M : Mx χ 0 3 P E
  A : AddedCusp M (MonoidHom.id E) Q D
  Φ : FreePair₂ p P
  xy : Φ.x = M.S.c 0 ∧ Φ.y = M.S.c 1
  fix : ∀ d i, ∃ q, d * A.N.j (A.N.S.c i (ofAdd 1)) * d⁻¹ = A.N.j (q * A.N.S.c i (ofAdd (χ (M.π (A.N.π d)) : ℤ_[p])) * q⁻¹)
  io : Q ≃ₜ* Q
  sw : ∀ i, IsConj (A.N.S.c (i + 2) (ofAdd 1)) (io (A.N.S.c i (ofAdd 1)))
  cm : ∀ d, ∃ d', A.N.π d' = A.N.π d ∧ ∀ q q', A.N.j q' = d * A.N.j q * d⁻¹ → A.N.j (io q') = d' * A.N.j (io q) * d'⁻¹
attribute [instance] MovingFourthPointWithInvolution.p1 MovingFourthPointWithInvolution.p2 MovingFourthPointWithInvolution.p3 MovingFourthPointWithInvolution.e1 MovingFourthPointWithInvolution.e2 MovingFourthPointWithInvolution.e3 MovingFourthPointWithInvolution.q1 MovingFourthPointWithInvolution.q2 MovingFourthPointWithInvolution.q3 MovingFourthPointWithInvolution.d1 MovingFourthPointWithInvolution.d2 MovingFourthPointWithInvolution.d3
section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (ψ : X.Q →* ℂ_[p])
def MovingFourthPointWithInvolution.K2 : Subgroup X.E := ⁅X.Φ.N, X.Φ.N⁆.topologicalClosure.map X.M.j.toMonoidHom
def MovingFourthPointWithInvolution.IsCharacterOfSlopeAndLevel (β m : ℕ) : Prop := IsLocallyConstant ψ ∧ ∃ θ, IsPrimitiveRoot θ (p ^ m) ∧ ψ (X.A.N.S.c 3 (ofAdd 1)) = θ ∧ ψ (X.A.N.S.c 1 (ofAdd 1)) = θ⁻¹ ∧ ψ (X.A.N.S.c 0 (ofAdd 1)) = θ ^ β
def MovingFourthPointWithInvolution.KernelEigenHomomorphismSpan : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) := Submodule.span _ {l | Continuous l ∧ (∀ y z, l (y * z) = l y + l z) ∧ ∀ (q : X.Q) y, l (MulAut.conjNormal q y) = ψ q * l y}
def MovingFourthPointWithInvolution.LiftActsBy (e : X.E) (T : End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ)) : Prop := ∃ d, X.A.N.π d = e ∧ ∀ l (y z : ψ.ker), X.A.N.j z = d * X.A.N.j y * d⁻¹ → (T l).1 z = l.1 y
def MovingFourthPointWithInvolution.AreCuspMovingPair (g h : X.E) : Prop := χ (X.M.π g) = 1 ∧ χ (X.M.π h) = 1 ∧ ⁅g, X.M.j (X.Φ.y (ofAdd 1))⁆ ∉ X.K2 ∧ ⁅h, X.M.j (X.Φ.y (ofAdd 1))⁆ ∈ X.K2 ∧ ⁅h, X.M.j (X.Φ.x (ofAdd 1))⁆ ∉ X.K2
def MovingFourthPointWithInvolution.SquaresOfActionsDoNotCommute (g h : X.E) : Prop := ∀ T T', X.LiftActsBy ψ g T → X.LiftActsBy ψ h T' → ¬ Commute (T ^ 2) (T' ^ 2)
end
def ForallMovingPointData (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] (χ : B →* ℤ_[p]ˣ), MovingFourthPointWithInvolution χ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] [Pf B] (χ : B →* ℤ_[p]ˣ) (X : MovingFourthPointWithInvolution χ), p ≠ 2 → T p B χ X
def P0 : Prop := ForallMovingPointData fun p _ _ _ _ χ X => ∀ β m, (∃ ψ, X.IsCharacterOfSlopeAndLevel ψ β m) ∧ ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → ¬ p ^ m ∣ β → finrank ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) = 2 ∧ ∀ e, (p : ℤ_[p]) ^ m ∣ χ (X.M.π e) - 1 → ∃ T, X.LiftActsBy ψ e T
def ScalarsOnManyMembers : Prop := ForallMovingPointData fun p _ _ _ _ _ X => ∀ n, (∃ᶠ β in atTop, ∃ᶠ m in atTop, ∃ ψ, ∃ c : ℂ_[p], X.IsCharacterOfSlopeAndLevel ψ β m ∧ X.LiftActsBy ψ (X.M.j n) (c • 1)) → X.M.j n ∈ X.K2
def CuspMovingPairOnSlopeCharacters : Prop := ForallMovingPointData fun _ _ _ _ _ _ X => ∀ g h, X.AreCuspMovingPair g h → ∀ᶠ β in atTop, ∀ᶠ m in atTop, ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → X.SquaresOfActionsDoNotCommute ψ g h
def HigherStepsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (X : MovingFourthPointWithInvolution (cy p ℚ K)) (s s' : (K ≃ₐ[ℚ] K) →ₜ* X.E) (w : Ideal (𝓞 K)) (N : ℕ), p ≠ 2 → (∀ g, X.M.π (s g) = g ∧ X.M.π (s' g) = g) →
  w.IsMaximal → (p : 𝓞 K) ∈ w → (∀ g, g • w = w → s' g = s g) → N ≠ 0 → (∀ q : Ideal (𝓞 K), q.IsMaximal → (N : 𝓞 K) ∉ q → ∀ g ∈ q.inertia (K ≃ₐ[ℚ] K), ∀ n, Commute (s g) (X.M.j n) ∧ Commute (s' g) (X.M.j n)) →
  (∀ g ∈ (cy p ℚ K).ker, s' g * (s g)⁻¹ ∈ X.K2) → s' = s
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E)
def cu {F : Type} [Field F] (u x : F) : Fin 4 → F := ![u, u - 1, u⁻¹, u - x]
def IsFibreQuotientMap (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (u x : F) (h : Ge (PadicAlgCl p)⟮u⟯ →* X.Q) : Prop := Continuous h ∧ Function.Surjective h ∧
  h.ker = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : (PadicAlgCl p)⟮u⟯, z.1 = cu u x i ∧ W.valuation z < 1} p ∧
  (∀ i W, IsPlaceTrivialOnConstants (PadicAlgCl p) W → W.valuation (cu u x i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * X.A.N.S.c i a * q⁻¹) ∧
  ∀ a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (PadicAlgCl p) F, (a.1.2 = 1 → a.1.1 u = x / u → ∃ q, AbsoluteGenusZero.N.CarriesFunctionTo a.1.1 (fun s => q * X.io (h s) * q⁻¹) h) ∧
    ∀ γ, a.1.1 u = u → (∀ y : V, ∃ m : γ y ∈ V, e ⟨_, m⟩ = a.1.2 (e y)) → ∃ d, X.A.N.π d = j γ ∧ AbsoluteGenusZero.N.CarriesFunctionTo a.1.1 (fun s => d * X.A.N.j (h s) * d⁻¹) (X.A.N.j ∘ h)
def ArisesFromFunctionField : Prop := Continuous j ∧ Function.Surjective j ∧ j.ker = ThricePuncturedProPKernel p t ∧ (∀ γ z, (X.M.π (j γ) z).1 = γ z.1) ∧
  (∀ (i : Fin 3) W, IsPlaceTrivialOnConstants ℚ W → W.valuation (cu t 0 i.castSucc) < 1 → ∃ q, j '' {s | ∀ z ∈ W, W.valuation (s z - z) < 1} = Set.range fun a => X.M.j (q * X.M.S.c i a * q⁻¹)) ∧
  (∀ (w : Ideal (𝓞 (algebraicClosure ℚ Ω))) e, w.IsMaximal → (p : 𝓞 _) ∉ w → X.M.π e ∈ w.inertia _ → ∃ d n, ∀ q, X.A.N.π d = e * X.M.j n ∧ Commute d (X.A.N.j q) ∧ ∀ n', Commute (e * X.M.j n) (X.M.j n')) ∧
  ∀ (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) (m : t ∈ V) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u : F), (∀ y, e y = 0 ↔ V.valuation y < 1) → e ⟨t, m⟩ ≠ 0 → e ⟨t, m⟩ ≠ 1 →
    Cv (PadicAlgCl p)⟮u⟯ ∅ → ∃ h, IsFibreQuotientMap X j V e u (algebraMap _ F (e ⟨t, m⟩)) h
def IsNearSubgroup (S S' : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω)) (T : X.E → Prop) : Prop := ∀ γ ∈ S, ∀ γ' ∈ S', X.M.π (j γ') = X.M.π (j γ) → cy p ℚ _ (X.M.π (j γ)) = 1 → T (j γ' * (j γ)⁻¹)
end
def ExistsFunctionFieldModel : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω], p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → ∃ X j, ArisesFromFunctionField (p := p) (t := t) X j
variable (p : ℕ) [Fact p.Prime]
def ExistsLocalCuspMovingPair : Prop := ForallSectionsWithPadicPoint p fun _ _ _ t _ V e x => ¬ IsOfFinOrder x → ∀ X j, ArisesFromFunctionField (p := p) (t := t) X j → ∃ g ∈ LocalGaloisElements t V e, ∃ h ∈ LocalGaloisElements t V e, X.AreCuspMovingPair (j g) (j h)
def SectionComparisonAtPlace : Prop := ForallSectionsWithPadicPoint p fun _ _ _ t S V e x => ∀ X j S', ArisesFromFunctionField (p := p) (t := t) X j → (IsAlmostUnramifiedSectionPreimage p t S' ∧ LocalGaloisElements t V e ⊆ S' ∨ IsAlgebraic ℚ x ∧ ∀ γ, γ ∈ S' ↔ ∀ y ∈ V, γ y ∈ V) → ∀ g ∈ LocalGaloisElements t V e, ∀ h ∈ LocalGaloisElements t V e, X.AreCuspMovingPair (j g) (j h) →
  ∃ᶠ β in atTop, ∀ᶠ m in atTop, ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → X.SquaresOfActionsDoNotCommute ψ (j g) (j h) → IsNearSubgroup X j S S' fun n => ∃ c : ℂ_[p], X.LiftActsBy ψ n (c • 1)
def AlgebraicPointRationality : Prop := ForallSectionsWithPadicPoint p fun _ _ _ t S V _ x => IsAlgebraic ℚ x → ∀ X j S', ArisesFromFunctionField (p := p) (t := t) X j → (∀ γ, γ ∈ S' ↔ ∀ y ∈ V, γ y ∈ V) → IsNearSubgroup X j S S' (· ∈ X.K2) → ∃ q : ℚ, x = q
def RationalPointSection : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] V e (q : ℚ) S', p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsPadicPlaceAtPoint (p := p) t V e q → (∀ γ, γ ∈ S' ↔ ∀ y ∈ V, γ y ∈ V) → IsAlmostUnramifiedSectionPreimage p t (S' ⊔ ThricePuncturedProPKernel p t)
def NearSectionsComparison : Prop := ForallSectionsWithPadicPoint p fun _ _ _ t S V e _ => ∀ X j S', ArisesFromFunctionField (p := p) (t := t) X j → IsAlmostUnramifiedSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S' → IsNearSubgroup X j S S' (· ∈ X.K2) → S' = S
def FrequentSlopeSolutions : Prop := ∀ x : ℚ_[p], x ≠ 0 → x ≠ 1 → ∃ᶠ β : ℕ in atTop, ∃ z w : ℚ_[p], z * w = x ∧ β * (z + w) = β * (1 + x) + 1 - x ∧ z ≠ 1 ∧ w ≠ 1 ∧ ‖z ^ β * (z - x) * (w - 1)‖ ≠ ‖w ^ β * (w - x) * (z - 1)‖
def OpenSubgroupToKernel : Prop := ∀ (G C : Type) [Group G] [Field C] [IsAlgClosed C] [CharZero C] (r : G →* GL (Fin 2) C) (D : Subgroup G), ∀ a ∈ D, ∀ b ∈ D, ¬ Commute (r a ^ 2) (r b ^ 2) →
  (∀ v ≠ 0, ∃ g ∈ D, ∀ c : C, (r g).1.mulVec v ≠ c • v) → ∀ U : Subgroup G, U.Normal → ¬ U ≤ (Subgroup.center _).comap r → (∀ Y, (∀ g ∈ U, Commute Y (r g).1) → ∃ c : C, Y = c • 1) ∧
    ∀ (r' : G →* GL (Fin 2) C) Y, (∀ g ∈ D, r' g = r g) → (∀ g, (r' g).det = (r g).det) → (∀ g ∈ U, r' g * Y = Y * r g) → ∀ g, r' g * (r g)⁻¹ ∈ Subgroup.center _
def MovingPointImplications₂ : Prop := (P0 → ScalarsOnManyMembers ∧ CuspMovingPairOnSlopeCharacters) ∧ (HigherStepsStatement → NearSectionsComparison p) ∧ (ExistsFunctionFieldModel → RationalPointSection p) ∧ (RationalPointSection p → RationalPointsAreMembers p) ∧ (ExistsFunctionFieldModel → P0 → ScalarsOnManyMembers → CuspMovingPairOnSlopeCharacters → ExistsLocalCuspMovingPair p → SectionComparisonAtPlace p → AlgebraicPointRationality p → RationalPointSection p → NearSectionsComparison p → R1 p ∧ R2 p)
end ProPGrothendieck.FourPuncturedLine

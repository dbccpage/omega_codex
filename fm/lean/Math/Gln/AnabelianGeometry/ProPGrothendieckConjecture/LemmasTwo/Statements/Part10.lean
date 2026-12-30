import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicFibreExtension

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def ForallCuspPreservingActions (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], CuspidalExtension.ProPSurfaceGroup p g n P → (P →ₜ* E) → (E →ₜ* (Ω ≃ₐ[K] Ω)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (j : P →ₜ* E) (π : E →ₜ* (Ω ≃ₐ[K] Ω)), p ≠ 2 → 2 ≤ 2 * g + n → Injective j → Surjective π → (∀ e, π e = 1 ↔ ∃ q, j q = e) → (∀ e, ∀ x ∈ ⋃₀ CuspGroups₄ S, e * j x * e⁻¹ ∈ j '' ⋃₀ CuspGroups₄ S) → T p g (n + 1) K Ω P E S j π
def N4 (h : ℕ) : Prop := ForallCuspPreservingActions fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ S j π => g = h → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom ↔ NormalizerActionClause p (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom)
def X0 : Prop := ForallCuspPreservingActions fun p _ g n K Ω P E _ _ _ _ _ _ _ S j π => ∃ (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ) (X : Mx η g n P E), Continuous η ∧ X.S = S ∧ X.j = j ∧ X.π = π
def FirstExponentClaim : Prop := ForallCuspPreservingActions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ S j π => (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom → NormalizerActionClause p (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom) ∧
  (NormalizerActionClause p (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom → LayerCohomologyPowerIsMotivic p (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom)
section
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ)
def nm (ι : PadicAlgCl p →+* ℂ) (u : ℤ_[p]ˣ) : ℝ := ‖ι (algebraMap ℚ_[p] _ (u : ℤ_[p]))‖
def IsTrivialOrChiOnInertia : Prop := ∀ ι, ∃ m ≤ 1, ∀ᶠ z in 𝓝 1, z ∈ PairsOverPlace (MonoidHom.id _) ι → z.2 ∈ padicInertiaSubgroup p → η z.1 = cy p K Ω z.1 ^ m
def DominatesAtConjugates : Prop := ∀ (T : Finset (RingAut Ω)), ∀ U ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω), ∃ ι g, 1 < nm ι (cyclotomicCharacter Ω p g) ∧ ∀ τ ∈ T, ∃ σ ∈ U, σ.toRingEquiv = τ * g * τ⁻¹ ∧ nm ι (cyclotomicCharacter Ω p g) ≤ nm ι (η σ)
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], ((Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ) → Prop → Prop) : Prop := ForallCuspPreservingActions fun p _ g n K Ω P E _ _ _ _ _ _ _ S j π =>
  ∀ (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ) (X : Mx η g n P E), Continuous η → X.S = S → X.j = j → X.π = π → LayerCohomologyPowerIsMotivic p (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom → T p g K Ω η (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom)
def LocalExponentClaim : Prop := W.ForallLocalGaloisExtensions fun p _ P E _ _ _ _ _ j κ r => ∀ g n (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (η : E → ℤ_[p]ˣ), 2 ≤ 2 * g + n → r.ker = j.range → (∀ e, S.HasCuspExponent (κ e) (η e)) →
  (∀ O : OpenSubgroup P, W.HasWeightsZeroOneKilling κ r O.toSubgroup (⋃₀ CuspGroups₄ S)) → ∃ m ≤ 1, ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → η e = padicCyclotomicChar (r e) ^ m
def SecondExponentClaim : Prop := AV fun _ _ _ _ _ _ _ _ η _ => IsTrivialOrChiOnInertia η
def CompleteCurveWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Ω' Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  (r : ℕ) (C : Fin (r + 1) → IntermediateField Ω Ω') (π : Γ →* Ω ≃ₐ[K] Ω) (σ : Γ →* Equiv.Perm (Fin (r + 1))) (a : Γ → Fin (r + 1) → RingAut Ω') (ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)) (T : Finset (RingAut Ω)), Continuous π →
  IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) → (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) → (∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e)) → ∀ U ∈ 𝓝 (1 : Γ),
  ∃ ι g, 1 < nm ι (cyclotomicCharacter Ω p g) ∧ ∀ τ ∈ T, ∃ e ∈ U, (π e).toRingEquiv = τ * g * τ⁻¹ ∧ ∀ α : PadicAlgCl p, (ρ e).HasEigenvalue α → ‖ι α‖ ^ 2 * nm ι (cyclotomicCharacter Ω p g) ≤ 1
def ThirdExponentClaim : Prop := AV fun _ _ _ _ _ _ _ _ η _ => DominatesAtConjugates η
def EtaNormClaim : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ), p ≠ 2 → Continuous η → IsTrivialOrChiOnInertia η → DominatesAtConjugates η → ∀ᶠ σ in 𝓝 1, η σ = cy p K Ω σ
def ExponentDescent : Prop := AV fun p _ g K Ω _ _ _ η c => (∀ᶠ σ in 𝓝 1, η σ = cy p K Ω σ) → N2 g → c
theorem n4_of {h : ℕ} (x0 : X0) (xl : FirstExponentClaim) (xh : SecondExponentClaim) (xw : ThirdExponentClaim) (xa : EtaNormClaim) (xg : ExponentDescent) (n2 : N2 h) : N4 h := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ S j π a b c d e f o
  obtain ⟨η, X, h1, h2, h3, h4⟩ := x0 p g n K Ω P E S j π a b c d e f
  have l := xl p g n K Ω P E S j π a b c d e f
  exact ⟨l.1, fun m => xg p g n K Ω P E S j π a b c d e f η X h1 h2 h3 h4 (l.2 m) (xa p K Ω η a h1 (xh p g n K Ω P E S j π a b c d e f η X h1 h2 h3 h4 (l.2 m))
    (xw p g n K Ω P E S j π a b c d e f η X h1 h2 h3 h4 (l.2 m))) (o ▸ n2)⟩
def M4 : Prop := ∀ q h : ℕ, q.Prime → q ≠ 2 → h ≤ 1 → ¬ ForallCuspPreservingActions fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ S j π => p = q → g = h → ¬ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ S) j.toMonoidHom π.toMonoidHom
def OfX : Prop := (QuotientCurves → X0 → FirstExponentClaim) ∧ (LocalExponentClaim → SecondExponentClaim) ∧ (MarkedExtensions₂.WK → CompleteCurveWeights) ∧ (CompleteCurveWeights → ThirdExponentClaim) ∧ (MeasureValuedCocycles.CyclotomicArithmeticCondition → EtaNormClaim) ∧ (SurfaceActionLimitTower.SubPadicHyperbolicFibreCriterion → ExponentDescent)
end ProPGrothendieck.MotivicMarkedExtensions.X

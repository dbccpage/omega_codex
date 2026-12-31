import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] (χ ψ : V →* R)
def IsTracePowerOverDet (k : V → V) (γ : R) : Prop := ∃ A, IsActionOnCohomology ψ k A ∧ γ * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank R (TwistedFirstCohomology ψ)
def HasInvariantCupProductPrimitives (N : Set (V → V)) : Prop := ∃ (d : R) (S : ContinuousTwistedCocycles ψ →ₗ[R] ContinuousTwistedCocycles χ →ₗ[R] V → R), d ≠ 0 ∧ ∀ v c, Continuous (S v c) ∧ (∀ x y, S v c (x * y) = S v c x + ψ x * χ x * S v c y + d * v.1 x * χ x * c.1 y) ∧
  ∀ y ∈ commutator V, (c.1 = ⇑χ - 1 → S v c y = d * v.1 y) ∧ ∀ k ∈ N, ∀ (v' : ContinuousTwistedCocycles ψ) (c' : ContinuousTwistedCocycles χ), v'.1 = v.1 ∘ k → c'.1 = c.1 ∘ k → S v' c' y = S v c (k y)
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def CommutatorTracesDetectTranslation (ζ : O →* ℂ_[p]) : Prop := ∃ (ψ : O →* ℂ_[p]) (N : Subgroup (Equiv.Perm O)) (A : _) (B : _), Continuous ψ ∧ ψ ≠ 1 ∧ ψ * ζ ≠ 1 ∧ (∀ k ∈ N, ⇑k ∈ HomologyTrivialStabilizer₂ p G O) ∧ ∃ k ∈ ⁅N, N⁆, IsActionOnCohomology ψ k A ∧ IsActionOnCohomology (ψ * ζ) k B ∧
  LinearMap.trace _ _ A ≠ LinearMap.trace _ _ B
def DetectsOrderPTranslations : Prop := ∀ ζ : O →* ℂ_[p], Continuous ζ → ζ ≠ 1 → ζ ^ p = 1 → CommutatorTracesDetectTranslation p G O ζ
def R2 : Prop := ∃ (ψ : Fin 2 → O →* DualNumber ℂ_[p]) (k : Fin 2 → O → O) (γ : Matrix (Fin 2) (Fin 2) (DualNumber ℂ_[p])), (∀ i, Continuous (ψ i) ∧ k i ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ j, IsTracePowerOverDet (ψ i) (k j) (γ i j)) ∧
  (∀ y, (ψ 0 y).fst = (ψ 1 y).fst) ∧ (∃ y, (ψ 0 y).fst ≠ 1) ∧ (γ.map (·.snd)).det ≠ 0
def LiesInFrattiniSubgroup : Prop := ∀ f : Q →* Multiplicative (ZMod p), Continuous f → O ≤ f.ker
def HasIrreducibleCharacteristicLayer : Prop := ∃ O : Subgroup Q, IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p G O ∧ R2 p G O ∧ (LiesInFrattiniSubgroup p O ∨ DetectsOrderPTranslations p G O)
end
def ForallExtensionGenusDimension (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → Prop → Prop → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b → T g (Algebra.trdeg K F) (HasIrreducibleCharacteristicLayer p {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π)
def IO : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForallExtensionGenusDimension p K fun _ _ s c => s → c
def TraceDeterminantExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallExtensionGenusDimension p ℚ_[p] fun g t s _ => g = r → t = d → ¬ s
def NormalSubgroupsSpanEqually : Prop := ∀ (p : ℕ) [Fact p.Prime] (I K N : Type) [Finite I] [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] [Group N] r (ρ : N →* Matrix (Fin r) (Fin r) K)
  (d : K) (a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (M : Subgroup N), p ≠ 2 → d ≠ 0 → (∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order) →
  Submodule.span K (Set.range ρ) = ⊤ → M = commutator N ∨ (∃ (_ : TopologicalSpace N) (_ : IsTopologicalGroup N) (_ : CompactSpace N) (e : ℕ) (τ : N →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous τ ∧ M = τ.ker ∧
    ∀ k, Continuous (a · k)) → Submodule.span K (ρ '' M) = ⊤
def B1 : Prop := ∀ (K N I : Type) [Field K] [Monoid N] [Fintype I] r (ρ : I → N →* Matrix (Fin r) (Fin r) K) (D : I → N → Matrix (Fin r) (Fin r) K), Submodule.span K (Set.range fun u i => ρ i u) = ⊤ →
  (∀ i u v, D i (u * v) = D i u * ρ i v + ρ i u * D i v) → (∀ u, ∑ i, (D i u).trace = 0) → ∀ i, ∃ Z, ∀ u, D i u = Z * ρ i u - ρ i u * Z
def LinkedBlocksStatement : Prop := ∀ (K L N I : Type) [Field K] [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L] [Monoid N] [Fintype I] [DecidableEq I] r (ρ : N →* Matrix (Fin r × I) (Fin r × I) (PowerSeries K))
  (σ : N → I → Matrix (Fin r) (Fin r) K), (∀ u, (ρ u).map PowerSeries.constantCoeff = blockDiagonal (σ u)) → Submodule.span K (Set.range σ) = ⊤ →
  (∀ i j, Relation.ReflTransGen (fun i j => ∀ Z, ∃ u, (of fun a b => PowerSeries.coeff 1 (ρ u (a, i) (b, j))) ≠ Z * σ u j - σ u i * Z) i j) → Submodule.span L (Set.range fun u => (ρ u).map (algebraMap _ L)) = ⊤
def CompleteDVRSeriesStatement : Prop := ∀ (A I : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Finite I], UniqueFactorizationMonoid (MvPowerSeries I A)
def TorsionPointsOffHypersurfaceGenerate : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Finite I] (g : MvPowerSeries I ℤ_[p]), g ≠ 0 → ∀ᶠ n in Filter.atTop, Subgroup.closure {z : I → rootsOfUnity (p ^ n) ℂ_[p] | ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p],
  Continuous ev ∧ (∀ i, 1 + ev (X i) = (z i).1) ∧ ev g ≠ 0} = ⊤
def ForallCompactLayerPair (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ _ : Subgroup (MulAut Q)) (O _ : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → Prop) : Prop :=
  ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) M O O' h x χ, (Continuous fun z : E × Q => κ z.1 z.2) → G = κ.range → IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → IsUniversalSurfaceCharacter x χ →
    (∀ k, k ∈ M ↔ k ∈ G ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O' l → l ∘ k = l) → ActsIrreduciblyOnLayer p ((↑) '' (G : Set (MulAut Q))) O → T p Q G M O O' h x χ
abbrev cs {Q : Type} [Group Q] (G : Subgroup (MulAut Q)) : Set (Q → Q) := (↑) '' (G : Set (MulAut Q))
def R1 : Prop := ForallCompactLayerPair fun p _ _ _ _ G M O _ _ x χ => SurfaceGramDetNeZero (cs M) x χ ∧ SurfaceGramDetNeZero (cs ⁅M, M⁆) x χ ∧ (R2 p (cs G) O → R2 p (cs M) O)
def TranslateGramDetNeZero : Prop := ForallCompactLayerPair fun p _ _ _ _ G M O _ h x χ => DetectsOrderPTranslations p (cs G) O → ∀ (I : Type) [Fintype I] (ψ : I → O →* ℂ_[p]) (ev : I → SurfacePowerSeriesRing p h →+* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) n, ψ.Injective →
  (∀ i, ψ i ^ p ^ n = 1 ∧ Continuous (ψ i) ∧ Continuous (ev i) ∧ ∀ j, ev i (1 + X j) = C (ψ i (x j)) * (1 + X j)) → ∃ (k : Fin (Fintype.card I * (2 * h - 2) ^ 2) → O → O) (t : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, k i ∈ HomologyTrivialStabilizer₂ p (cs M) O) ∧
    (∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ (∑ i, t.map (ev i)).det ≠ 0
def ForallSurfaceCharacterPair (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → Prop → Prop) : Prop := ForallSurfaceLayer fun p _ Q _ _ G O h x χ =>
  ∀ χ₁ χ₂ : O →* MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p], Continuous χ₁ → Continuous χ₂ → (∀ i, χ₁ (x i) = 1 + X (i, true) ∧ χ₂ (x i) = 1 + X (i, false)) → T p Q G O h x χ (HasInvariantCupProductPrimitives χ₁ χ₂ (HomologyTrivialStabilizer₂ p G O))
def F2 : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h x χ => ∀ y, ∃ (α : _ → SurfacePowerSeriesRing p h) (β : Matrix _ _ (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])), ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (e : _ →+* R) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
  c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j)
def F3 : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h x χ => ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p] →+* R) (e₁ e₂ : SurfacePowerSeriesRing p h →+* R) (v c : O → R) (w : _ → R),
  Continuous e → Continuous e₁ → Continuous e₂ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i)) → c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) →
  ((∃ b : O → R, Continuous b ∧ (∀ s t, b (s * t) = b s + e₂ (χ s) * e₁ (χ s) * b t + v s * e₁ (χ s) * c t) ∧ b ∘ x = w) ↔
    ∀ M : _ → GL (Fin 3) R, (∀ i, (M i).1 = !![e₂ (1 + X i) * e₁ (1 + X i), v (x i) * e₁ (1 + X i), w i; 0, e₁ (1 + X i), c (x i); 0, 0, 1]) → rel (M ∘ .inl) (M ∘ .inr) = 1)
def SurfaceRankInPowerSeriesRing : Prop := ForallSurfaceLayer fun p _ _ _ _ G O h x χ => ∀ G' ⊆ G, R2 p G' O ↔ ∃ (k : Fin 2 → O → O) (γ : Fin 2 → SurfacePowerSeriesRing p h) (i : Fin 2 → _), (∀ j, k j ∈ HomologyTrivialStabilizer₂ p G' O ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ (k j) J t δ ∧ γ j * δ = t ^ (2 * h - 2)) ∧
  (of fun a b => pderiv (R := ℤ_[p]) (i a) (γ b)).det ≠ 0
def Y1 : Prop := ForallSurfaceCharacterPair fun p _ _ _ _ G O _ _ _ s => ActsIrreduciblyOnLayer p G O → R2 p G O → ¬ s
def Y2 : Prop := ForallSurfaceCharacterPair fun p _ _ _ _ G O h x χ s => ¬ s → ∃ g : SurfacePowerSeriesRing p h, g ≠ 0 ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) (ψ' : O →* ℂ_[p]) (χ' ψ : O →* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) n, Continuous ev → ev g ≠ 0 → Continuous χ' → ψ' ^ p ^ n = 1 → ψ ^ p ^ n = 1 →
  (∀ i, χ' (x i) = C (ψ' (x i)) * (1 + X i)) → (∀ y, ψ y = C (ev (χ y))) → ¬ HasInvariantCupProductPrimitives χ' ψ (HomologyTrivialStabilizer₂ p G O)
def AbelianQuotientLayerCocycles : Prop := ∀ (V R : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (U : Subgroup V) [U.Normal] (I : Type) [Fintype I] (χ : V →* R) (ψ : I → V →* R) (m : Rˣ),
  IsOpen (U : Set V) → Continuous χ → (m : R) = U.index → U.index ≠ 0 → (∀ i, U ≤ (ψ i).ker) → (∀ y, (y ∈ U → ∑ i, ψ i y = m) ∧ (y ∉ U → ∑ i, ψ i y = 0)) → ∀ c ∈ ContinuousTwistedCocycles (χ.comp U.subtype),
    ∃ b : I → V → R, (∀ i, b i ∈ ContinuousTwistedCocycles (χ * ψ i)) ∧ ∃ a, ∀ y : U, c y = ∑ i, b i y + a * (χ y - 1)
def ForallCompactLayerPairWithNat (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O _ : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → ℕ → Prop) : Prop := ForallCompactLayerPair fun p _ Q _ _ G _ O O' h x χ =>
  ∀ n, (∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) → DetectsOrderPTranslations p (cs G) O → R2 p (cs G) O → T p Q (cs G) O O' h x χ n
def G3 : Prop := ForallCompactLayerPairWithNat fun p _ _ _ _ G O O' h x _ n => Subgroup.closure {z : _ → rootsOfUnity (p ^ n) ℂ_[p] | ∀ (ψ' : O →* ℂ_[p]) (χ' ψ : O →* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)), Continuous χ' → Continuous ψ → ψ' ^ p ^ n = 1 →
  (∀ i, χ' (x i) = C (ψ' (x i)) * (1 + X i) ∧ ψ (x i) = C ((z i).1 : ℂ_[p])) → ¬ HasInvariantCupProductPrimitives χ' ψ (HomologyTrivialStabilizer₂ p G O)} = ⊤ → ActsIrreduciblyOnLayer p G O'
def G4 : Prop := ForallCompactLayerPairWithNat fun p _ _ _ _ G _ O' _ _ _ _ => R2 p G O'
def T2 : Prop := ForallCompactLayerPair fun p _ _ _ _ G _ O _ _ _ _ => LiesInFrattiniSubgroup p O → DetectsOrderPTranslations p (cs G) O
def CofinalIrreducibilityCriterion : Prop := ForallCompactLayerPair fun p _ _ _ _ G _ O _ _ _ _ => R2 p (cs G) O → LiesInFrattiniSubgroup p O ∨ DetectsOrderPTranslations p (cs G) O → IrreducibleOnCofinalLayers p (cs G)
def OfO : Prop := (NormalSubgroupsSpanEqually → B1 → SurfaceRankInPowerSeriesRing → R1) ∧ (R1 → TranslateGramDetNeZero) ∧ (F2 → F3 → (SurfaceRankInPowerSeriesRing → Y1) ∧ Y2 ∧ (LinkedBlocksStatement → AbelianQuotientLayerCocycles → TranslateGramDetNeZero → G3)) ∧ (B1 → AbelianQuotientLayerCocycles → SurfaceRankInPowerSeriesRing → R1 → TranslateGramDetNeZero → G4) ∧ (CompleteDVRSeriesStatement → R1 → T2) ∧ (TorsionPointsOffHypersurfaceGenerate → Y1 → Y2 → G3 → G4 → T2 → CofinalIrreducibilityCriterion) ∧ (CofinalIrreducibilityCriterion → IrreducibleLayersCriterion → IO) ∧ (SurfaceRankInPowerSeriesRing → IrreducibleLayersCriterion → TraceDeterminantExample)
end ProPGrothendieck.IR

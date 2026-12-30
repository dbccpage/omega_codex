import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
abbrev FreeGeneratorIndex (h : ℕ) : Type := Fin (h + 1)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def IsFreeProPRankAtLeastThree {h : ℕ} (x : FreeGeneratorIndex h → Q) : Prop := 2 ≤ h ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = α
def IsOpenAndStable : Prop := IsOpen (O : Set Q) ∧ ∀ k ∈ G, ∀ y ∈ O, k y ∈ O
abbrev FreePowerSeriesRing (h : ℕ) : Type := MvPowerSeries (FreeGeneratorIndex h) ℤ_[p]
variable {p O} {h : ℕ} (x : FreeGeneratorIndex h → O) (χ : O →* FreePowerSeriesRing p h)
def IsUniversalFreeCharacter : Prop := IsOpen (O : Set Q) ∧ IsFreeProPRankAtLeastThree p x ∧ Continuous χ ∧ ∀ i, χ (x i) = 1 + X i
def IsFreeFoxVector (y : O) (α : FreeGeneratorIndex h → FreePowerSeriesRing p h) : Prop := ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev →
  ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (α i) * c (x i)
def IsFreeFoxMatrix (k : O → O) (J : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) (FreePowerSeriesRing p h)) (t δ : FreePowerSeriesRing p h) : Prop := (∀ i, IsFreeFoxVector x χ (k (x i)) (J i)) ∧ J.map constantCoeff = 1 ∧ t = J.trace - 1 ∧ δ = J.det
def FreeGramDetNeZero : Prop := ∃ (k : Fin (h ^ 2) → O → O) (t : Matrix _ _ (FreePowerSeriesRing p h)), (∀ i, k i ∈ HomologyTrivialStabilizer₂ p G O) ∧ (∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ t.det ≠ 0
end
def ForallFreeGroupAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g (a : FreeGeneratorIndex g → Q) (G : Subgroup (MulAut Q)), p ≠ 2 → ProP p Q → IsFreeProPRankAtLeastThree p a → MulAut.conj.range ≤ G → (∀ k ∈ G, Continuous k) → T p Q G
def ForallFreeLayer (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O : Subgroup Q) (h : ℕ), (FreeGeneratorIndex h → O) → (O →* FreePowerSeriesRing p h) → Prop) : Prop :=
  ForallFreeGroupAutomorphisms fun p _ Q _ _ _ G => ∀ O h x χ, IsOpenAndStable (cs G) O → IsUniversalFreeCharacter x χ → T p Q ((↑) '' (G : Set (MulAut Q))) O h x χ
def UV : Prop := ForallFreeGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ (h : ℕ) (x : _ → O) (χ : O →* FreePowerSeriesRing p h), IsUniversalFreeCharacter x χ
def FX : Prop := ForallFreeLayer fun p _ _ _ _ _ O h x χ => (∀ y, ∃ α, IsFreeFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) ∧ (∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev →
  ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w) ∧ (∀ ψ : O →* DualNumber ℂ_[p], Continuous ψ → ∃ ev : FreePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ) ∧
  ∀ (I : Type) [Finite I] (ψ : O →* MvPowerSeries I ℤ_[p]), Continuous ψ → (∀ y, constantCoeff (ψ y) = 1) → ∃! ev : FreePowerSeriesRing p h →+* _, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ
def FreeFoxMatrixStatement : Prop := ForallFreeLayer fun p _ _ _ _ G O h x χ => ∀ k ∈ HomologyTrivialStabilizer₂ p G O, (∃ J t δ, IsFreeFoxMatrix x χ k J t δ) ∧ ∀ J t δ, IsFreeFoxMatrix x χ k J t δ → ∀ (R : Type) [CommRing R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (ev : FreePowerSeriesRing p h →+* R) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) → Nonempty (Module.Basis (Fin h) R (TwistedFirstCohomology ψ)) ∧ ∃ A, IsActionOnCohomology ψ k A ∧ LinearMap.trace _ _ A = ev t ∧ LinearMap.det A = ev δ
def FreeIrreducibleIffGram : Prop := ForallFreeLayer fun p _ _ _ _ G O _ x χ => ActsIrreduciblyOnLayer p G O ↔ FreeGramDetNeZero G x χ
def FreeDirectionsInSeriesRing : Prop := ForallFreeLayer fun p _ Q _ _ G O h x χ => ∀ (y : O) (l : Q → ℂ_[p]), χ y ≠ 1 → IsZeroExtendedHom O (Set.indicator O l) → (IsTraceRatioConstantAlong p G O (IsFiniteOrderCharNontrivialAt p y) l ↔ IsTraceRatioConstantAlong p G O (fun _ => True) l) ∧ (IsTraceRatioConstantAlong p G O (fun _ => True) l ↔ ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ J t δ γ d,
  IsFreeFoxMatrix x χ k J t δ → γ * δ = t ^ h → ∑ i, l (x i) * zC p (d i * coeff d γ + (d i + 1) * coeff (d + .single i 1) γ) = 0) ∧
  ∀ c ∈ G, IsTraceRatioConstantAlong p G O (fun _ => True) l → IsTraceRatioConstantAlong p G O (fun _ => True) (l ∘ c)
def FreeFoxMatrixProducts : Prop := ForallFreeLayer fun p _ Q _ _ G O h x χ => 2 ≤ h ∧ (∀ y : O, (χ y = 1 ↔ y ∈ closure (commutator O : Set O)) ∧ (χ y = 1 ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = 1) ∧ (χ y = 1 ↔ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l y = 0)) ∧
  ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ k' ∈ HomologyTrivialStabilizer₂ p G O, k ∘ k' ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ J t δ J' t' δ' J'' t'' δ'', IsFreeFoxMatrix x χ k J t δ → IsFreeFoxMatrix x χ k' J' t' δ' → IsFreeFoxMatrix x χ (k ∘ k') J'' t'' δ'' → J *ᵥ X = X ∧ J'' = J' * J
def ForallCompactFreeLayerPair (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ _ : Subgroup (MulAut Q)) (O _ : Subgroup Q) (h : ℕ), (FreeGeneratorIndex h → O) → (O →* FreePowerSeriesRing p h) → Prop) : Prop :=
  ForallFreeGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) e (τ : E →* Matrix (Fin e) (Fin e) ℤ_[p]) M O O' h x χ, Continuous τ → (Continuous fun z : E × Q => κ z.1 z.2) → G = κ.range → IsOpenAndStable (cs G) O → IsOpenAndStable (cs G) O' → O' ≤ O → IsUniversalFreeCharacter x χ →
    (∀ k, k ∈ M ↔ k ∈ τ.ker.map κ ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O' l → l ∘ k = l) → ActsIrreduciblyOnLayer p ((↑) '' (G : Set (MulAut Q))) O → T p Q G M O O' h x χ
def R1 : Prop := ForallCompactFreeLayerPair fun _ _ _ _ _ _ M _ _ _ x χ => FreeGramDetNeZero (cs M) x χ ∧ FreeGramDetNeZero (cs ⁅M, M⁆) x χ
def FreeTranslateGramDetStatement : Prop := ForallCompactFreeLayerPair fun p _ _ _ _ G M O _ h x χ => DetectsOrderPTranslations p (cs G) O → ∀ (I : Type) [Fintype I] (ψ : I → O →* ℂ_[p]) (ev : I → FreePowerSeriesRing p h →+* SurfaceGroupOuterActions.PS p (FreeGeneratorIndex h)) n, ψ.Injective →
  (∀ i, ψ i ^ p ^ n = 1 ∧ Continuous (ψ i) ∧ Continuous (ev i) ∧ ∀ j, ev i (1 + X j) = C (ψ i (x j)) * (1 + X j)) → ∃ (k : Fin (Fintype.card I * h ^ 2) → O → O) (t : Matrix _ _ (FreePowerSeriesRing p h)), (∀ i, k i ∈ HomologyTrivialStabilizer₂ p (cs ⁅M, M⁆) O) ∧
    (∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ (∑ i, t.map (ev i)).det ≠ 0
def ForallFreeCharacterPair (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O : Subgroup Q) (h : ℕ), (FreeGeneratorIndex h → O) → (O →* FreePowerSeriesRing p h) → Prop → Prop) : Prop := ForallFreeLayer fun p _ Q _ _ G O h x χ =>
  ∀ χ₁ χ₂ : O →* MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p], Continuous χ₁ → Continuous χ₂ → (∀ i, χ₁ (x i) = 1 + X (i, true) ∧ χ₂ (x i) = 1 + X (i, false)) → T p Q G O h x χ (HasInvariantCupProductPrimitives χ₁ χ₂ (HomologyTrivialStabilizer₂ p G O))
def F2 : Prop := ForallFreeLayer fun p _ _ _ _ _ O h x χ => ∀ y, ∃ (α : _ → FreePowerSeriesRing p h) (β : Matrix _ _ (MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p])), ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (e : _ →+* R) (e₁ e₂ e₃ : FreePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
  c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j)
def F3 : Prop := ForallFreeLayer fun p _ _ _ _ _ O h x χ => ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : MvPowerSeries (FreeGeneratorIndex h × Bool) ℤ_[p] →+* R) (e₁ e₂ : FreePowerSeriesRing p h →+* R) (v c : O → R) (w : _ → R),
  Continuous e → Continuous e₁ → Continuous e₂ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i)) → c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) →
  ∃ b : O → R, Continuous b ∧ (∀ s t, b (s * t) = b s + e₂ (χ s) * e₁ (χ s) * b t + v s * e₁ (χ s) * c t) ∧ b ∘ x = w
def FreeRankInPowerSeriesRing : Prop := ForallFreeLayer fun p _ _ _ _ G O h x χ => ∀ G' ⊆ G, R2 p G' O ↔ ∃ (k : Fin 2 → O → O) (γ : Fin 2 → FreePowerSeriesRing p h) (i : Fin 2 → _), (∀ j, k j ∈ HomologyTrivialStabilizer₂ p G' O ∧ ∃ J t δ, IsFreeFoxMatrix x χ (k j) J t δ ∧ γ j * δ = t ^ h) ∧
  (of fun a b => pderiv (R := ℤ_[p]) (i a) (γ b)).det ≠ 0
def Y1 : Prop := ForallFreeCharacterPair fun p _ _ _ _ G O _ _ _ s => ActsIrreduciblyOnLayer p G O → R2 p G O → ¬ s
def Y2 : Prop := ForallFreeCharacterPair fun p _ _ _ _ G O h x χ s => ¬ s → ∃ g : FreePowerSeriesRing p h, g ≠ 0 ∧ ∀ (ev : FreePowerSeriesRing p h →+* ℂ_[p]) (ψ' : O →* ℂ_[p]) (χ' ψ : O →* SurfaceGroupOuterActions.PS p (FreeGeneratorIndex h)) n, Continuous ev → ev g ≠ 0 → Continuous χ' → ψ' ^ p ^ n = 1 → ψ ^ p ^ n = 1 →
  (∀ i, χ' (x i) = C (ψ' (x i)) * (1 + X i)) → (∀ y, ψ y = C (ev (χ y))) → ¬ HasInvariantCupProductPrimitives χ' ψ (HomologyTrivialStabilizer₂ p G O)
def ForallCompactFreeLayerPairWithNat (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Set (Q → Q)) (O _ : Subgroup Q) (h : ℕ), (FreeGeneratorIndex h → O) → (O →* FreePowerSeriesRing p h) → ℕ → Prop) : Prop := ForallCompactFreeLayerPair fun p _ Q _ _ G _ O O' h x χ =>
  ∀ n, (∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) → DetectsOrderPTranslations p (cs G) O → R2 p (cs G) O → T p Q (cs G) O O' h x χ n
def G3 : Prop := ForallCompactFreeLayerPairWithNat fun p _ _ _ _ G O O' h x _ n => Subgroup.closure {z : _ → rootsOfUnity (p ^ n) ℂ_[p] | ∀ (ψ' : O →* ℂ_[p]) (χ' ψ : O →* SurfaceGroupOuterActions.PS p (FreeGeneratorIndex h)), Continuous χ' → Continuous ψ → ψ' ^ p ^ n = 1 →
  (∀ i, χ' (x i) = C (ψ' (x i)) * (1 + X i) ∧ ψ (x i) = C ((z i).1 : ℂ_[p])) → ¬ HasInvariantCupProductPrimitives χ' ψ (HomologyTrivialStabilizer₂ p G O)} = ⊤ → ActsIrreduciblyOnLayer p G O'
def T2 : Prop := ForallCompactFreeLayerPair fun p _ Q _ _ G _ O _ _ _ _ => ∀ (A : Type) [Group A] (r : A →* MulAut Q) (ι : O →* A), r.range ≤ G → (∀ y, r (ι y) = MulAut.conj y.1) →
  (∀ a, ∃ n, ∀ f : Q → ZMod p, IsZeroExtendedHom O f → f ∘ r (a ^ p ^ n) = f) → (∀ c : A →* Multiplicative (ZMod p), Continuous (c.comp ι) → c.comp ι = 1) → DetectsOrderPTranslations p (cs G) O
def T3 : Prop := ForallCompactFreeLayerPair fun p _ Q _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → IsTraceRatioConstantAlong p (cs G) O (fun _ => True) l → l = 0
def R3 : Prop := ForallCompactFreeLayerPair fun p _ _ _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ¬ HasCommutingPowersOnHomology p (cs G) O → R2 p (cs G) O
def FreeLayerIrreducibilityStatement : Prop := ForallCompactFreeLayerPair fun p _ Q _ _ G _ O _ _ _ _ => DetectsOrderPTranslations p (cs G) O → ¬ HasCommutingPowersOnHomology p (cs G) O → ∀ (B : Set (MulAut Q)) (U : OpenSubgroup Q), (∀ k ∈ B, Continuous k) → IsOpenAndStable ((↑) '' B) O →
  ∃ O₁ ≤ U.toSubgroup, IsOpenAndStable (cs G) O₁ ∧ IsOpenAndStable ((↑) '' B) O₁ ∧ LiesInFrattiniSubgroup p O₁ ∧ ActsIrreduciblyOnLayer p (cs G) O₁ ∧ DetectsOrderPTranslations p (cs G) O₁ ∧ ¬ HasCommutingPowersOnHomology p (cs G) O₁
def OfC : Prop := (FX → FreeFoxMatrixStatement ∧ FreeFoxMatrixProducts) ∧ (UV → FX → FreeFoxMatrixStatement → FreeFoxMatrixProducts → FreeIrreducibleIffGram ∧ FreeDirectionsInSeriesRing ∧ FreeRankInPowerSeriesRing ∧ F2 ∧ F3 ∧ (FreeIrreducibleIffGram → R1 ∧ (R1 → FreeTranslateGramDetStatement ∧ T2 ∧ (FreeDirectionsInSeriesRing → T3 ∧ (FreeRankInPowerSeriesRing → T3 → R3))) ∧ (F2 → F3 → (FreeRankInPowerSeriesRing → Y1) ∧ Y2 ∧ (FreeTranslateGramDetStatement → G3)))) ∧
  (UV → FX → Y1 → Y2 → G3 → T2 → R3 → FreeLayerIrreducibilityStatement)
end ProPGrothendieck.IR.LogKillsPowerClasses

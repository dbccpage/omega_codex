import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (O : Subgroup Q)
variable (p) in
def CharacterSpace₂ : Type := {ψ : Q → ℂ_[p] // NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 ∧ ∀ u ∉ O, ψ u = 0}
def IsBoundedHom (l : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ∀ u ∈ O, ‖l u‖ ≤ 1
def HasMinimalKernel (l : Q → ℂ_[p]) : Prop := ∀ u ∈ O, l u = 0 → ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 m → m u = 0
variable (p) in
def Fr {n : ℕ} (x : Fin n → Q) : Prop := IsOpen (O : Set Q) ∧ (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ ∃ z : Fin n → O, (∀ i, x i = z i) ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a : Fin n → P, ∃! t : O →* P, IsLocallyConstant t ∧ t ∘ z = a
variable {O} (l : Q → ℂ_[p])
def Tr (ψ : CharacterSpace₂ p O) : Prop := ∃ m, ∀ u ∈ O, ψ.1 u ^ p ^ m = 1
def IsExponentialOnLine (n : ℕ) (z : ℂ_[p]) (ψ : CharacterSpace₂ p O) : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u ∈ O, ψ.1 u ^ p ^ (n + 2) = exp (p ^ (n + 2) * z * l u)
def IsAnalyticAlongLineWithGrowth (θ : ℝ) (φ : CharacterSpace₂ p O → ℂ_[p]) : Prop := ∃ c : ℝ, ∀ n : ℕ, ∃ (s : ℕ) (a : Fin s → O) (f : Fin s → ℂ_[p]⟦X⟧) (R M : ℝ), p ^ n < R ∧ (∀ k, Bd R M (f k)) ∧
  ∀ z ψ, IsExponentialOnLine l n z ψ → φ ψ = ∑ k, ψ.1 (a k) * sv (f k) z ∧ ‖φ ψ‖ ≤ c * p ^ (n * θ)
def IsGermAt (ζ : CharacterSpace₂ p O) (φ : CharacterSpace₂ p O → ℂ_[p]) (f : ℂ_[p]⟦X⟧) : Prop := (∃ M, Bd (p : ℝ)⁻¹ M f) ∧ ∀ z (ψ : CharacterSpace₂ p O), ‖z‖ < (p : ℝ)⁻¹ → (∀ u ∈ O, ψ.1 u = ζ.1 u * exp (z * l u)) → φ ψ = sv f z
variable (p O) in
def AnalyticFunctionAlgebra₂ : Subalgebra ℂ_[p] (CharacterSpace₂ p O → ℂ_[p]) := Algebra.adjoin _ {φ | ∀ l, IsBoundedHom O l → IsAnalyticAlongLineWithGrowth l 0 φ}
def HoldsOffThinTorsionSet (R : CharacterSpace₂ p O → Prop) : Prop := ∃ δ ∈ AnalyticFunctionAlgebra₂ p O, δ ≠ 0 ∧ ∀ ζ, Tr ζ → δ ζ ≠ 0 → R ζ
def ExponentialSumRing (L : Set ℂ_[p]) : Subring ℂ_[p]⟦X⟧ := Subring.closure {g | ∀ R : ℝ, ∃ (s : ℕ) (a : Fin s → L) (f : Fin s → ℂ_[p]⟦X⟧) (M : ℝ), (∀ k, Bd R M (f k)) ∧ g = ∑ k, ex (a k).1 * f k}
def ga (σ : padicAbsGaloisGroup p) (f : ℂ_[p]⟦X⟧) : ℂ_[p]⟦X⟧ := rescale (zC p (padicCyclotomicChar σ : ℤ_[p]ˣ)) (.mk fun k => σ • coeff k f)
variable (O) in
def ec {n : ℕ} (x : Fin n → Q) (ψ : Q → ℂ_[p]) (w : Fin n → ℂ_[p]) : Q → ℂ_[p] := Classical.epsilon fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w
end
def AF' (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup Q) (r : ℕ), (Fin (r + 1) → Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] O r x, p ≠ 2 → 1 ≤ r → Fr p O x → T p Q O r x
def CharactersCocyclesFromValues : Prop := AF' fun p _ Q _ _ O r x => (∀ d : Fin (r + 1) → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) ↔ ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d) ∧ (∀ ψ : CharacterSpace₂ p O, ∃ l n z, IsBoundedHom O l ∧ IsExponentialOnLine l n z ψ) ∧ (∃ l, IsBoundedHom (p := p) O l ∧ HasMinimalKernel O l) ∧
  (∀ (ψ : Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w ∧ (∀ u ∈ O, ‖ec O x ψ w u‖ ≤ ‖w‖) ∧ ∀ ψ' c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c → ψ' ∘ x = ψ ∘ x → c ∘ x = w → Set.EqOn ψ' ψ O ∧ Set.EqOn c (ec O x ψ w) O) ∧
  (∀ n : Fin (r + 1) → ℤ_[p], ∃ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i)) ∧ (∀ u ∈ O, ∃ n : Fin (r + 1) → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i))
def FX : Prop := AF' fun p _ Q _ _ O _ x => ∀ l j (n : ℕ), IsBoundedHom O l → ∃ (s : ℕ) (a : Fin s → O) (f : Q → Fin s → ℂ_[p]⟦X⟧) (N : OpenSubgroup Q), N.toSubgroup ≤ O ∧ (∀ k i, ContinuousOn (fun u => coeff i (f u k)) O) ∧
  ∀ u ∈ O, (∀ k, Bd (p ^ (n + 1)) 1 (f u k)) ∧ (u ∈ N → ‖l u‖ * p ^ (n + 2) ≤ 1 ∧ ∀ v ∈ O, f (u * v) = f u + ex (l u) • f v) ∧
    ∀ z (ψ : CharacterSpace₂ p O), IsExponentialOnLine l n z ψ → (u ∈ N → ψ.1 u = exp (z * l u)) ∧ ec O x ψ.1 (Pi.single j 1) u = ∑ k, ψ.1 (a k) * sv (f u k) z
def RingLawsAndGerms : Prop := AF' fun p _ _ _ _ O _ _ => (∀ u, (fun ψ => ψ.1 u) ∈ AnalyticFunctionAlgebra₂ p O) ∧ ∀ l, IsBoundedHom O l → (∀ φ ∈ AnalyticFunctionAlgebra₂ p O, IsAnalyticAlongLineWithGrowth l 0 φ) ∧ ∀ θ (φ : CharacterSpace₂ p O → ℂ_[p]), IsAnalyticAlongLineWithGrowth l θ φ →
  (∀ θ' φ', IsAnalyticAlongLineWithGrowth l θ' φ' → IsAnalyticAlongLineWithGrowth l (θ + θ') (φ * φ') ∧ (θ' ≤ θ → IsAnalyticAlongLineWithGrowth l θ (φ + φ'))) ∧ (∀ i : CharacterSpace₂ p O → CharacterSpace₂ p O, (∀ ψ u, (i ψ).1 u = ψ.1 u⁻¹) → IsAnalyticAlongLineWithGrowth (-l) θ (φ ∘ i)) ∧
  ∀ ζ, Tr ζ → (∃! f, IsGermAt l ζ φ f) ∧ ∀ f, IsGermAt l ζ φ f → f ∈ ExponentialSumRing (l '' O) ∧ coeff 0 f = φ ζ ∧ ∀ φ' f', IsGermAt l ζ φ' f' → IsGermAt l ζ (φ + φ') (f + f') ∧ IsGermAt l ζ (φ * φ') (f * f')
def SmallGrowthVanishing : Prop := AF' fun p _ _ _ _ O _ _ => ∀ l θ (φ : CharacterSpace₂ p O → ℂ_[p]), IsBoundedHom O l → θ < 1 → IsAnalyticAlongLineWithGrowth l θ φ → (∀ ζ, Tr ζ → φ ζ = 0) → ∀ n z ψ, IsExponentialOnLine l n z ψ → φ ψ = 0
open Classical in
def ExponentialRelationSplits : Prop := ∀ (p : ℕ) [Fact p.Prime] (s n : ℕ) (a : Fin s → ℂ_[p]) (f : Fin s → ℂ_[p]⟦X⟧) (R M : ℝ), p ^ n < R → (∀ k, Bd R M (f k)) → ∑ k, ex (a k) * f k = 0 →
  ∀ b, ∑ k with ‖a k - b‖ * p ^ n ≤ 1, ex (a k) * f k = 0
def FreeLineConnected : Prop := AF' fun p _ _ _ _ O _ _ => IsDomain (AnalyticFunctionAlgebra₂ p O) ∧ (¬ HoldsOffThinTorsionSet fun _ : CharacterSpace₂ p O => False) ∧ ∀ l, IsBoundedHom O l → HasMinimalKernel O l → ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, ∀ ζ, Tr ζ → IsGermAt l ζ φ 0 → φ = 0
def TT : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (padicAbsGaloisGroup p)) (b : ℂ_[p]), p ≠ 2 → (∀ i : ℤ, (∀ σ ∈ U, σ • b = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ i * b) → i ≠ 0 → b = 0) ∧
  ∀ a : PadicAlgCl p, (∀ σ ∈ U, ∀ e : ℤ_[p], ‖e‖ < 1 → exp (zC p e) = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) → σ • b - b = a * zC p e) → a = 0
def T2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (r : E →* padicAbsGaloisGroup p) (k : E → ℂ_[p]), p ≠ 2 → Continuous r → IsOpen (r.range : Set (padicAbsGaloisGroup p)) → Continuous k →
  (∀ a b, k (a * b) = k a + zC p (padicCyclotomicChar (r a) : ℤ_[p]ˣ) * r a • k b ∧ (r a = 1 → k a = 0)) → ∃ c, ∀ a, k a = zC p (padicCyclotomicChar (r a) : ℤ_[p]ˣ) * r a • c - c
def L1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : OpenSubgroup (padicAbsGaloisGroup p)) (L : AddSubgroup ℂ_[p]) (f g : ℂ_[p]⟦X⟧) (k : padicAbsGaloisGroup p → ℂ_[p]), p ≠ 2 → IsCompact (L : Set ℂ_[p]) → f ∈ ExponentialSumRing L → g ∈ ExponentialSumRing L → f ≠ 0 → g ≠ 0 →
  (∀ σ ∈ U, ga σ f * g = ex (k σ) * f * ga σ g) → ∃ c ∈ L, ∀ σ ∈ U, k σ = zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) * σ • c - c
open Classical in
def StableSubspacesSplitAlongLines : Prop := ∀ (K E I : Type) [Field K] [Fintype I] (𝓔 : Filter E) (σ : E → K ≃+* K) (u : E → I → Kˣ) (W : Submodule K (I → K)) (A : Set I), (∀ᶠ e in 𝓔, ∀ v ∈ W, (fun i => u e i * σ e (v i)) ∈ W) →
  (∀ i ∈ A, ∀ j ∉ A, ∀ f : K, (∀ᶠ e in 𝓔, u e i * σ e f = u e j * f) → f = 0) → ∀ v ∈ W, (fun i => if i ∈ A then v i else 0) ∈ W
def SL : Prop := ∀ (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (U : OpenSubgroup (padicAbsGaloisGroup p)) (w : I → ℤ) (W : Submodule ℂ_[p] (I → ℂ_[p])), p ≠ 2 →
  (∀ σ ∈ U, ∀ v ∈ W, (fun i => zC p (padicCyclotomicChar σ : ℤ_[p]ˣ) ^ w i * σ • v i) ∈ W) → ∀ k, ∀ v ∈ W, (fun i => if w i = k then v i else 0) ∈ W
def CompactMatrixGroupHoms : Prop := ∀ (p d : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (ρ : E →* Matrix (Fin d) (Fin d) ℤ_[p]) (l : Fin (d ^ 2 + 1) → E → ℚ_[p]), p ≠ 2 → Continuous ρ →
  (∀ i, Continuous (l i) ∧ ∀ a b, l i (a * b) = l i a + l i b ∧ (ρ a = 1 → l i a = 0)) → ¬ LinearIndependent ℚ_[p] l
def TopDigitManyTranslates : Prop := ∀ p d : ℕ, p.Prime → p ≠ 2 → ∀ᶠ k in atTop, ∀ [NeZero (p ^ (k + 1))] (w : ZMod (p ^ (k + 1)) → ℚ), (∀ j, p ^ (k + 1) * w j = 2 * j.val - (j * (1 + p ^ k)).val - (j * (1 - p ^ k)).val) →
  d < (Matrix.of fun i j : (ZMod (p ^ (k + 1)))ˣ => w (i.1 * j.1)).rank
structure DichotomyData (C : Type) [Field C] (r : ℕ) where
  (Λ F T Z E : Type)
  [l1 : CommRing Λ] [l2 : IsDomain Λ] [l3 : Algebra C Λ] [f1 : Field F] [f2 : Algebra Λ F] [f3 : IsFractionRing Λ F]
  ev : T → Λ →ₐ[C] C
  y : T → Z → Fin r → C
  𝓩 : Filter Z
  𝓔 : Filter E
  σ : E → F ≃+* F
  m : E → GL (Fin r) F
attribute [instance] DichotomyData.l1 DichotomyData.l2 DichotomyData.l3 DichotomyData.f1 DichotomyData.f2 DichotomyData.f3
namespace DichotomyData
variable {C : Type} [Field C] {r : ℕ} (K : DichotomyData C r)
def IsEventuallyStableSubspace (M : Submodule K.F (Fin r → K.F)) : Prop := ∀ᶠ e in K.𝓔, ∀ v ∈ M, (K.m e).1 *ᵥ (K.σ e ∘ v) ∈ M
def IsEventuallyStableMatrixSpace (A : Submodule K.F (Matrix (Fin r) (Fin r) K.F)) : Prop := ∀ᶠ e in K.𝓔, ∀ a ∈ A, (K.m e).1 * a.map (K.σ e) * (K.m e)⁻¹.1 ∈ A
structure IsLineWithRows (ζ : K.T) (γ : K.Λ →ₐ[C] C⟦X⟧) (P : Matrix (Fin r) (Fin r) C⟦X⟧) (z : Fin r → K.Z) : Prop where
  at0 : (∀ f, coeff 0 (γ f) = K.ev ζ f) ∧ ∀ i j, coeff 0 (P i j) = K.y ζ (z i) j
  det : P.det ≠ 0
  sv : ∀ M, K.IsEventuallyStableSubspace M → ∀ S, S = {w | ∃ v : Fin r → K.Λ, algebraMap _ K.F ∘ v ∈ M ∧ w = P *ᵥ (γ ∘ v)} → ∀ w ∈ S, ∀ i, ∃ c : C⟦X⟧, c ≠ 0 ∧ Pi.single i (c * w i) ∈ Submodule.span C⟦X⟧ S
  sa : ∀ A, K.IsEventuallyStableMatrixSpace A → ∀ S, S = {b | ∃ a : Matrix _ _ K.Λ, a.map (algebraMap _ K.F) ∈ A ∧ b = P * a.map γ * P.adjugate} → ∀ b ∈ S, ∀ i j, i ≠ j →
    ∃ c : C⟦X⟧, c ≠ 0 ∧ Matrix.single i j (c * b i j) ∈ Submodule.span C⟦X⟧ S
structure Ok : Prop where
  inj : ∀ f, (∀ ζ, K.ev ζ f = 0) → f = 0
  zz : ∀ ζ (q : MvPolynomial (Fin r) C), (∃ᶠ z in K.𝓩, MvPolynomial.eval (K.y ζ z) q = 0) → ∀ z, MvPolynomial.eval (K.y ζ z) q = 0
  van : ∀ v : Fin r → K.Λ, (∀ ζ z, K.y ζ z ⬝ᵥ (K.ev ζ ∘ v) = 0) → v = 0
  le : ∃ δ ≠ 0, ∀ ζ, K.ev ζ δ ≠ 0 → K.y ζ ≠ 0 ∧ ∀ S ∈ K.𝓩, ∃ γ P z, K.IsLineWithRows ζ γ P z ∧ ∀ i, z i ∈ S
end DichotomyData
def ForAllDichotomyData (T : ∀ (C : Type) [Field C] (r : ℕ), DichotomyData C r → Prop) : Prop := ∀ (C : Type) [Field C] [CharZero C] r (K : DichotomyData C r), K.Ok → T C r K
def IR : Prop := ForAllDichotomyData fun _ _ _ K => ∀ M, K.IsEventuallyStableSubspace M → M = ⊥ ∨ M = ⊤
def C0 : Prop := ForAllDichotomyData fun C _ r K => ∀ ζ (b : Matrix (Fin r) (Fin r) C), (∃ᶠ z in K.𝓩, ∃ c : C, K.y ζ z ᵥ* b = c • K.y ζ z) → ∃ c : C, ∀ z, K.y ζ z ᵥ* b = c • K.y ζ z
def C1 : Prop := ForAllDichotomyData fun _ _ _ K => ∀ A, K.IsEventuallyStableMatrixSpace A → (∃ a ∈ A, ∃ a' ∈ A, a * a' ≠ a' * a) → ∀ b b', (∀ a ∈ A, Commute a b ∧ Commute a b') → Commute b b'
def C2 : Prop := ForAllDichotomyData fun _ _ r K => ∀ A : Subalgebra K.F (Matrix (Fin r) (Fin r) K.F), K.IsEventuallyStableMatrixSpace A.toSubmodule → (∀ a ∈ A, ∀ b ∈ A, Commute a b) → A = ⊥
def StableSubalgebraDichotomy : Prop := ForAllDichotomyData fun _ _ r K => ∀ A : Subalgebra K.F (Matrix (Fin r) (Fin r) K.F), K.IsEventuallyStableMatrixSpace A.toSubmodule → A = ⊥ ∨ A = ⊤
def OfA : Prop := (CharactersCocyclesFromValues → RingLawsAndGerms ∧ FX) ∧ (CharactersCocyclesFromValues → RingLawsAndGerms → SmallGrowthVanishing) ∧ (CharactersCocyclesFromValues → RingLawsAndGerms → SmallGrowthVanishing → ExponentialRelationSplits → FreeLineConnected) ∧ (TT → ExponentialRelationSplits → L1) ∧ (TT → StableSubspacesSplitAlongLines → SL) ∧ (C0 → C1) ∧ (IR → C0 → C2) ∧ (IR → C1 → C2 → StableSubalgebraDichotomy)
end ProPGrothendieck.HyperbolicCurves

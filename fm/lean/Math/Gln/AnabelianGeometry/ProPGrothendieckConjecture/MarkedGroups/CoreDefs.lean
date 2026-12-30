import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters HasOpenSymplecticImage₂ NoFiniteOrbitOffMarks MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw IsSupportedOffHandle)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
abbrev HandleIndex (g : ℕ) : Type := Fin g ⊕ Fin g
section
variable {p : ℕ} [Fact p.Prime] {g k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
abbrev HandleFreeAlgebra (p : ℕ) [Fact p.Prime] (g : ℕ) : Type := FreeAlgebra ℚ_[p] (HandleIndex g)
abbrev ia : HandleIndex g → HandleFreeAlgebra p g := FreeAlgebra.ι ℚ_[p]
abbrev GeneratorSpanPower (m : ℕ) : Submodule ℚ_[p] (HandleFreeAlgebra p g) := Submodule.span ℚ_[p] (Set.range ia) ^ m
variable (𝔖 : ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)) (𝒟 : ℕ → Set (HandleIndex g → HandleFreeAlgebra p g)) (Y : HandleIndex g → Matrix n n ℂ_[p])
def br (σ σ' : Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g) (c : Fin (k + 1)) (i : HandleIndex g) : HandleFreeAlgebra p g := dw (σ c) (σ' c i) - dw (σ' c) (σ c i)
def Br (i : ℕ) : Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g) := {ζ | ∃ m m', i ≤ m + m' ∧ ∃ σ ∈ 𝔖 m, ∃ σ' ∈ 𝔖 m', ζ = br σ σ'}
def IsGradedDerivationTupleAlgebra : Prop := (∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], (fun _ i => ∑ j, A i j • ia j) ∈ 𝔖 0) ∧ ∀ m, 0 ∈ 𝔖 m ∧ ∀ σ ∈ 𝔖 m, (∀ σ' ∈ 𝔖 m, ∀ a : ℚ_[p], σ + a • σ' ∈ 𝔖 m) ∧ (∀ m', ∀ σ' ∈ 𝔖 m', br σ σ' ∈ 𝔖 (m + m')) ∧
  mu (σ 0) ia + mu ia (σ 0) = 0 ∧ ∀ c, (∃ u ∈ GeneratorSpanPower (p := p) (g := g) m, ∀ i, σ c i = σ 0 i + ⁅u, ia i⁆) ∧ ∀ i, σ c i ∈ GeneratorSpanPower (m + 1) ∧ σ c i ∈ LieSubalgebra.lieSpan ℚ_[p] _ (Set.range ia)
def S1 : Prop := ∀ c c', c ≠ c' → ∃ σ ∈ 𝔖 1, σ c ≠ σ c'
def HasDistinctInnerShifts : Prop := ∃ la : Fin (k + 1) → ℚ_[p], Function.Injective la ∧ la 0 = 0 ∧ ∀ j : HandleIndex g, ∃ σ ∈ 𝔖 1, ∀ c i, σ c i = σ 0 i + la c • ⁅ia (p := p) j, ia i⁆
def N2 : Prop := ∃ m ≥ 1, Even m ∧ ∃ (o : Fin g) (η : ℝ), 0 < η ∧ ∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i j, ‖(S - 1) i j‖ ≤ η) → ∀ y : HandleIndex g → HandleFreeAlgebra p g, (∀ i, y i = ∑ j, S i j • ia j) →
  ∀ l ≥ 1, ∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], IsSupportedOffHandle o A → ∃ δ ∈ 𝒟 (m * l), (∀ i ≠ .inr o, ∑ j, S i j • δ j = (fun t => ⁅y (.inl o), t⁆)^[m * l] (∑ j, A i j • y j)) ∧ ∀ (φ : HandleFreeAlgebra p g →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0
def N3 : Prop := ∃ (o : Fin g) (η : ℝ), 0 < η ∧ {m | Even m ∧ ∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i j, ‖(S - 1) i j‖ ≤ η) → ∀ y : HandleIndex g → HandleFreeAlgebra p g, (∀ i, y i = ∑ j, S i j • ia j) →
  ∃ δ ∈ 𝒟 m, ∑ j, S (.inl o) j • δ j = (fun t => ⁅y (.inl o), t⁆)^[m] (y (.inr o)) ∧ ∀ (φ : HandleFreeAlgebra p g →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0}.Infinite
def GenusNontrivialityCondition : Prop := 2 ≤ g ∧ N2 𝒟 ∨ g = 1 ∧ N3 𝒟
def ScalarCommutantNonzeroTrace : Prop := (∀ Z, (∀ j, Z * Y j = Y j * Z) → ∃ s, Z = scalar n s) ∧ ∃ j, (Y j).trace ≠ 0
def TangentSpannedByHigherDegree (i : ℕ) : Prop := ∀ ξ, mu Y ξ + mu ξ Y = 0 → ξ ∈ Submodule.span ℂ_[p] {ζ | (∀ j, ∃ s, ζ j = scalar n s) ∨ ∃ m > i, ∃ δ ∈ 𝒟 m, ζ = FreeAlgebra.lift ℚ_[p] Y ∘ δ}
def IsGoodConePoint (𝒵 : Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)) (b : Prop) : Prop := ScalarCommutantNonzeroTrace Y ∧ ∀ ξ (U : Fin (k + 1) → Matrix n n ℂ_[p]), mu Y ξ + mu ξ Y = 0 → U 0 = 0 → (fun c j => ξ j + ⁅U c, Y j⁆) ∈
  Submodule.span ℂ_[p] {ζ | (b ∧ ∀ j, ∃ s, ∀ c, ζ c j = scalar n s) ∨ ∃ σ ∈ 𝒵, ζ = fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)}
end
def ForallGradedDerivationTupleAlgebra (T : ∀ (p : ℕ) [Fact p.Prime] (g k : ℕ), (ℕ → Set (Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g)) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] g k 𝔖, IsGradedDerivationTupleAlgebra 𝔖 → T p g k 𝔖
def LA : Prop := ForallGradedDerivationTupleAlgebra fun _ _ _ _ 𝔖 => S1 𝔖 → HasDistinctInnerShifts 𝔖
def U2 : Prop := ForallGradedDerivationTupleAlgebra fun _ _ _ _ 𝔖 => (N2 (fun m => (· 0) '' 𝔖 m) → N2 fun m => {δ | (fun _ => δ) ∈ 𝔖 m ∩ Br 𝔖 m}) ∧ (N3 (fun m => (· 0) '' 𝔖 m) → N3 fun m => (· 0) '' (𝔖 m ∩ Br 𝔖 m))
def HorizontalPart : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (𝒟 : ℕ → Set (HandleIndex g → HandleFreeAlgebra p g)) (n : Type) [Fintype n] [DecidableEq n], 3 ≤ Fintype.card n → GenusNontrivialityCondition 𝒟 → (∀ m, ∀ δ ∈ 𝒟 m, mu δ ia + mu ia δ = 0) →
  ∃ Y : _ → Matrix n n ℂ_[p], ScalarCommutantNonzeroTrace Y ∧ (2 ≤ g → mu Y Y = 0) ∧ ∀ i, TangentSpannedByHigherDegree 𝒟 Y i
def TwoGeneratorsForProduct : Prop := ∀ (C n I : Type) [Field C] [CharZero C] [Fintype n] [DecidableEq n] [Finite I] (la : I → C), 3 ≤ Fintype.card n → Function.Injective la → (∀ c, la c ≠ 0) →
  ∃ A B : Matrix n n C, ∀ Z : I → Matrix n n C, (∀ c, (Z c).trace = 0) → Z ∈ LieSubalgebra.lieSpan C _ {(la · • A), (la · • B)}
def V2 : Prop := ForallGradedDerivationTupleAlgebra fun p _ _ _ 𝔖 => HasDistinctInnerShifts 𝔖 → ∀ (n : Type) [Fintype n] [DecidableEq n] (Y : _ → Matrix n n ℂ_[p]) i, ScalarCommutantNonzeroTrace Y → mu Y Y = 0 → TangentSpannedByHigherDegree (fun m => {δ | (fun _ => δ) ∈ 𝔖 m ∩ Br 𝔖 m}) Y i → IsGoodConePoint Y (Br 𝔖 i) True
def V1 : Prop := ForallGradedDerivationTupleAlgebra fun p _ g _ 𝔖 => g = 1 → HasDistinctInnerShifts 𝔖 → ∀ (n : Type) [Fintype n] [DecidableEq n] (Y : _ → Matrix n n ℂ_[p]) i, 3 ≤ Fintype.card n → ScalarCommutantNonzeroTrace Y → TangentSpannedByHigherDegree (fun m => (· 0) '' (𝔖 m ∩ Br 𝔖 m)) Y i →
  ∃ Z : _ → Matrix n n ℂ_[p], IsGoodConePoint Z (Br 𝔖 i) True
def SmallGoodPointsExist : Prop := ForallGradedDerivationTupleAlgebra fun p _ _ _ 𝔖 => S1 𝔖 → GenusNontrivialityCondition (fun m => (· 0) '' 𝔖 m) → ∀ (n : Type) [Fintype n] [DecidableEq n] i, 3 ≤ Fintype.card n →
  ∃ Y : _ → Matrix n n ℂ_[p], IsGoodConePoint Y (Br 𝔖 i) True ∧ IsGoodConePoint Y (Br 𝔖 0) False ∧ ∀ j a b, ‖Y j a b‖ ≤ 1
def PairToZeroRelLoops {G A n I : Type} [Group G] [CommRing A] [Fintype n] [DecidableEq n] [Fintype I] (x : I → G) (ρ : G →* Matrix n n A) (D D' : G → Matrix n n A) : Prop :=
  ∃ b : G → A, (∀ s t, b (s * t) = b s + b t + (ρ s⁻¹ * D s * D' t * ρ t⁻¹).trace) ∧ ∑ c, b (x c) = 0
def PairingIsCocycle : Prop := ∀ (G A n I : Type) [Group G] [CommRing A] [Algebra ℚ A] [Fintype n] [DecidableEq n] [Fintype I] (x : I → G) (ρ : G →* Matrix n n A) (D : Fin 3 → G → Matrix n n A) (S β : Fin 3 → Fin 3 → G → Matrix n n A)
  (γ : Fin 3 → Fin 3 → Fin 3 → G → Matrix n n A), (∀ i j k s t, D i (s * t) = D i s * ρ t + ρ s * D i t ∧ S i j (s * t) = S i j s * ρ t + D j s * D i t + D i s * D j t + ρ s * S i j t ∧
    β j k (s * t) = ρ s * β j k t + D j s * D k t + β j k s * ρ t ∧ γ i j k (s * t) = D i s * β j k t + ρ s * γ i j k t + S i j s * D k t + D j s * S i k t + γ i j k s * ρ t + β j k s * D i t) →
  (∀ i j k c, D i (x c) = 0 ∧ γ i j k (x c) = 0) → (∀ j, S 0 j = S j 0) → PairToZeroRelLoops x ρ (S 1 2 - S 2 1) (D 0)
structure FrameMarks {p : ℕ} [Fact p.Prime] (B : Fr p) where
  (g n : ℕ)
  e : HandleIndex g ⊕ Fin n ≃ B.I
  v : Fin (n + 1) → Multiplicative ℤ_[p] →* B.Q
  i : B.Q →* B.J
  con : ∀ c, Continuous (v c)
  gen : ∀ c : Fin n, v c.succ (.ofAdd 1) = B.z (e (.inr c))
  ms : MarkSys p (B.z ∘ e ∘ .inl ∘ .inl) (B.z ∘ e ∘ .inl ∘ .inr) (v · (.ofAdd 1))
  fu : IsFibreMap B i
  sm : ∀ a, ∃ q, ∀ c, ∃ τ, (∀ l : B.Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l τ).toAdd) ∧ ∀ s, B.κ a (v c (.ofAdd s)) = q * τ * v c (.ofAdd (B.χ a * s)) * (q * τ)⁻¹
  mo : MarkedSurfaceGroups.MovesEnough p (B.z ∘ e ∘ .inl ∘ .inl) (B.z ∘ e ∘ .inl ∘ .inr) (v · (.ofAdd 1)) ((B.κ ·) '' B.G)
structure FramedMarkedGroup {p : ℕ} [Fact p.Prime] (X : Fr p) where
  B : Fr p
  N : FrameMarks B
  e : B.I ⊕ Fin N.n ≃ X.I
  u : Fin (N.n + 1) → Multiplicative ℤ_[p] →* X.Q
  ζ : Fin (N.n + 1) → X.Q
  f : B.Q →* X.Q
  φ : X.E →* B.E
  q : X.Q →* X.Q
  con : (∀ c, Continuous (u c)) ∧ Continuous f ∧ Continuous φ ∧ Continuous q
  gen : f ∘ B.z = X.z ∘ e ∘ .inl ∧ ζ = Fin.cons 1 (X.z ∘ e ∘ .inr) ∧ (∀ c s, ζ c * u c s = f (N.v c s) * ζ c) ∧ ∀ i, q (X.z i) = if ∃ j, i = e (.inl (N.e (.inl j))) then X.z i else 1
  lop : ∀ a c, (∀ s, X.κ a (u c (.ofAdd s)) = u c (.ofAdd (X.χ a * s))) ∧ X.κ a (ζ c) * (ζ c)⁻¹ ∈ f.range
  cen : ∀ y, ∀ a ∈ X.χ.ker, Commute (X.j y) a
  auxiliaryFullCondition : (∀ a y, f (B.κ (φ a) y) = X.κ a (f y)) ∧ B.χ.comp φ = X.χ ∧ X.G = B.G.comap φ ∧ X.j.range = B.j.range.comap φ ∧ φ.range ⊔ B.j.range = ⊤ ∧ X.κ.ker ⊓ φ.ker = ⊥
  sur : ∀ b (τ : _ → B.Q), τ 0 = 1 → (∀ c, B.κ b (N.v c (.ofAdd 1)) = τ c * N.v c (.ofAdd (B.χ b)) * (τ c)⁻¹ ∧ ∀ l : B.Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l (τ c)).toAdd) →
    ∃ a, φ a = b ∧ ∀ c, X.κ a (ζ c) = f (τ c) * ζ c
structure M1 {p : ℕ} [Fact p.Prime] (X : Fr p) (g : ℕ) where
  e : HandleIndex g ≃ X.I
  u : Multiplicative ℤ_[p] →* X.Q
  lop : Continuous u ∧ u (.ofAdd 1) = rel (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) ∧ ∀ a s, X.κ a (u (.ofAdd s)) = u (.ofAdd (X.χ a * s))
  cen : ∀ y, ∀ a ∈ X.G, Commute (X.j y) a
  op : HasOpenSymplecticImage₂ p (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) (fun _ : Fin 1 => 1) ((X.κ ·) '' X.G)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
abbrev FrameMarks.x (N : FrameMarks X) (c : Fin (N.n + 1)) : X.Q := N.v c (.ofAdd 1)
abbrev FrameMarks.S (N : FrameMarks X) : Set X.Q := ⋃ c, Set.range (N.v c)
def M1.D {g : ℕ} (L : M1 X g) (m : ℕ) : Set (HandleIndex g → HandleFreeAlgebra p g) := {δ | IsHomogeneousLeadingTerm₂ m (FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ L.e) ∘ δ ∘ L.e.symm)}
abbrev FramedMarkedGroup.x (c : Fin (M.N.n + 1)) : X.Q := M.u c (.ofAdd 1)
abbrev FramedMarkedGroup.a (j : HandleIndex M.N.g) : X.Q := X.z (M.e (.inl (M.N.e (.inl j))))
def FramedMarkedGroup.CappedLeadingTerms (w : WordCombination X) (m : ℕ) (s : Fin (M.N.n + 1) → HandleIndex M.N.g → HandleFreeAlgebra p M.N.g) : Prop := ∀ c i, s c i ∈ GeneratorSpanPower (m + 1) ∧ ∀ F : X.F, IsKilledByIteratedDifferences ⊤ (m + 2) F → ev w (F ∘ M.q) ((M.ζ c)⁻¹ * M.a i * M.ζ c) =
  (FreeAlgebra.lift ℚ_[p] (fun j => (MonoidAlgebra.of ℚ_[p] X.Q (M.a j) - 1)) (s c i)).coeff.sum fun y r => r • F y
def FramedMarkedGroup.SymbolsOfDegree (m : ℕ) : Set (Fin (M.N.n + 1) → HandleIndex M.N.g → HandleFreeAlgebra p M.N.g) := {s | ∃ w, M.CappedLeadingTerms w m s}
def CommutatorWords (X : Fr p) : Set (WordCombination X) := {v | ∃ w w' : WordCombination X, ∀ F, HasGeometricDecay F → ev v F = ev w (ev w' F) - ev w' (ev w F)}
def FramedMarkedGroup.Gd (𝒲 : Set (WordCombination X)) (b : Prop) : Prop := ∀ D, IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) → ∃ s : PS p σ, s ≠ 0 ∧ s • D ∈ Submodule.span (PS p σ)
  {D' | (∃ w ∈ 𝒲, D' = cw (ev w) ρ) ∨ ∃ l ∈ ClosedSurfaceCharacters p M.x, (b ∨ l.comp M.f = 1) ∧ D' = fun y => zC p (l y).toAdd • ρ y}
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {I : Type} (x : I → Q)
def CapKernel (c : I) : Subgroup Q := (Subgroup.normalClosure (x '' {c}ᶜ)).topologicalClosure
def HasWeightsZeroOneAfterCapping (κ : E → Q → Q) (r : E → padicAbsGaloisGroup p) (S : Set E) : Prop := ∀ c (O : OpenSubgroup Q) (F : Q → ℂ_[p]), CapKernel x c ≤ O → IsZeroExtendedHom O.toSubgroup F → (∀ y ∈ CapKernel x c, F y = 0) → F ∈ Submodule.span ℂ_[p]
  {ψ | IsZeroExtendedHom O.toSubgroup ψ ∧ ∃ m ≤ 1, ∀ᶠ e in 𝓝 (1 : E), e ∈ S → ∀ y, ψ (κ e y) = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ y}
def FrameMarks.CappedWeightsZeroOne (N : FrameMarks X) (Θ : Fam p X.E) : Prop := ∀ c T O F, IsOperatorOfFamily Θ T → IsOpenStableSubgroup₂ O → CapKernel N.x c ≤ O → IsZeroExtendedHom O F → (∀ y ∈ CapKernel N.x c, F y = 0) → T (T F) = -T F
end
def ForallFramedMarkedGroup (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), FramedMarkedGroup X → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ M, T p X M
def ForallFramesWithMarks (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), FrameMarks X → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ N, T p X N
def FramedMarkedGroupExists : Prop := ForallFramesWithMarks fun p _ B N => ∃ (X : Fr p) (M : FramedMarkedGroup X), (⟨M.B, M.N⟩ : Σ B, FrameMarks B) = ⟨B, N⟩
def L1 : Prop := ForAllFreeProPFrames fun p _ X => ∀ g (L : M1 X g), GenusNontrivialityCondition L.D ∧ (∃ e, ∀ F : X.F, IsKilledByIteratedDifferences ⊤ 2 F → F 1 = 0 → eu e F = F) ∧ (∀ A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ_[p], (fun i => ∑ j, A i j • ia j) ∈ L.D 0) ∧
  (∀ m, ∀ δ ∈ L.D m, mu δ ia + mu ia δ = 0) ∧ Go' (Set.range L.u)
def CappedFrameExists : Prop := ForallFramedMarkedGroup fun p _ X M => 1 ≤ M.N.g → ∃ (X₁ : Fr p) (L : M1 X₁ M.N.g) (ψ : X.E ≃* X₁.E) (k : M.B.Q →* X₁.Q), Continuous ψ ∧ Continuous k ∧ X.G = X₁.G.comap ψ ∧ k.ker = CapKernel M.N.x 0 ∧
  (∀ j, k (M.B.z (M.N.e (.inl j))) = X₁.z (L.e j)) ∧ ∀ a y, k (M.B.κ (M.φ a) y) = X₁.κ (ψ a) (k y)
def SymbolsDifferByInnerDerivations : Prop := ForallFramedMarkedGroup fun p _ _ M => (∀ w c F, HasGeometricDecay F → ev w F (M.x c) = 0) ∧ ∀ m, ∀ s ∈ M.SymbolsOfDegree m, ∀ c, ∃ u ∈ GeneratorSpanPower (p := p) (g := M.N.g) m, ∀ i, s c i = s 0 i + ⁅u, ia i⁆
def SymbolCalculus : Prop := ForallFramedMarkedGroup fun _ _ X M => 1 ≤ M.N.g → IsGradedDerivationTupleAlgebra M.SymbolsOfDegree ∧ GenusNontrivialityCondition (fun m => (· 0) '' M.SymbolsOfDegree m) ∧ (∀ s ∈ Br M.SymbolsOfDegree 0, ∃ m, ∃ w ∈ CommutatorWords X, M.CappedLeadingTerms w m s) ∧ ∀ i, ∀ᶠ m in atTop, ∀ s ∈ M.SymbolsOfDegree m, ∃ w, HasOrderWithLeadingTerm w i 0 ∧ M.CappedLeadingTerms w m s
def SymbolsPositiveGenus : Prop := ForallFramedMarkedGroup fun _ _ _ M => 1 ≤ M.N.g → S1 M.SymbolsOfDegree
def MarkedLeadingTerms₂ : Prop := ForallFramedMarkedGroup fun p _ X M => ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (α : X.Q →* Matrix n n (PS p Unit)) Y 𝒵 𝒲 b, IsIntegralFamily₂ α → α.comp M.q = α →
  (∀ j, α (M.a j) = 1 + (MvPowerSeries.X () : PS p Unit) • (Y j).map MvPowerSeries.C) → IsGoodConePoint Y 𝒵 b → (∀ s ∈ 𝒵, ∃ m, ∃ w ∈ 𝒲, M.CappedLeadingTerms w m s) → M.Gd α 𝒲 b
def GoodFamilyIdentityPrinciple₂ : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : FramedMarkedGroup _) 𝒲 b, (∀ (t : σ → ℂ_[p]) ρ', IsSpecialisationAt ρ t ρ' → M.Gd ρ' 𝒲 b → M.Gd ρ 𝒲 b) ∧ (M.Gd ρ 𝒲 b → ∃ t ρ', IsSpecialisationAt ρ t ρ' ∧ M.Gd ρ' 𝒲 b)
def GoodForCommutatorWords : Prop := ForAllMatrixFamilies fun _ _ X _ n _ _ ρ => ∀ (M : FramedMarkedGroup _) ρ', 1 ≤ M.N.g → 3 ≤ Fintype.card n → IsGeneratorMovedFamily ρ ρ' → M.Gd ρ' (CommutatorWords X) False ∧ ∀ i, M.Gd ρ' {w | HasOrderWithLeadingTerm w i 0} True
def CommutatorWordsPairToZero : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : FramedMarkedGroup X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ v ∈ CommutatorWords X, PairToZeroRelLoops M.x ρ (cw (ev v) ρ) (cw T ρ)
def PairingLinearKillsScalars : Prop := ForAllMatrixFamilies fun p _ X σ _ _ _ ρ => ∀ (M : FramedMarkedGroup X) T, IsFamilyDerivation ρ T → (∃ W : Submodule (PS p σ) _, ∀ D, (D ∈ W ↔ IsFamilyDerivation ρ D ∧ PairToZeroRelLoops M.x ρ D T) ∧ ∀ s : PS p σ, s ≠ 0 → IsFamilyDerivation ρ D → s • D ∈ W → D ∈ W) ∧
  ((∀ c, T (M.x c) = 0) → ∀ l ∈ ClosedSurfaceCharacters p M.x, l.comp M.f = 1 → ∀ D, (D = fun y => zC p (l y).toAdd • ρ y) → IsFamilyDerivation ρ D ∧ PairToZeroRelLoops M.x ρ D T)
def DerivationPairingDuality : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : FramedMarkedGroup X) T, IsFamilyDerivation ρ T → (∀ D, IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) → PairToZeroRelLoops M.x ρ D T) → IsInnerUpToScalar₂ (ρ.comp M.f) (T ∘ M.f)
def Z0 : Prop := ForallFramedMarkedGroup fun _ _ X M => M.N.g = 0 → ∃ Z : MarkedLineFrame X, (⟨Z.B, Z.f, Z.i, Z.S⟩ : Σ B : Fr _, (B.Q →* X.Q) × (B.Q →* B.J) × Set B.Q) = ⟨M.B, M.f, M.N.i, M.N.S⟩
def CommutingOperatorTraceZero : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : FramedMarkedGroup X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ y, (cw T ρ (M.f y)).trace = 0
def CommutingOperatorKillsHomology₂ : Prop := ForallFramedMarkedGroup fun _ _ X M => ∀ ν, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ ψ O, TransformsBy₂ (X := M.B) ρ ψ → IsHomomorphismBasis O ψ → ν ι (ρ.comp M.φ) = 0
def ScalarCommutantFamilyDerivation : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : FramedMarkedGroup _) ρ' D, IsGeneratorMovedFamily ρ ρ' → HasScalarCommutant₃ (ρ.comp M.f) → IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) → ∃ (s : PS p σ) (D' : _), s ≠ 0 ∧ IsFamilyDerivation ρ' D' ∧ (∀ c, D' (M.x c) = 0) ∧ IsRestrictionToZero₂ D' (s • D)
def MarksLargeOrbits : Prop := ForallFramesWithMarks fun _ _ _ N => Go' N.S
def LargeOrbitsNotFinite : Prop := ForAllFreeProPFrames fun _ _ X => ∀ S : Set X.Q, IsClosed S → Go' S → ∀ y : X.Q, (∀ q : X.Q, q * y * q⁻¹ ∉ S) → ∀ U : OpenSubgroup X.E, ∃ e ∈ U, ∀ q, X.κ e y ∉ Cyc (q * y * q⁻¹)
def LevelsWithCentralMark : Prop := ForallFramesWithMarks fun p _ X N => 1 ≤ N.g → ∀ c (k : ℕ), ∃ O : Subgroup X.Q, IsOpenStableSubgroup₂ O ∧ CapKernel N.x c ≤ O ∧ (∀ y, y ^ p ^ k ∈ O ∧ y * N.x c * y⁻¹ * (N.x c)⁻¹ ∈ O) ∧ ∀ s, N.v c (.ofAdd s) ∈ O → (p : ℤ_[p]) ^ k ∣ s
def MarksHaveWeightOne : Prop := ForallFramesWithMarks fun _ _ X N => ∀ Θ T O F c s q, IsNaturalTensorDerivation X.χ 1 Θ → IsOperatorOfFamily Θ T → IsOpenStableSubgroup₂ O → IsZeroExtendedHom O F → T F (q * N.v c s * q⁻¹) = -F (q * N.v c s * q⁻¹)
def TraceVanishingTensorDerivation : Prop := ForallFramesWithMarks fun _ _ X N => ∀ Θ, IsNaturalTensorDerivation X.χ 1 Θ → TracesVanishOutsideClasses N.i N.S Θ → (1 ≤ N.g → N.CappedWeightsZeroOne Θ) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → ∀ z, (Θ ι ρ).charpoly.IsRoot z → z = 0 ∨ z = -1
def ForallFrameExtension (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E], (Γ →* padicAbsGaloisGroup p) → Subgroup Γ → (Γ → Prop) → (E →* X.E) → (E →* Γ) → (X.E →* padicAbsGaloisGroup p) → Prop) : Prop :=
  ForAllFreeProPFrames fun p _ X => ∀ (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] r B In pr π rb, IsLowerFrame r B In pr π rb → T p X Γ E r B In pr π rb
def CappedWeightsCriterion : Prop := ForallFrameExtension fun p _ X _ _ _ _ _ _ r B _ pr π rb => ∀ (N : FrameMarks X) (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) Θ, IsInertiaSectionWithSenOperators₂ s Θ → (∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) →
  HasWeightsZeroOneAfterCapping N.x (fun e => X.κ (pr e)) (r ∘ π) (π ⁻¹' B) → N.CappedWeightsZeroOne Θ
def WeightsOnMarkedFrame : Prop := ForallFrameExtension fun p _ X _ _ _ _ _ _ r B _ pr π _ => ∀ N : FrameMarks X, (1 ≤ N.g → HasWeightsZeroOneAfterCapping N.x (fun e => X.κ (pr e)) (r ∘ π) (π ⁻¹' B)) → HasWeightsZeroOneAlong p (fun e => X.κ (pr e)) (r ∘ π) (π ⁻¹' B)
def MotionFiniteIndexNotInner : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p), ¬ MarkedSurfaceGroups.MovesEnough p M.a M.b M.x (Set.range fun q => MulAut.conj q) ∧ ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ), (Continuous fun x : E × M.Q => κ x.1 x.2) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) → (∀ G H : Subgroup E, IsClosed (G : Set E) → IsClosed (H : Set E) → H ≤ G → H.relIndex G ≠ 0 →
    MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' G) → MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' H)) ∧ ∃ U : OpenNormalSubgroup E, ∀ e, e ∈ U ↔ e ∈ C.trivialModPSubgroup p κ ∧
      ∃ (q : M.Q) (τ : _ → M.Q), M.RaisesMarksToPower (κ e) (χ e) (q * τ ·) ∧ ∀ c (l : M.Q →* Multiplicative ℤ_[p]), Continuous l → (p : ℤ_[p]) ∣ (l (τ c)).toAdd
def ForallMarkedGaloisActionData (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E], (M.Q →* E) → (E → M.Q → M.Q) → (E → padicAbsGaloisGroup p) → Set E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    r (B : Subgroup Γ) In (j : M.Q →* E) (π : E →* Γ) (κ : E →* MulAut M.Q), isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (padicCyclotomicChar (r (π e))) τ) → MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' {e | r (π e) = 1}) →
    T p M E j (κ ·) (r ∘ π) (π ⁻¹' B)
def W1 : Prop := ForallMarkedGaloisActionData fun _ _ M _ _ _ _ κ r S => 1 ≤ M.g → HasWeightsZeroOneAfterCapping M.x κ r S
def CoreWeightsZeroOne : Prop := ForallMarkedGaloisActionData fun p _ M _ _ _ j κ r S => HasWeightsZeroOneAlong p κ r S ∧ NoFiniteOrbitOffMarks M.x j
def MotionAndWeightsConsequence : Prop := MarkedSurfaceGroups.ForallActionWithDouble fun p _ M Z _ _ _ j κ m => ∀ W : SurfaceActionLimitTower.M.HigherBaseExtension Z, MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' {e | Z.pr (m e) = 1}) → (∃ x, HasWeightsZeroOneAlong p (κ ·) (Z.pr ∘ m) (m ⁻¹' W.De x)) ∧ NoFiniteOrbitOffMarks M.x j
def OfT : Prop := (TwoGeneratorsForProduct → V1) ∧ (LA → U2 → HorizontalPart → V2 → V1 → SmallGoodPointsExist) ∧ (L1 → CappedFrameExists → SymbolsDifferByInnerDerivations → SymbolCalculus ∧ (SymbolCalculus → SymbolsPositiveGenus)) ∧ (SymbolsDifferByInnerDerivations → MarkedLeadingTerms₂ ∧ GoodFamilyIdentityPrinciple₂) ∧ (SymbolCalculus → SymbolsPositiveGenus → SmallGoodPointsExist → MarkedLeadingTerms₂ → GoodFamilyIdentityPrinciple₂ → GoodForCommutatorWords) ∧ (PairingIsCocycle → SymbolsDifferByInnerDerivations → CommutatorWordsPairToZero) ∧ (PairingLinearKillsScalars → DerivationPairingDuality) ∧ (GoodForCommutatorWords → CommutatorWordsPairToZero → PairingLinearKillsScalars → DerivationPairingDuality → Z0 → CommutingOperatorTraceZero) ∧
  (CommutingOperatorTraceZero → CommutingOperatorKillsHomology₂) ∧ (FramedMarkedGroupExists → L1 → CappedFrameExists → GoodForCommutatorWords → ScalarCommutantFamilyDerivation → Z0 → MarksLargeOrbits) ∧ (FramedMarkedGroupExists → Z0 → LevelsWithCentralMark → MarksHaveWeightOne → TraceVanishingTensorDerivation) ∧ (FramedMarkedGroupExists → CommutingOperatorKillsHomology₂ → MarksLargeOrbits → TraceVanishingTensorDerivation → CappedWeightsCriterion → WeightsOnMarkedFrame) ∧ (MotionFiniteIndexNotInner → W1 → WeightsOnMarkedFrame → MarksLargeOrbits → LargeOrbitsNotFinite → CoreWeightsZeroOne) ∧ (MarkedSurfaceGroups.DoubleOfMapProperties → MotionFiniteIndexNotInner → CoreWeightsZeroOne → MotionAndWeightsConsequence) ∧ (MarkedSurfaceGroups.MarkedNormalForm → MotionAndWeightsConsequence → MarkedSurfaceGroups.MotionGivesWeightsNoFiniteOrbit)
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y

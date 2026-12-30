import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) (o : Fin M.C.g)
abbrev OnePunctureFrame.J : Type := {i : M.C.I // i ≠ .inl o}
structure CharacterLine where
  ch : rootsOfUnity p ℂ_[p] → X.Q →* PS p Unit
  c : rootsOfUnity p ℂ_[p] → M.J o → X.Q → PS p Unit
  con : ∀ ζ I, (Continuous fun y => ch ζ y I) ∧ ∀ k, Continuous fun y => c ζ k y I
  val : ∀ ζ i, ch ζ (M.z i) = (if i = .inl o then (ζ.1 : ℂ_[p]) • (1 + MvPowerSeries.X ()) else 1) ∧ ∀ k, c ζ k (M.z i) = if i = k.1 then 1 else 0
  cocycleIdentity₂ : ∀ ζ k x y, c ζ k (x * y) = c ζ k x + ch ζ x * c ζ k y
variable {M o} (L : CharacterLine M o)
def CharacterLine.W : Set (WordCombination X) := {w | ∀ ζ f, Continuous f → (∀ x y, f (x * y) = f x + L.ch ζ x 0 * f y) → ev w f = 0}
def CharacterLine.A (ζ : rootsOfUnity p ℂ_[p]) (w : WordCombination X) : Matrix (M.J o) (M.J o) (PS p Unit) := .of fun l k => SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) (M.z l)
def CharacterLine.ProductsSpanMatrices : Prop := ∀ ζ, (∀ w ∈ L.W, ∀ l k, l.1 = .inr o → L.A ζ w l k = 0) ∧ ∀ B : Matrix (M.J o) (M.J o) (PS p Unit), (∀ l k, l.1 = .inr o → B l k = 0) →
  ∃ s : PS p Unit, s ≠ 0 ∧ s • B ∈ NonUnitalAlgebra.adjoin (PS p Unit) (L.A ζ '' L.W)
def CharacterLine.HasNoIntertwiners : Prop := ∀ ζ ζ' (Z : Matrix (M.J o) (M.J o) (PS p Unit)), ζ ≠ ζ' → (∀ w ∈ L.W, ∀ l k, k.1 ≠ .inr o → (Z * L.A ζ w) l k = (L.A ζ' w * Z) l k) → ∀ l k, k.1 ≠ .inr o → Z l k = 0
def CharacterLine.CocycleExtensionSplits₂ (ε ζ : rootsOfUnity p ℂ_[p]) (ω : X.F) : Prop := ∀ d : M.J o → X.Q → PS p Unit, (∀ k, (∀ I, Continuous fun y => d k y I) ∧ (∀ i, d k (M.z i) = 0) ∧
    ∀ x y, d k (x * y) = d k x + L.ch (ε * ζ) x * d k y + ω x • (L.ch ζ x * L.c ζ k y)) → ∃ (s : PS p Unit) (S : Matrix (M.J o) (M.J o) (PS p Unit)), s ≠ 0 ∧ ∀ w ∈ L.W, ∀ l k : M.J o, k.1 ≠ .inr o →
  s * ((L.ch ζ (M.z (.inl o)) - 1) * SurfaceGroupOuterActions.M.cf (ev w) (d k) (M.z l) - ω (M.z l) • SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) (M.z (.inl o))) = (S * L.A ζ w - L.A (ε * ζ) w * S) l k
end
def ForAllCharacterLines (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (M : OnePunctureFrame X) (o : Fin M.C.g), CharacterLine M o → Prop) : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ o L, T p X M o L
def CharacterLineExists : Prop := ForAllOnePunctureFrames fun _ _ _ M => ∀ o, Nonempty (CharacterLine M o) ∧ ∃ V, M.O1 V ∧ ∀ i ≠ .inl o, M.z i ∈ V
def CentreChange : Prop := ForAllCharacterLines fun p _ _ M o L => ∃ (A : Subalgebra ℂ_[p] (PS p Unit)) (τ : rootsOfUnity p ℂ_[p] →* (A ≃ₐ[ℂ_[p]] A)), ∀ (R : (_ → PS p Unit) → Prop),
  (∀ f, R f ↔ ∀ ζ, ∃ h : f ζ ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = f (η * ζ)) → ∀ y w, (R fun ζ => L.ch ζ y) ∧ (∀ k, R fun ζ => SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) y) ∧
    ∀ ε k l (d : _ → _ → PS p Unit), (∀ ζ, (∀ I, Continuous fun x => d ζ x I) ∧ (∀ i, d ζ (M.z i) = 0) ∧ ∀ x y, d ζ (x * y) = d ζ x + L.ch (ε * ζ) x * d ζ y + L.c ε l x 0 • (L.ch ζ x * L.c ζ (k : M.J o) y)) →
      R fun ζ => SurfaceGroupOuterActions.M.cf (ev w) (d ζ) y
def IR : Prop := ForAllOnePunctureFrames fun _ _ _ M => ∃ o, ∀ L : CharacterLine M o, L.ProductsSpanMatrices
def NoModuleWithStandardTraces : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (o : Fin g) (W : Type) (σ : W → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]) (A : W → Matrix {i : Fin g ⊕ Fin g // i.elim id id ≠ o} {i : Fin g ⊕ Fin g // i.elim id id ≠ o} ℂ_[p]),
  2 ≤ g → Set.range σ = LieAlgebra.Symplectic.sp (Fin g) ℚ_[p] → (∀ w w' (c : ℚ_[p]), (∃ u, σ u = σ w + c • σ w' ∧ A u = A w + c • A w') ∧ ∃ u, σ u = ⁅σ w, σ w'⁆ ∧ A u = ⁅A w, A w'⁆) →
  (∀ l : List W, (∀ w ∈ l, SurfaceGroupOuterActions.A.IsSupportedOffHandle o (σ w)) → (l.map A).prod.trace = (l.map fun w => (bc (σ w)).submatrix Subtype.val (Subtype.val : {i : Fin g ⊕ Fin g // i.elim id id ≠ o} → _)).prod.trace) → False
def NoIntertwinersOfSpanning : Prop := ForAllCharacterLines fun _ _ _ _ _ L => L.ProductsSpanMatrices → L.HasNoIntertwiners
def WrongSignWeight : Prop := ∀ (C U : Type) [Field C] [CharZero C] [AddCommGroup U] [Module C U] [FiniteDimensional C U] (e f h : Module.End C U) (N : Submodule C U) (R : U →ₗ[C] C) (k : ℕ), 0 < k → N ≤ LinearMap.ker R →
  (∀ T ∈ ({e, f, h} : Set _), N.map T ≤ N) → (∀ T ∈ ({⁅h, e⁆ - 2 • e, ⁅h, f⁆ + 2 • f, ⁅e, f⁆ - h} : Set (Module.End C U)), LinearMap.range T ≤ N) → R ∘ₗ e = 0 → R ∘ₗ h = (k : C) • R → R = 0
def NonsplitExtensionExists : Prop := ForAllCharacterLines fun _ _ _ _ o L => L.ProductsSpanMatrices → L.HasNoIntertwiners → ∀ ε ≠ 1, ∃ l, l.1 ≠ .inr o ∧ ∀ ζ, ¬ L.CocycleExtensionSplits₂ ε ζ fun x => L.c ε l x 0
def FirstOrderTiedBlocks : Prop := ∀ (K W J : Type) [Field K] [Fintype J] [DecidableEq J] (n : ℕ) [NeZero n] (A : W → Matrix (ZMod n × J) (ZMod n × J) (PowerSeries K)) (a b : ZMod n → W → Matrix J J K),
  (∀ w i j k l, (A w (i, k) (j, l)).coeff 0 = (if i = j then a i w k l else 0) ∧ (i = j + 1 → (A w (i, k) (j, l)).coeff 1 = b j w k l)) →
  (∀ i j Z, (∀ w, Z * a j w = a i w * Z) → ∃ s, Z = scalar J s ∧ (i ≠ j → s = 0)) → (∀ i S, ∃ w, b i w ≠ S * a i w - a (i + 1) w * S) → ∀ Z, (∀ w, Z * A w = A w * Z) → ∃ s, Z = scalar _ s
def CharacterLineNonsplitStatement : Prop := ForAllCharacterLines fun p _ _ M o L => ∀ V ε l, M.O1 V → (∀ i ≠ .inl o, M.z i ∈ V) → L.ProductsSpanMatrices → L.HasNoIntertwiners → ε ≠ 1 → (∀ ζ, ¬ L.CocycleExtensionSplits₂ ε ζ fun x => L.c ε l x 0) → Cv p V
def OfS : Prop := (FamiliesFromGenerators₂ → CharacterLineExists) ∧ (LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → CentreChange ∧ (LeadingTermCalculusVariant → N1 → CentreChange → IR) ∧ (LeadingTermCalculusVariant → CentreChange → NoModuleWithStandardTraces → NoIntertwinersOfSpanning) ∧ (LeadingTermCalculusVariant → CentreChange → WrongSignWeight → NonsplitExtensionExists) ∧ (UniversalCharacterExists₂ → CommutantIndependentOfCentre → FirstOrderTiedBlocks → CharacterLineNonsplitStatement)) ∧ (CharacterLineExists → IR → NoIntertwinersOfSpanning → NonsplitExtensionExists → CharacterLineNonsplitStatement → ScalarCommutantLevelExists)
end ProPGrothendieck.SurfaceGroupOuterActions.K

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Q A : Type} [Group Q] [TopologicalSpace Q] [Ring A] [Algebra ℤ_[p] A] (c : ℕ) (ι : Q →* A)
def IsContinuousUnipotent : Prop := Module.Finite ℤ_[p] A ∧ (∀ n : ℕ, IsOpen {y | ∃ z, ι y - 1 = p ^ n • z}) ∧ ∀ l : List Q, l.length = c → (l.map (ι · - 1)).prod = 0
def IsUniversalUnipotent {g : ℕ} (x : Fin g ⊕ Fin g → Q) : Prop := IsContinuousUnipotent p c ι ∧ (∀ (B : Type) [Ring B] [Algebra ℤ_[p] B] (j : Q →* B), IsContinuousUnipotent p c j → ∃ f : A →ₐ[ℤ_[p]] B, f ∘ ι = j) ∧
  ∃ (i : Fin g) (e : Module.Basis {w : List (Fin g ⊕ Fin g) // w.length < c ∧ ¬ [.inl i, .inr i] <:+: w} ℤ_[p] A), ∀ w, e w = (w.1.map fun s => ι (x s) - 1).prod
end
def ForAllMarkedGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (g : ℕ), (Fin g ⊕ Fin g → Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] g x, p ≠ 2 → ProP p Q → IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) → T p Q g x
def AT' (T : ∀ (p : ℕ) [Fact p.Prime] (Q A : Type) [Group Q] [TopologicalSpace Q] [Ring A] [Algebra ℤ_[p] A], (Q →* A) → Submodule ℤ_[p] A → (Multiplicative ℤ_[p] →ₜ* Q) → Prop) : Prop :=
  ForAllMarkedGroups fun p _ Q _ _ _ x => ∀ (A : Type) [Ring A] [Algebra ℤ_[p] A] c (ι : Q →* A) X, IsUniversalUnipotent p c ι x → T p Q A ι (Submodule.span _ (Set.range (ι · - 1))) X
def TruncatedGroupRingExists : Prop := ForAllMarkedGroups fun p _ Q _ _ _ x => ∀ c, ∃ (A : Type) (_ : Ring A) (_ : Algebra ℤ_[p] A) (ι : Q →* A), IsUniversalUnipotent p c ι x
def ConjugateOfRationallyConjugate : Prop := AT' fun p _ Q A _ _ _ _ ι J _ => ∀ x y (l : Q → ℤ_[p]) (m : ℕ) (n : A), IsZeroExtendedHom ⊤ l → IsUnit (l x) → n - p ^ m ∈ J → n * ι y = ι x * n → ∃ u, u - 1 ∈ J ∧ u * ι y = ι x * u
section
variable {p : ℕ} [Fact p.Prime] {Q A : Type} [Group Q] [TopologicalSpace Q] [Ring A] (ι : Q →* A) (X : Multiplicative ℤ_[p] →ₜ* Q) (k : MulAut Q)
def IsTangentToCone : Prop := ∃ C, ∀ n : ℕ, ∃ η u z, ι ((k ^ p ^ (n + C)) (X (ofAdd 1))) = ι (X η) + p ^ n • (u * ι (X (ofAdd 1)) - ι (X (ofAdd 1)) * u) + p ^ (2 * n) • z
def PowerKeepsLine : Prop := ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∀ t, X t ∈ O → ∃ e ≠ 0, ∀ l m : Q → ℤ_[p], IsZeroExtendedHom O l → IsZeroExtendedHom O m → (k ^ (e : ℕ)) (X t) ∈ O ∧ l (X t) * m ((k ^ e) (X t)) = l ((k ^ e) (X t)) * m (X t)
end
def ForAllUnipotentAutomorphisms (T : ∀ (p : ℕ) [Fact p.Prime] (Q A : Type) [Group Q] [TopologicalSpace Q] [Ring A] [Algebra ℤ_[p] A], (Q →* A) → Submodule ℤ_[p] A → (Multiplicative ℤ_[p] →ₜ* Q) → MulAut Q → Prop) : Prop :=
  AT' fun p _ Q A _ _ _ _ ι J X => ∀ (k : MulAut Q) (l : Q → ℤ_[p]), Continuous k → (∀ f : Q → ZMod p, IsZeroExtendedHom ⊤ f → f ∘ k = f) → IsZeroExtendedHom ⊤ l → IsUnit (l (X (ofAdd 1))) → T p Q A ι J X k
def TangentOfKeepsLine : Prop := ForAllUnipotentAutomorphisms fun _ _ _ _ _ _ _ _ ι _ X k => PowerKeepsLine X k → IsTangentToCone ι X k
def TangentIntegration₂ : Prop := ForAllUnipotentAutomorphisms fun p _ _ A _ _ _ _ ι J X k => IsTangentToCone ι X k → ∃ (b : ℤ_[p]ˣ) (m : ℕ) (n : A), n - p ^ m ∈ J ∧ n * ι (k (X (ofAdd 1))) = ι (X (ofAdd b.1)) * n
def OfN : Prop := TruncatedGroupRingExists → ConjugateOfRationallyConjugate → TangentOfKeepsLine → TangentIntegration₂ → FiniteOrbitOfAllLayers
end ProPGrothendieck.VirtuallySolubleAction

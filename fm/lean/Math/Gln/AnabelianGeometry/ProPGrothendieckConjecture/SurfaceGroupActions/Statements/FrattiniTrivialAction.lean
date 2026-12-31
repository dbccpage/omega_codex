import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing
structure Fr (p : ℕ) [Fact p.Prime] where
  (Q E : Type)
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  [e1 : Group E] [e2 : TopologicalSpace E] [e3 : IsTopologicalGroup E] [e4 : CompactSpace E] [e5 : T2Space E] [e6 : TotallyDisconnectedSpace E]
  g : ℕ
  (a b : Fin g → Q)
  j : Q →* E
  κ : E →* MulAut Q
  G : Subgroup E
  χ : E →* ℤ_[p]ˣ
  odd : p ≠ 2
  pro : ProP p Q
  sf : IsProPSurfaceGroup p a b
  con : Continuous j ∧ Continuous χ ∧ Continuous fun x : E × Q => κ x.1 x.2
  inn : ∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ κ (j q) = MulAut.conj q ∧ j q ∈ G
  geo : G.Normal ∧ IsClosed (G : Set E) ∧ G ≤ χ.ker ∧ Infinite χ.range
  h2 : ∀ (e : E) (l m : Q →* Multiplicative ℤ_[p]), Continuous l → Continuous m → om p (κ e ∘ a) (κ e ∘ b) l m = χ e * om p a b l m
  sm : ∀ (e : E) (l : Q →* Multiplicative ℤ_[p]), Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ e q / q)).toAdd
  op : ∃ N : ℕ, ∀ u v : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
    (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
    ∃ e ∈ G, ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (u i) ∧ l (κ e (b i)) = l (v i)
attribute [instance] Fr.q1 Fr.q2 Fr.q3 Fr.q4 Fr.q5 Fr.q6 Fr.e1 Fr.e2 Fr.e3 Fr.e4 Fr.e5 Fr.e6
def IteratedDifference₂ {Q A : Type} [Mul Q] [Sub A] : List Q → (Q → A) → Q → A
  | [], f => f
  | x :: l, f => fun y => IteratedDifference₂ l f (x * y) - IteratedDifference₂ l f y
def cup {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ} (r D D' : Fin g ⊕ Fin g → Matrix n n A) : A :=
  let M i : Matrix (Fin 3) (Fin 3) (Matrix n n A) := !![r i, D i, 0; 0, r i, D' i; 0, 0, r i]
  ((List.ofFn fun i => M (.inl i) * M (.inr i) * Ring.inverse (M (.inl i)) * Ring.inverse (M (.inr i))).prod 0 2).trace
def du {A n I : Type} [CommRing A] (r D : I → Matrix n n A) (i : I) : Matrix n n (DualNumber A) := .of fun k l => ⟨r i k l, D i k l⟩
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
abbrev Fr.I : Type := Fin X.g ⊕ Fin X.g
def Fr.z : X.I → X.Q := Sum.elim X.a X.b
abbrev Fr.F : Type := X.Q → ℂ_[p]
variable {X}
def IsKilledByAugmentationPower (O : Subgroup X.Q) (c : ℕ) (f : X.F) : Prop := Continuous f ∧ ∀ l : List X.Q, l.length = c → (∀ x ∈ l, x ∈ O) → IteratedDifference₂ l f = 0
def HasGeometricDifferenceBound (M δ : ℝ) (f : X.F) : Prop := Continuous f ∧ ∀ l y, ‖IteratedDifference₂ l f y‖ ≤ M * δ ^ l.length
def ActionLogarithm (e : X.E) (f : X.F) : X.F := fun q => limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)
def wd : FreeMagma X.E → X.F → X.F
  | .of e => ActionLogarithm e
  | .mul u v => fun f => wd v (wd u f) - wd u (wd v f)
def HasGeometricLetter : FreeMagma X.E → Prop
  | .of e => e ∈ X.G
  | .mul u v => HasGeometricLetter u ∨ HasGeometricLetter v
def HasGeometricBracket : FreeMagma X.E → Prop
  | .of _ => False
  | .mul u v => HasGeometricLetter u ∧ HasGeometricLetter v ∨ HasGeometricBracket u ∨ HasGeometricBracket v
abbrev GeometricWordSpace (X : Fr p) : Type := {w : FreeMagma X.E // HasGeometricBracket w} →₀ ℚ_[p]
def ev (w : GeometricWordSpace X) (f : X.F) : X.F := w.sum fun u c => c • wd u.1 f
abbrev GeneratorFreeAlgebra (X : Fr p) : Type := FreeAlgebra ℚ_[p] X.I
def HasLeadingTerm₃ (w : GeometricWordSpace X) (m : ℕ) (δ : X.I → GeneratorFreeAlgebra X) : Prop := ∀ f, IsKilledByAugmentationPower ⊤ (m + 2) f → ∀ i, ev w f (X.z i) =
  (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) (δ i)).coeff.sum fun q c => c • f q
abbrev PS (p : ℕ) [Fact p.Prime] (σ : Type) : Type := MvPowerSeries σ ℂ_[p]
variable {σ n : Type} [Fintype n] [DecidableEq n]
def cw (T : X.F → X.F) (D : X.Q → Matrix n n (PS p σ)) (q : X.Q) : Matrix n n (PS p σ) := .of fun k l I => T (fun y => D y k l I) q
variable (ρ : X.Q →* Matrix n n (PS p σ))
def IsIntegralResiduallyTrivial : Prop := ∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1
def De (D : X.Q → Matrix n n (PS p σ)) : Prop := (∀ k l I, Continuous fun q => D q k l I) ∧ ∀ x y, D (x * y) = D x * ρ y + ρ x * D y
def IsInnerUpToScalar (D : X.Q → Matrix n n (PS p σ)) : Prop := ∃ (s : PS p σ) (Z : Matrix n n (PS p σ)), s ≠ 0 ∧ ∀ q, s • D q = Z * ρ q - ρ q * Z
def HasScalarCommutant₂ : Prop := ∀ Z, (∀ q, Z * ρ q = ρ q * Z) → ∃ s, Z = scalar n s
def dF (w w' : GeometricWordSpace X) (D : X.Q → Matrix n n (PS p σ)) : PS p σ :=
  (cup (du (ρ ∘ X.z) (D ∘ X.z)) (du (cw (ev w) ρ ∘ X.z) (cw (ev w) D ∘ X.z)) (du (cw (ev w') ρ ∘ X.z) (cw (ev w') D ∘ X.z))).snd
def Gd (i : ℕ) : Prop := HasScalarCommutant₂ ρ ∧ ∀ D, De ρ D → ((∀ w w', dF ρ w w' D = 0) → IsInnerUpToScalar ρ D) ∧ ∃ (s : PS p σ) (t : X.Q → PS p σ) (c : GeometricWordSpace X →₀ PS p σ), s ≠ 0 ∧
  (∀ w ∈ c.support, HasLeadingTerm₃ w i 0) ∧ IsInnerUpToScalar ρ fun q => s • D q - t q • ρ q - c.sum fun w x => x • cw (ev w) ρ q
def IsSpecializationAt (t : σ → ℂ_[p]) (ρ' : X.Q →* Matrix n n (PS p Empty)) : Prop := (∀ i, ‖t i‖ < 1) ∧
  ∀ q k l, HasSum (fun I : σ →₀ ℕ => ρ q k l I * I.prod fun i m => t i ^ m) (ρ' q k l 0)
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ τ n : Type} [Fintype n] [DecidableEq n]
def IsRestrictionToZero (ρ : X.Q → Matrix n n (PS p (σ ⊕ τ))) (ρ0 : X.Q → Matrix n n (PS p σ)) : Prop := ∀ q k l I, ρ0 q k l I = ρ q k l (I.mapDomain .inl)
def AreCloseRepresentations (η : ℝ) (ρ ρ' : X.Q →* Matrix n n (PS p Empty)) : Prop := ∀ i k l, ‖(ρ (X.z i) - ρ' (X.z i)) k l 0‖ ≤ η
def Cov (ρ : X.Q →* Matrix n n (PS p σ)) (ρ1 : X.Q →* Matrix n n (PS p Empty)) : Prop := ∃ η > 0, ∀ ρ', IsIntegralResiduallyTrivial ρ' → AreCloseRepresentations η ρ' ρ1 → ∃ t, IsSpecializationAt ρ t ρ'
def HasFiniteImageAtOrigin (ρ : X.Q →* Matrix n n (PS p σ)) : Prop := ∀ k l, IsLocallyConstant fun q => ρ q k l 0
def IsNearIdentityScalarCentraliser (ρ : X.Q →* Matrix n n (PS p Empty)) : Prop := ∃ (u : ℂ_[p]) (Y : X.I → Matrix n n ℂ_[p]), u ≠ 0 ∧ ‖u‖ < 1 ∧ (∀ i k l, ‖Y i k l‖ ≤ 1 ∧ (ρ (X.z i) - 1) k l 0 = u * Y i k l) ∧
  ∀ Z : Matrix n n ℂ_[p], (∀ k l, ‖Z k l‖ ≤ 1) → (∀ i k l, ‖(Z * Y (.inl i) - Y (.inl i) * Z) k l‖ < 1) → ∃ s : ℂ_[p], ∀ k l, ‖Z k l - scalar n s k l‖ < 1
def AreConjugateRepresentations (ρ ρ' : X.Q →* Matrix n n (PS p Empty)) : Prop := ∃ P : GL n (PS p Empty), ∀ q, ρ q * P = P * ρ' q
def IsHomogeneousLeadingTerm (m : ℕ) (δ : X.I → GeneratorFreeAlgebra X) : Prop := (∃ w, HasLeadingTerm₃ w m δ) ∧ ∀ i, δ i ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra X)) ^ (m + 1)
def mu {A : Type} [Ring A] {g : ℕ} (Y Z : Fin g ⊕ Fin g → A) : A := ∑ i, (Y (.inl i) * Z (.inr i) - Y (.inr i) * Z (.inl i))
variable (X) in
def MemOpenCone (Y : X.I → Matrix n n ℂ_[p]) : Prop := mu Y Y = 0 ∧ ∀ Z, (∀ i, Z * Y (.inl i) = Y (.inl i) * Z) → ∃ s, Z = scalar n s
variable (X) in
def IsGenericConePoint (i : ℕ) (Y : X.I → Matrix n n ℂ_[p]) : Prop := MemOpenCone X Y ∧ ∀ ξ, mu Y ξ + mu ξ Y = 0 → ((∀ m m' δ δ', IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m' δ' →
    (mu (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ) (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ')).trace.snd = 0) → ∃ Z, ∀ k, ξ k = Z * Y k - Y k * Z) ∧
  ξ ∈ Submodule.span ℂ_[p] {ζ | (∃ Z, ∀ k, ζ k = Z * Y k - Y k * Z) ∨ (∀ k, ∃ s, ζ k = scalar n s) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm m δ ∧ ζ = FreeAlgebra.lift ℚ_[p] Y ∘ δ}
variable (p) in
abbrev Fam (Γ : Type) [Monoid Γ] := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (Γ →* Matrix ι ι ℚ_[p]) → Matrix ι ι ℂ_[p]
abbrev bc {ι κ : Type} (A : Matrix ι κ ℚ_[p]) : Matrix ι κ ℂ_[p] := A.map (algebraMap _ _)
def IsNaturalTensorDerivation {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] (χ : Γ → ℤ_[p]ˣ) (w : ℂ_[p]) (ν : Fam p Γ) : Prop := (∀ ρ : Γ →* Matrix Unit Unit ℚ_[p], (∀ e, ρ e () () = ((χ e : ℤ_[p]) : ℚ_[p])) → ν Unit ρ () () = w) ∧
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : Γ →* Matrix ι ι ℚ_[p]) (ρ' : Γ →* Matrix κ κ ℚ_[p]), Continuous ρ → Continuous ρ' →
    (∀ A : Matrix κ ι ℚ_[p], (∀ᶠ e in nhds 1, A * ρ e = ρ' e * A) → bc A * ν ι ρ = ν κ ρ' * bc A) ∧
    ∀ r : Γ →* Matrix (ι × κ) (ι × κ) ℚ_[p], (∀ e, r e = ρ e ⊗ₖ ρ' e) → ν _ r = ν ι ρ ⊗ₖ 1 + 1 ⊗ₖ ν κ ρ'
def IsOuterRepresentation (ρ : X.E →* Matrix n n ℚ_[p]) : Prop := Continuous ρ ∧ X.κ.ker ≤ ρ.ker ∧ ∀ᶠ q in nhds 1, ρ (X.j q) = 1
def TransformsBy (ρ : X.E →* Matrix n n ℚ_[p]) (φ : n → X.Q → ℚ_[p]) : Prop := Continuous ρ ∧ ∀ i, Continuous (φ i) ∧ ∀ e q, φ i (X.κ e⁻¹ q) = ∑ k, ρ e k i * φ k q
def cb (φ : n → X.Q → ℚ_[p]) (c : n → ℂ_[p]) : X.F := fun q => ∑ i, φ i q • c i
def IsInducedOperator (ν : Fam p X.E) (T : X.F → X.F) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ, TransformsBy ρ φ → ∀ c, T (cb φ c) = cb φ (ν ι ρ *ᵥ c)
def CommutesWithGeometricPart (ν : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ, IsOuterRepresentation ρ → ∀ e ∈ X.G, Commute (bc (ρ e)) (ν ι ρ)
def IsHiggsFieldIndependent (S : Set (Matrix n n ℚ_[p])) (Θ : Matrix n n ℂ_[p]) (Φ : MvPolynomial (n × n) ℂ_[p]) : Prop := ∀ T θ : Matrix n n ℂ_[p], T.charpoly = Θ.charpoly →
  (∀ A ∈ S, Commute (bc A) T ∧ Commute (bc A) θ) → T * θ = θ * T + θ → Φ.eval (fun x => (T + θ) x.1 x.2) = Φ.eval fun x => T x.1 x.2
def IsRigidFamily₂ (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ Φ, IsOuterRepresentation ρ → IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) (Θ ι ρ) Φ → ∀ e ∈ X.G,
  Φ.eval (fun x => (bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) x.1 x.2) = Φ.eval fun x => Θ ι ρ x.1 x.2
def IsHomBasisExtendedByZero (O : Subgroup X.Q) (φ : n → X.Q → ℚ_[p]) : Prop := IsOpen (O : Set X.Q) ∧ LinearIndependent ℚ_[p] φ ∧ ∀ f, f ∈ Submodule.span ℚ_[p] (Set.range φ) ↔
  Continuous f ∧ (∀ x ∉ O, f x = 0) ∧ ∀ x ∈ O, ∀ y ∈ O, f (x * y) = f x + f y
def IsPolynomialInHomsOn (V : Subgroup X.Q) (f : X.F) : Prop := (fun v : V => f v) ∈ Algebra.adjoin ℂ_[p] {φ : V → ℂ_[p] | FreeProPHodgeTateWeights.isContinuousHomToCp p V φ}
def IsMultiplicationOnMetabelianJets (T : X.F → X.F) : Prop := ∀ (V : Subgroup X.Q) (c : ℕ), IsOpen (V : Set X.Q) → ∃ l w : V →₀ ℂ_[p], (w.sum fun _ x => x) = 0 ∧
  (∀ f h, IsPolynomialInHomsOn V f → IsPolynomialInHomsOn V h → IsKilledByAugmentationPower V c f → IsKilledByAugmentationPower V c h → (l.sum fun y x => x * (f y * h y)) = (l.sum fun y x => x * f y) * h 1 + f 1 * l.sum fun y x => x * h y) ∧
  ∀ f, IsKilledByAugmentationPower V c f → (∀ x ∉ V, f x = 0) → (IsPolynomialInHomsOn V f → ∀ v ∈ V, T f v = 0) ∧ ((∀ y ∈ V, IsPolynomialInHomsOn V fun v => f (v * y) - f v) → ∀ v ∈ V,
    T f v = (l.sum fun y x => x * (f (y * v) - f y)) + w.sum fun y x => x * (f (v * y) - f y))
def HasOrbitRank (x : X.Q) (c j : ℕ) : Prop := ∃ (u : Fin j → X.G) (f : Fin j → X.F), (∀ i, IsKilledByAugmentationPower ⊤ c (f i) ∧ ∀ y z, f i (y * z) = f i (z * y)) ∧ (of fun i k => ActionLogarithm (u i).1 (f k) x).det ≠ 0
variable (X) in
def PolynomialFunctionStabilizer (c m : ℕ) : Set X.Q := {q | ∀ f : X.Q → ZMod (p ^ m), IsLocallyConstant f → (∀ l, l.length = c → IteratedDifference₂ l f = 0) → ∀ y, f (y * q) = f y}
variable {H : Subgroup (padicInertiaSubgroup p)}
abbrev cH (s : H) : ℤ_[p]ˣ := inertiaCyclotomicChar p s.1
def IsSenOperator (ρ : H →* Matrix n n ℚ_[p]) (Θ : Matrix n n ℂ_[p]) : Prop := ∃ P : GL n ℂ_[p], ∀ᶠ s : H in nhds 1, ∀ l : ℤ_[p], ‖l‖ < 1 →
  exp (zC p l) = zC p (cH s) → bc (ρ s) * P.1.map (s.1 • ·) = exp (zC p l • Θ) * P
def IsInertiaSectionWithSenOperators (s : H →* X.E) (Θ : Fam p X.E) : Prop := IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ (∀ t, X.χ (s t) = cH t) ∧ IsNaturalTensorDerivation X.χ 1 Θ ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : X.E →* Matrix ι ι ℚ_[p]), Continuous ρ → IsSenOperator (ρ.comp s) (Θ ι ρ)
def IsNilpotentPart (Θ ν : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ, IsNilpotent (ν ι ρ) ∧ Commute (Θ ι ρ) (ν ι ρ) ∧ Module.End.IsSemisimple (toLin' (Θ ι ρ - ν ι ρ))
def PowerTraceConditionOutside (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy ρ φ → IsHomBasisExtendedByZero O φ → ∀ q ∉ O, ∀ j ≥ 1, (bc (ρ (X.j q)) * Θ ι ρ ^ j).trace = (-1) ^ j
def HasIntegralEigenvalues₂ (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy ρ φ → IsHomBasisExtendedByZero O φ → ∀ z, (Θ ι ρ).charpoly.IsRoot z → ∃ k : ℤ, z = k
end
def ForAllFrattiniTrivialActions (T : ∀ (p : ℕ) [Fact p.Prime], Fr p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] X, T p X
def ForAllIntegralFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (σ n : Type) [Fintype n] [DecidableEq n], (X.Q →* Matrix n n (PS p σ)) → Prop) : Prop :=
  ForAllFrattiniTrivialActions fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] [Nonempty n] ρ, IsIntegralResiduallyTrivial ρ → T p X σ n ρ
def ForAllInertiaSections (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (H : Subgroup (padicInertiaSubgroup p)), (H →* X.E) → Fam p X.E → Prop) : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ H s Θ, IsInertiaSectionWithSenOperators s Θ → T p X H s Θ
def LogarithmConvergenceBounds : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (ActionLogarithm e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByAugmentationPower O c f → ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f) ∧
  (∀ f e, IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c (ActionLogarithm e f)) ∧ ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByAugmentationPower O c f → ∃ x, f = cb φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByAugmentationPower O c (cb φ x))
def WordsAreLogarithmCombinations : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (O : Subgroup X.Q) c w, IsOpen (O : Set X.Q) → HasGeometricLetter w → ∃ x : X.G →₀ ℚ_[p], ∀ f, IsKilledByAugmentationPower O c f → wd w f = x.sum fun u r => r • ActionLogarithm u.1 f
def FamiliesDerivationsFromGenerators : Prop := (ForAllFrattiniTrivialActions fun p _ X => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α β : Fin X.g → GL n (PS p σ)), rel α β = 1 →
    (∀ i k l I, ‖(Sum.elim α β i).1 k l I‖ ≤ 1 ∧ ‖((Sum.elim α β i).1 - 1) k l 0‖ < 1) → ∃! ρ, IsIntegralResiduallyTrivial ρ ∧ ∀ i, ρ (X.z i) = (Sum.elim α β i).1) ∧
  ForAllIntegralFamilies fun p _ X σ n _ _ ρ => (∀ r < 1, 0 < r → ∃ δ < 1, ∀ k l (I : σ →₀ ℕ), HasGeometricDifferenceBound (r⁻¹ ^ I.degree) δ fun q => ρ q k l I) ∧ (∀ w, De ρ (cw (ev w) ρ)) ∧
    (∀ D, De ρ D → ∀ k l I, ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ fun q => D q k l I) ∧ (HasFiniteImageAtOrigin ρ → ∃ O : OpenNormalSubgroup X.Q, ∀ k l (I : σ →₀ ℕ), IsKilledByAugmentationPower O.toSubgroup (I.degree + 1) fun q => ρ q k l I) ∧
    ∀ ξ : X.I → Matrix n n (PS p σ), (∃! D, De ρ D ∧ D ∘ X.z = ξ) ↔ ∀ α β : Fin X.g → GL n (DualNumber (PS p σ)), (∀ i, (Sum.elim α β i).1 = du (ρ ∘ X.z) ξ i) → rel α β = 1
def WordGrading : Prop := ForAllFrattiniTrivialActions fun p _ X => ∃ e : X.E →₀ ℚ_[p], ∀ Eu : X.F → X.F, (∀ f, Eu f = e.sum fun u r => r • ActionLogarithm u f) → (∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → Eu f = f) ∧
  (∀ (w : GeometricWordSpace X) c, ∃ v : Fin c → GeometricWordSpace X, (∀ f, IsKilledByAugmentationPower ⊤ c f → ev w f = ∑ m, ev (v m) f ∧ ∀ m, ev (v m) (Eu f) - Eu (ev (v m) f) = (m : ℂ_[p]) • ev (v m) f) ∧
    ∀ m : Fin c, m + 2 ≤ c → ∃ δ, HasLeadingTerm₃ (v m) m δ ∧ IsHomogeneousLeadingTerm m δ) ∧
  (∀ M ∈ LieAlgebra.Symplectic.sp (Fin X.g) ℚ_[p], IsHomogeneousLeadingTerm 0 fun i => (∑ k, M i k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) ∧
  ∀ m δ, IsHomogeneousLeadingTerm m δ → ∃ δ' : X.I → GeneratorFreeAlgebra X, IsHomogeneousLeadingTerm m δ' ∧ HasLeadingTerm₃ 0 m (δ - δ') ∧ ∀ i, δ' i ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra X) (Set.range (FreeAlgebra.ι ℚ_[p]))
def NonScalarLeadingTerm : Prop := ForAllFrattiniTrivialActions fun p _ X => ∃ m ≥ 1, ∃ δ, IsHomogeneousLeadingTerm m δ ∧ ∃ x v : X.I → ℂ_[p], mu x v = 0 ∧
  (fun i => FreeAlgebra.lift ℚ_[p] (fun k => !![x k, v k; 0, 0]) (δ i) 0 1) ∉ Submodule.span ℂ_[p] {x, v}
def N1 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∃ m ≥ 1, Even m ∧ ∃ (o : Fin X.g) (η : ℝ), 0 < η ∧ ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ y : X.I → GeneratorFreeAlgebra X,
  (∀ i, y i = ∑ k, S i k • FreeAlgebra.ι ℚ_[p] k) →
  ∀ l ≥ 1, ∀ M ∈ LieAlgebra.Symplectic.sp (Fin X.g) ℚ_[p], (∀ i k, M i k ≠ 0 → i.elim id id ≠ o ∧ k.elim id id ≠ o) → ∃ δ, IsHomogeneousLeadingTerm (m * l) δ ∧
    (∀ i ≠ .inr o, ∑ k, S i k • δ k = (fun t => ⁅y (.inl o), t⁆)^[m * l] (∑ k, M i k • y k)) ∧
    mu δ (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ = 0 ∧ ∀ (φ : GeneratorFreeAlgebra X →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0
def GoodPointsDenseInCone : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (n : Type) [Fintype n] [DecidableEq n] i (Y : X.I → Matrix n n ℂ_[p]), 3 ≤ Fintype.card n → MemOpenCone X Y → ∀ η > 0,
  ∃ Z, IsGenericConePoint X i Z ∧ ∀ k l m, ‖Z k l m - Y k l m‖ ≤ η
def FamilyLeadingTerms : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (n : Type) [Fintype n] [DecidableEq n] (α : X.Q →* Matrix n n (PS p Unit)) i, IsIntegralResiduallyTrivial α → (∀ q k l, (α q - 1) k l 0 = 0) →
  IsGenericConePoint X i (fun k => of fun l m => α (X.z k) l m (.single () 1)) → Gd α i
def RankAtLeastThreeRepresentation : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p Empty)) i, 3 ≤ Fintype.card n → IsIntegralResiduallyTrivial ρ → IsNearIdentityScalarCentraliser ρ →
  HasScalarCommutant₂ ρ ∧ ∃ (α : X.Q →* Matrix n n (PS p Unit)) (t : _), IsIntegralResiduallyTrivial α ∧ (∀ q k l, (α q - 1) k l 0 = 0) ∧ Gd α i ∧ IsSpecializationAt α t ρ
def IntegralFamilyIdentityPrinciple : Prop := ForAllIntegralFamilies fun p _ _ σ _ _ _ ρ => (∀ t : σ → ℂ_[p], (∀ i, ‖t i‖ < 1) → ∃ ρ', IsSpecializationAt ρ t ρ' ∧ IsIntegralResiduallyTrivial ρ') ∧ ∀ t ρ', IsSpecializationAt ρ t ρ' → (HasScalarCommutant₂ ρ' → HasScalarCommutant₂ ρ) ∧ ∀ i,
  (Gd ρ' i → Gd ρ i) ∧ (Gd ρ i → ∀ η > 0, ∃ t' ρ'', IsSpecializationAt ρ t' ρ'' ∧ Gd ρ'' i ∧ AreCloseRepresentations η ρ'' ρ') ∧ ∀ ρ'', IsIntegralResiduallyTrivial ρ'' → AreConjugateRepresentations ρ' ρ'' → Gd ρ' i → Gd ρ'' i
def FamilyThickening : Prop := ForAllIntegralFamilies fun p _ X σ n _ _ ρ0 => ∀ t ρ1, IsSpecializationAt ρ0 t ρ1 → HasScalarCommutant₂ ρ1 → ∃ (d : ℕ) (ρ : X.Q →* Matrix n n (PS p (σ ⊕ Fin d))), IsIntegralResiduallyTrivial ρ ∧ IsRestrictionToZero ρ ρ0 ∧ Cov ρ ρ1
def TriangularFamily : Prop := ForAllIntegralFamilies fun p _ X σ n _ _ si => ∃ (ρ : X.Q →* Matrix (n ⊕ Option n) (n ⊕ Option n) (PS p (σ ⊕ Unit))) (t : _) (ρ1 ρ2 : _), IsIntegralResiduallyTrivial ρ ∧ IsSpecializationAt ρ t ρ1 ∧ IsIntegralResiduallyTrivial ρ2 ∧ IsNearIdentityScalarCentraliser ρ2 ∧
  AreConjugateRepresentations ρ1 ρ2 ∧ (∀ q k l, ρ q k l 0 = fromBlocks (si q) 0 0 1 k l 0) ∧ ∀ T : X.F →ₗ[ℂ_[p]] X.F, IsInnerUpToScalar ρ (cw T ρ) → IsInnerUpToScalar si (cw T si)
def FamilyMinors : Prop := ForAllIntegralFamilies fun p _ X σ n _ _ ρ0 => ∀ (τ : Type) [Finite τ] (ρ : X.Q →* Matrix n n (PS p (σ ⊕ τ))) D D0, IsIntegralResiduallyTrivial ρ → IsRestrictionToZero ρ ρ0 → IsRestrictionToZero D D0 → De ρ D → HasScalarCommutant₂ ρ0 → IsInnerUpToScalar ρ D → IsInnerUpToScalar ρ0 D0
def DerivationCupProduct : Prop := ForAllIntegralFamilies fun p _ X _ _ _ _ ρ => ∀ D D', De ρ D → De ρ D' → (IsInnerUpToScalar ρ D ∨ IsInnerUpToScalar ρ D' → cup (ρ ∘ X.z) (D ∘ X.z) (D' ∘ X.z) = 0) ∧
  ∀ e, cup (ρ ∘ X.κ e ∘ X.z) (D ∘ X.κ e ∘ X.z) (D' ∘ X.κ e ∘ X.z) = zC p (X.χ e) • cup (ρ ∘ X.z) (D ∘ X.z) (D' ∘ X.z)
def UnboundedOrbitRank : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ x : X.Q, x ≠ 1 → ∀ j, ∃ c, HasOrbitRank x c j
def NoFixedCyclicClass : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ x : X.Q, x ≠ 1 → ∀ U : OpenSubgroup X.E, ∃ e ∈ U, ∀ q, X.κ e x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def LargeOrbitsLoewyLength : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (O : OpenNormalSubgroup X.Q) j, ∃ c c' : ℕ, ∀ m ≥ 1, ∃ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabilizer X c m ∧ N ≤ O ∧
  (∀ f : X.Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → ∀ l, l.length = c' * p ^ m → IteratedDifference₂ l f = 0) ∧
  ∀ q ∉ O, ∀ S : Subgroup X.G, (∀ u, u ∈ S ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c' * S.index
def InducedOperatorExists : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ w ν, IsNaturalTensorDerivation X.χ w ν → ∃ T : X.F →ₗ[ℂ_[p]] X.F, IsInducedOperator ν T ∧ (∀ (O : Subgroup X.Q) c f h, IsOpen (O : Set X.Q) → IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c h →
    IsKilledByAugmentationPower O c (T f) ∧ T (f * h) = T f * h + f * T h ∧ (IsLocallyConstant f → T f = 0)) ∧
  ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ)), IsIntegralResiduallyTrivial ρ → HasFiniteImageAtOrigin ρ → De ρ (cw T ρ)
def InducedOperatorFirstStatement : Prop := ForAllIntegralFamilies fun _ _ X _ _ _ _ ρ => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometricPart ν → IsInducedOperator ν T → HasFiniteImageAtOrigin ρ → ∀ w w', dF ρ w w' (cw T ρ) = 0
def InducedOperatorSecondStatement : Prop := ForAllIntegralFamilies fun _ _ X _ _ _ _ ρ => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometricPart ν → IsInducedOperator ν T → HasFiniteImageAtOrigin ρ → IsInnerUpToScalar ρ (cw T ρ)
def InducedOperatorMultiplication : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometricPart ν → IsInducedOperator ν T → IsMultiplicationOnMetabelianJets T
def SenTheoryOnInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), p ≠ 2 → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ Θ : Fam p H, IsNaturalTensorDerivation cH 1 Θ ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]), Continuous ρ → (∀ T, IsSenOperator ρ T ↔ T = Θ ι ρ) ∧ ∃ U : OpenSubgroup H, ∀ (k : ℤ) v, Θ ι ρ *ᵥ v = (k : ℂ_[p]) • v →
    v ∈ Submodule.span ℂ_[p] {u | ∀ s ∈ U, bc (ρ s) *ᵥ (fun i => s.1 • u i) = zC p (cH s) ^ k • u}
def InertiaRepresentationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (padicInertiaSubgroup p)), p ≠ 2 → IsOpen (H : Set (padicInertiaSubgroup p)) → ∃ (C : ℝ) (A : ℕ), ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (ρ : H →* Matrix ι ι ℚ_[p]) (N : ℕ) (k : ι → Fin N) Θ, Continuous ρ → (∀ s i j, ‖ρ s i j‖ ≤ 1 ∧ (¬ k i < k j → ‖(ρ s - 1) i j‖ < 1)) → IsSenOperator ρ Θ → ∀ i j, ‖Θ i j‖ ≤ C * N ^ A
def FamilyJordanDecomposition : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ Θ, IsNaturalTensorDerivation X.χ 1 Θ → ∃ ν, IsNilpotentPart Θ ν ∧ IsNaturalTensorDerivation X.χ 0 ν ∧ (IsRigidFamily₂ Θ → CommutesWithGeometricPart ν)
def PowerTraceOfRigid : Prop := ForAllInertiaSections fun _ _ _ _ _ Θ => IsRigidFamily₂ Θ → PowerTraceConditionOutside Θ
def IntegralEigenvaluesOfRigid : Prop := ForAllFrattiniTrivialActions fun _ _ X => ∀ Θ, IsNaturalTensorDerivation X.χ 1 Θ → IsRigidFamily₂ Θ → PowerTraceConditionOutside Θ → HasIntegralEigenvalues₂ Θ
def G1 : Prop := ForAllInertiaSections fun p _ X H s Θ => ∀ ν T, IsNilpotentPart Θ ν → IsNaturalTensorDerivation X.χ 0 ν → IsInducedOperator ν T → IsMultiplicationOnMetabelianJets T → HasIntegralEigenvalues₂ Θ → FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s)
def UniformWeightsOfMetabelian : Prop := ForAllInertiaSections fun p _ X _ s Θ => ∀ ν T, IsNilpotentPart Θ ν → IsNaturalTensorDerivation X.χ 0 ν → IsInducedOperator ν T → IsMultiplicationOnMetabelianJets T → HasIntegralEigenvalues₂ Θ → UniformWeights.J1 p (X.κ.comp s)
def UniformSenWeights : Prop := ForAllInertiaSections fun p _ X H s Θ => PowerTraceConditionOutside Θ → FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s) → ∃ m, SenWeightsSurfaceGroups.Unif p (X.κ.comp s) m
def WW : Prop := ForAllInertiaSections fun p _ X H s Θ => IsRigidFamily₂ Θ → FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s) ∧ CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p (X.κ.comp s)
def RelativeSenInput : Prop := AWs fun p _ _ _ _ _ _ _ d ρ O => ∀ V ∈ O, ∃ Θ, Sen p ρ V Θ ∧ (∀ (w : _ → ℤ) (P : GL (Fin d) ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → IsHodgeTateWithWeights p ρ V w) ∧
  ∀ W ∈ O, ∀ Ξ, Sen p ρ W Ξ → ∀ Φ, IsHiggsFieldIndependent {A | ∀ s, Commute A ((ρ s).1.map (↑))} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
def FrattiniTrivialActionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] g, p ≠ 2 → 2 ≤ g → ∃ X : Fr p, X.g = g
def FrattiniActionImplications : Prop := (LogarithmConvergenceBounds → WordsAreLogarithmCombinations) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators) ∧ (LogarithmConvergenceBounds → WordsAreLogarithmCombinations → WordGrading) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → WordGrading → NonScalarLeadingTerm) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → WordGrading → NonScalarLeadingTerm → N1) ∧ (WordGrading → N1 → GoodPointsDenseInCone) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → FamilyLeadingTerms ∧ IntegralFamilyIdentityPrinciple) ∧ (FamiliesDerivationsFromGenerators → GoodPointsDenseInCone → FamilyLeadingTerms → RankAtLeastThreeRepresentation) ∧
  (FamiliesDerivationsFromGenerators → FamilyThickening ∧ TriangularFamily ∧ FamilyMinors ∧ DerivationCupProduct) ∧ (LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → RankAtLeastThreeRepresentation → IntegralFamilyIdentityPrinciple → FamilyThickening → TriangularFamily → UnboundedOrbitRank) ∧ (LogarithmConvergenceBounds → UnboundedOrbitRank → NoFixedCyclicClass ∧ LargeOrbitsLoewyLength) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → InducedOperatorExists) ∧ (LogarithmConvergenceBounds → WordsAreLogarithmCombinations → FamiliesDerivationsFromGenerators → InducedOperatorExists → DerivationCupProduct → InducedOperatorFirstStatement) ∧
  (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → InducedOperatorExists → InducedOperatorFirstStatement → RankAtLeastThreeRepresentation → IntegralFamilyIdentityPrinciple → FamilyThickening → TriangularFamily → FamilyMinors → InducedOperatorSecondStatement) ∧ (LogarithmConvergenceBounds → FamiliesDerivationsFromGenerators → InducedOperatorExists → InducedOperatorSecondStatement → InducedOperatorMultiplication) ∧ (LogarithmConvergenceBounds → SenTheoryOnInertia → InertiaRepresentationBound → LargeOrbitsLoewyLength → PowerTraceOfRigid) ∧ (LogarithmConvergenceBounds → InducedOperatorExists → SenTheoryOnInertia → G1 ∧ UniformWeightsOfMetabelian ∧ UniformSenWeights) ∧
  (InducedOperatorExists → FamilyJordanDecomposition → InducedOperatorMultiplication → PowerTraceOfRigid → IntegralEigenvaluesOfRigid → G1 → UniformWeightsOfMetabelian → UniformSenWeights → WW) ∧ (RelativeSenInput → SenTheoryOnInertia → WW → NoFixedCyclicClass → SurfaceActionLimitTower.OpenImageImpliesWeights)
end ProPGrothendieck.SurfaceGroupOuterActions

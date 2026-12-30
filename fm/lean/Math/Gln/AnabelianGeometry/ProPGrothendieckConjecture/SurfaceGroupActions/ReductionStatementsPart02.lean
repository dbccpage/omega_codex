import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
structure CoordinatisedFunctionField (k : Type) [Field k] where
  F : Type
  [f : Field F]
  [a : Algebra (RatFunc k) F]
  [d : FiniteDimensional (RatFunc k) F]
  [c : Algebra k F]
  [t : IsScalarTower k (RatFunc k) F]
attribute [instance] CoordinatisedFunctionField.f CoordinatisedFunctionField.a CoordinatisedFunctionField.d CoordinatisedFunctionField.c CoordinatisedFunctionField.t
structure IsResidueMap₂ {K k : Type} [Field K] [Field k] (O : ValuationSubring K) (π : K → k) : Prop where
  add : ∀ a ∈ O, ∀ b ∈ O, π (a + b) = π a + π b
  mul : ∀ a ∈ O, ∀ b ∈ O, π (a * b) = π a * π b
  ker : ∀ a ∈ O, π a = 0 ↔ O.valuation a < 1
  sur : ∀ y, ∃ a ∈ O, π a = y
structure GenusWeightedGraph where
  (V H : Type)
  [v : Fintype V]
  [h : Fintype H]
  s : H → V
  ι : H → H
  inv : ∀ η, ι (ι η) = η ∧ ι η ≠ η
  g : V → ℕ
attribute [instance] GenusWeightedGraph.v GenusWeightedGraph.h
namespace GenusWeightedGraph
variable (Y : GenusWeightedGraph)
def Br (η : Y.H) : Prop := ∃ A : Set Y.V, ∀ θ, (Y.s θ ∈ A ∧ Y.s (Y.ι θ) ∉ A) ↔ θ = η
def GraphVertexCondition (v : Y.V) : Prop := 0 < Y.g v ∨ ∃ η, Y.s η = v ∧ ¬ Y.Br η
def dg (v : Y.V) : ℤ := 2 * Y.g v - 2 + {η | Y.s η = v}.ncard
def dp (v : Y.V) : ℤ := 2 * Y.g v - 2 + {η | Y.s η = v ∧ ¬ Y.Br η}.ncard
def eu : ℤ := ∑ v, Y.dg v
def IsConnectedGraph : Prop := Nonempty Y.V ∧ ∀ φ : Y.V → Prop, (∀ η, φ (Y.s η) → φ (Y.s (Y.ι η))) → ∀ v w, φ v → φ w
def IsConnectedWithoutBridges : Prop := ∀ φ : Y.V → Prop, (∀ η, ¬ Y.Br η → φ (Y.s η) → φ (Y.s (Y.ι η))) → ∀ v w, Y.GraphVertexCondition v → Y.GraphVertexCondition w → φ v → φ w
def IsSemistableGraph : Prop := ∀ v, 0 ≤ Y.dg v
def Big : Prop := ∀ v, 0 < Y.dp v → 3 ≤ Y.dp v
def HalfEdgeWeightCondition {K : Type} [Field K] (a : Y.H → K) : Prop := (∀ η, a (Y.ι η) = -a η) ∧ ∀ v, ∑ η with Y.s η = v, a η = 0
structure Ac (Γ : Type) [Group Γ] where
  V : Γ →* Equiv.Perm Y.V
  H : Γ →* Equiv.Perm Y.H
  s : ∀ γ η, Y.s (H γ η) = V γ (Y.s η)
  ι : ∀ γ η, Y.ι (H γ η) = H γ (Y.ι η)
variable {Y} {Γ : Type} [Group Γ] (A : Y.Ac Γ) (G : Subgroup Γ) (Z : GenusWeightedGraph) (q : Y.V → Z.V) (r : Y.H → Z.H)
structure IsGraphQuotient : Prop where
  sq : q.Surjective ∧ ∀ v w, q v = q w ↔ ∃ γ ∈ G, A.V γ v = w
  sr : r.Surjective ∧ ∀ η θ, r η = r θ ↔ ∃ γ ∈ G, A.H γ η = θ
  s : ∀ η, Z.s (r η) = q (Y.s η) ∧ Z.ι (r η) = r (Y.ι η)
  hu : ∀ v, Y.dg v = {γ ∈ G | A.V γ v = v}.ncard * Z.dg (q v)
def Km (p : ℕ) : Prop := ∃ x : Z.H → G, (∀ η (γ : G), γ ∈ Subgroup.zpowers (x (r η)) ↔ A.H γ η = η) ∧
  (∀ (χ : G →* Multiplicative (ZMod p)) w, ∏ θ with Z.s θ = w, χ (x θ) = 1) ∧
  ∀ v, {γ ∈ G | A.V γ v = v}.ncard ≤ p ^ (2 * Z.g (q v)) * Nat.card (Subgroup.closure (x '' {θ | Z.s θ = q v}))
def S1 : Prop := ∀ v, Z.GraphVertexCondition (q v) → ∃ γ ∈ G, γ ≠ 1 ∧ A.V γ v = v
def S2 : Prop := ∀ η, Z.Br (r η) → ∀ γ ∈ G, A.H γ η = η → γ = 1
end GenusWeightedGraph
def IsElementaryAbelianQuotient (p : ℕ) {Γ : Type} [Group Γ] (G G' : Subgroup Γ) : Prop := ∀ a ∈ G', a ^ p ∈ G ∧ ∀ b ∈ G', a * b * a⁻¹ * b⁻¹ ∈ G
def HasTwoElementaryLayers (p : ℕ) (Γ : Type) [Group Γ] (r : ℤ) : Prop := p.Prime ∧ p ≠ 2 ∧ Finite Γ ∧ IsPGroup p Γ ∧ 0 < r ∧ ∃ (G G' : Subgroup Γ) (m n : ℕ), G.Normal ∧ G ≤ G' ∧ IsElementaryAbelianQuotient p ⊥ G ∧ IsElementaryAbelianQuotient p G G' ∧
  Nat.card G = p ^ m ∧ Nat.card G' = p ^ (m + n) ∧ r = p ^ m * (m - 2) ∧ (m : ℤ) - 2 = p ^ n * (n - 2)
section
variable {k : Type} [Field k]
def RatFuncHasValueAt (u : RatFunc k) : Option k → k → Prop
  | some x, a => u.denom.eval x ≠ 0 ∧ a = u.eval (RingHom.id k) x
  | none, a => u = RatFunc.C a ∨ (u - RatFunc.C a).intDegree < 0
def rs (u : RatFunc k) : Option k → k
  | some x => res (Polynomial.X - Polynomial.C x) u
  | none => resInfty u
namespace CoordinatisedFunctionField
variable (M : CoordinatisedFunctionField k)
abbrev FunctionFieldPlace : Type := Place k M.F
def x : M.F := algebraMap (RatFunc k) M.F RatFunc.X
abbrev κ : k →+* M.F := algebraMap k M.F
def deg : ℕ := Module.finrank (RatFunc k) M.F
variable {M} (P : M.FunctionFieldPlace)
def ev (f : M.F) : k := if f ∈ P.1 then Classical.epsilon fun a => P.1.valuation (f - M.κ a) < 1 else 0
def xp : Option k := if M.x ∈ P.1 then some (ev P M.x) else none
def e : ℤ := if M.x ∈ P.1 then ord P (M.x - M.κ (ev P M.x)) else -ord P M.x
def LiesOutside (B : Finset k) : Prop := M.x ∈ P.1 ∧ ev P M.x ∉ B
def IsEtaleOutside (M : CoordinatisedFunctionField k) (B : Finset k) : Prop := ∀ P : M.FunctionFieldPlace, LiesOutside P B → e P = 1
def U (D m : k → Prop) (ρ : k) (u : M.F) : Set M.FunctionFieldPlace := {Q | M.x ∈ Q.1 ∧ D ((ev Q M.x - ev P M.x) / ρ) ∧ m (ev Q u - 1)}
def IsSheetFunction (D m : k → Prop) (B : Finset k) (ρ : k) (u : M.F) : Prop := ρ ≠ 0 ∧ P ∈ U P D m ρ u ∧ ∀ z, D ((z - ev P M.x) / ρ) → z ∉ B ∧ (∃! Q, Q ∈ U P D m ρ u ∧ ev Q M.x = z) ∧
  ∀ Q : M.FunctionFieldPlace, xp Q = some z → u ∈ Q.1 ∧ (m (ev Q u) ∨ m (ev Q u - 1))
end CoordinatisedFunctionField
end
structure NodalCurve (k : Type) [Field k] where
  (V H : Type)
  [v : Fintype V]
  [h : Fintype H]
  C : V → CoordinatisedFunctionField k
  nd : H → Σ v, (C v).FunctionFieldPlace
  inj : nd.Injective
  ι : H → H
  inv : ∀ η, ι (ι η) = η ∧ ι η ≠ η
attribute [instance] NodalCurve.v NodalCurve.h
namespace NodalCurve
variable {k : Type} [Field k] (X : NodalCurve k)
abbrev Pt : Type := Σ v, (X.C v).FunctionFieldPlace
abbrev Fn : Type := ∀ v, (X.C v).F
def G : GenusWeightedGraph := { V := X.V, H := X.H, s := fun η => (X.nd η).1, ι := X.ι, inv := X.inv, g := fun v => gen k (X.C v).F }
def x : X.Fn := fun v => (X.C v).x
def NodalPointRelation (z w : X.Pt) : Prop := ∃ η, X.nd η = z ∧ X.nd (X.ι η) = w
variable {X}
def ev (f : X.Fn) (z : X.Pt) : k := CoordinatisedFunctionField.ev z.2 (f z.1)
def d (f : X.Fn) : X.Fn := fun v => dx k _ (f v)
def lo (f : X.Fn) (z : X.Pt) : ℤ := formOrder₂ z.2 (f z.1) + if z ∈ Set.range X.nd then 1 else 0
def re (f : X.Fn) (η : X.H) : k := placeResidue (X.nd η).2 (f (X.nd η).1)
def NodalVanishesAt (f : X.Fn) (z : X.Pt) : Prop := f z.1 = 0 ∨ 0 < lo f z
def W (X : NodalCurve k) : Set X.Fn := {f | (∀ z : X.Pt, f z.1 = 0 ∨ 0 ≤ lo f z) ∧ ∀ η, re f (X.ι η) = -re f η}
def FormTupleCondition {h : ℕ} (ω : Fin h → X.Fn) : Prop := LinearIndependent k ω ∧ (Submodule.span k (Set.range ω) : Set X.Fn) = X.W
def IsAdmissibleNodalCurve (X : NodalCurve k) (B : Finset k) (h : ℕ) : Prop := X.G.IsConnectedGraph ∧ X.G.IsSemistableGraph ∧ X.G.eu = 2 * h - 2 ∧ B.Nonempty ∧ (∀ v, (X.C v).IsEtaleOutside B) ∧ ∀ η, ∃ b ∈ B, CoordinatisedFunctionField.xp (X.nd η).2 = some b
structure Ac (X : NodalCurve k) (Γ : Type) [Group Γ] extends X.G.Ac Γ where
  P : Γ →* Equiv.Perm X.Pt
  F : Γ →* (X.Fn ≃ₐ[RatFunc k] X.Fn)
  pv : ∀ γ z, (P γ z).1 = V γ z.1
  ph : ∀ γ η, X.nd (H γ η) = P γ (X.nd η)
  fv : ∀ γ f v, F γ f (V γ v) = 0 ↔ f v = 0
  fp : ∀ γ f z, F γ f (P γ z).1 ∈ (P γ z).2.1 ↔ f z.1 ∈ z.2.1
  fr : ∀ γ z, P γ z = z → γ = 1 ∨ z ∈ Set.range X.nd
structure Sk (X : NodalCurve k) (D m : k → Prop) (B : Finset k) where
  P : X.Pt
  ρ : k
  u : X.Fn
  ok : CoordinatisedFunctionField.IsSheetFunction P.2 D m B ρ (u P.1)
def Sk.U {D m : k → Prop} {B : Finset k} (S : X.Sk D m B) : Set X.Pt := Sigma.mk S.P.1 '' CoordinatisedFunctionField.U S.P.2 D m S.ρ (S.u S.P.1)
def Sk.jt {D m : k → Prop} {B : Finset k} (S : X.Sk D m B) (e : ℕ) (f : X.Fn) : k := S.ρ ^ (e + 1) * ev (d^[e] f) S.P
def SectionFamilyCondition {D m : k → Prop} {B : Finset k} {n : ℕ} (S : Fin n → X.Sk D m B) (f : X.Fn) (T : k → k → Prop) : Prop := (∀ z, NodalVanishesAt f z ↔ ∃ j, z = (S j).P) ∧
  (∀ j, ∀ z ∈ (S j).U, T ((S j).ρ ^ 2 * ev f z) (ev X.x z - ev X.x (S j).P)) ∧ Pairwise fun j l => Disjoint (S j).U (S l).U
def NodalFunctionCondition (B : Finset k) (T : k → Prop) (f : X.Fn) : Prop := ∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → ∃ b ∈ B, T (ev f z * (ev X.x z - b))
end NodalCurve
section
variable {K k : Type} [Field K] [Field k] (O : ValuationSubring K) (π : K → k)
abbrev sm (a : K) : Prop := O.valuation a < 1
def G0 (c ρ : K) (u : RatFunc K) (u' : RatFunc k) : Prop := ∃ (A B : Polynomial K) (A' B' : Polynomial k), (∀ i, A.coeff i ∈ O ∧ B.coeff i ∈ O ∧ A'.coeff i = π (A.coeff i) ∧ B'.coeff i = π (B.coeff i)) ∧ B' ≠ 0 ∧
  u * Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) B = Polynomial.aeval ((RatFunc.X - RatFunc.C c) / RatFunc.C ρ) A ∧ u' * algebraMap _ _ B' = algebraMap _ _ A'
def IsGaussValuation₂ (M : CoordinatisedFunctionField K) (c ρ : K) (R : ValuationSubring M.F) : Prop := (∀ a, M.κ a ∈ R ↔ a ∈ O) ∧ ∀ a ∈ O, R.valuation ((M.x - M.κ c) / M.κ ρ - M.κ a) = 1
structure Fa (M : CoordinatisedFunctionField K) {I : Type} (c ρ : I → K) where
  V : Type
  [v : Fintype V]
  i : V → I
  R : V → ValuationSubring M.F
  F : V → CoordinatisedFunctionField k
  r : ∀ v, M.F → (F v).F
  rs : ∀ v, IsResidueMap₂ (R v) (r v)
  ga : ∀ v, IsGaussValuation₂ O M (c (i v)) (ρ (i v)) (R v)
  cs : ∀ v, ∀ a ∈ O, r v (M.κ a) = (F v).κ (π a)
  tx : ∀ v, r v ((M.x - M.κ (c (i v))) / M.κ (ρ (i v))) = (F v).x
  all : ∀ j S, IsGaussValuation₂ O M (c j) (ρ j) S → ∃! v, i v = j ∧ R v = S
attribute [instance] Fa.v
def cl (c ρ : K) : Option K → Option k
  | some x => if (x - c) / ρ ∈ O then some (π ((x - c) / ρ)) else none
  | none => none
structure DiscTree₂ (K : Type) where
  I : Type
  [i : Fintype I]
  (c ρ : I → K)
  o : I
  pa : I → I
attribute [instance] DiscTree₂.i
variable (T : DiscTree₂ K)
def rd (j : T.I) : Option k → Option (T.I × k)
  | some ξ => some (j, ξ)
  | none => if j = T.o then none else some (T.pa j, π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j)))
def In : Option (T.I × k) → Option K → Prop
  | some w, x => cl O π (T.c w.1) (T.ρ w.1) x = some w.2 ∧ ∀ j ≠ T.o, T.pa j = w.1 → cl O π (T.c j) (T.ρ j) x = none
  | none, x => cl O π (T.c T.o) (T.ρ T.o) x = none
def IsAnnulusDirection (w : Option (T.I × k)) : Prop := ∃ j ≠ T.o, w = rd π T j none
structure IsTreeOfFinset (B : Finset K) : Prop where
  ne : ∀ j, T.ρ j ≠ 0 ∧ T.c j ∈ B
  up : ∀ j ≠ T.o, sm O (T.ρ j / T.ρ (T.pa j)) ∧ (T.c j - T.c (T.pa j)) / T.ρ (T.pa j) ∈ O
  sb : ∀ j l, rd π T j none = rd π T l none → j = l
  lv : ∀ b ∈ B, ∀ j, ¬ In O π T (rd π T j none) (some b)
  one : ∀ w, ∀ b ∈ B, ∀ b' ∈ B, In O π T w (some b) → In O π T w (some b') → b = b'
def Ce (B : Finset K) (w : Option (T.I × k)) (x : Option K) : Prop := ¬ IsAnnulusDirection π T w ∧ In O π T w x ∧ (w = none → x = none) ∧ ∀ b ∈ B, In O π T w (some b) → x = some b
variable {O π T} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
abbrev Fa.GaussFamilyDirection : Type := Σ v, (Φ.F v).FunctionFieldPlace
def Fa.en (δ : Φ.GaussFamilyDirection) : T.I × Option k := (Φ.i δ.1, CoordinatisedFunctionField.xp δ.2)
def Fa.dw (δ : Φ.GaussFamilyDirection) : Option (T.I × k) := rd π T (Φ.i δ.1) (CoordinatisedFunctionField.xp δ.2)
def Fa.B (w : Option (T.I × k)) : Set M.F := {f | (∀ P : M.FunctionFieldPlace, In O π T w (CoordinatisedFunctionField.xp P) → f ∈ P.1) ∧ ∀ δ, Φ.dw δ = w → f ∈ Φ.R δ.1}
def Fa.ch (δ : Φ.GaussFamilyDirection) (f : M.F) : k := CoordinatisedFunctionField.ev δ.2 (Φ.r δ.1 f)
def Fa.SpecializesToDirection (P : M.FunctionFieldPlace) (δ : Φ.GaussFamilyDirection) : Prop := In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) ∧ ∀ f ∈ Φ.B (Φ.dw δ), π (CoordinatisedFunctionField.ev P f) = Φ.ch δ f
def Fa.AreEdgeDirections (δ ε : Φ.GaussFamilyDirection) : Prop := Φ.dw δ = Φ.dw ε ∧ ∀ f ∈ Φ.B (Φ.dw δ), Φ.ch δ f = Φ.ch ε f
def Fa.fm (f : M.F) (v : Φ.V) : M.F := M.κ (T.ρ (Φ.i v)) * f
end
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {X : NodalCurve K} (Φ : ∀ a, Fa O π (X.C a) T.c T.ρ)
abbrev rc (H : Type) [Fintype H] (nd : H → Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) (hi : nd.Injective) (ι : H → H) (hv : ∀ η, ι (ι η) = η ∧ ι η ≠ η) : NodalCurve k :=
  { V := Σ a, (Φ a).V, H := H, C := fun v => (Φ v.1).F v.2, nd := nd, inj := hi, ι := ι, inv := hv }
def PointVertexPlaceRelation (P : X.Pt) (z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) : Prop := ∃ δ : (Φ P.1).GaussFamilyDirection, z = ⟨⟨P.1, δ.1⟩, δ.2⟩ ∧ (Φ P.1).SpecializesToDirection P.2 δ
def VertexPlaceRelation (z w : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) : Prop := (∃ (a : X.V) (δ ε : (Φ a).GaussFamilyDirection), z = ⟨⟨a, δ.1⟩, δ.2⟩ ∧ w = ⟨⟨a, ε.1⟩, ε.2⟩ ∧ δ ≠ ε ∧ (Φ a).AreEdgeDirections δ ε) ∨ ∃ P Q, X.NodalPointRelation P Q ∧ PointVertexPlaceRelation Φ P z ∧ PointVertexPlaceRelation Φ Q w
end
section
variable {D : Type} [Field D] {h : ℕ}
def cb {n : ℕ} (γ : Fin n → Ix h → D) (a : Fin n → D) : Ix h → D := ∑ j, a j • γ j
def VectorSetCondition (S : Set (Ix h → D)) : Prop := ∃ N : Finset (Ix h → D), 0 ∉ N ∧ ∀ b, (∀ n ∈ N, sy n b ≠ 0) → ∃ N' : Finset (Ix h → D), 0 ∉ N' ∧ ∀ a, (∀ n ∈ N', sy n a ≠ 0) → ∀ᶠ t : D in cofinite, a + t • b ∈ S
def HasOneQuadraticRelationHalfRank {J : Type} {n : ℕ} (y : Fin n → J → D) : Prop := (∀ j, y j ≠ 0) ∧ 2 * Module.finrank D (Submodule.span D (Set.range y)) = n ∧ ∃ c : Fin n → D, (∀ j, c j ≠ 0) ∧ ∀ i l, ∑ j, c j * y j i * y j l = 0
def e2 {J : Type} (F : MvPolynomial (J ⊕ J) D) (a b : J → D) : D := MvPolynomial.eval (Sum.elim a b) F
def IsSymmetricBihomogeneous {J : Type} (r : ℕ) (F : MvPolynomial (J ⊕ J) D) : Prop := F ≠ 0 ∧ F.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (r, r) ∧ MvPolynomial.rename Sum.swap F = F
def pb {n : ℕ} (γ : Fin n → Ix h → D) (F : MvPolynomial (Fin n ⊕ Fin n) D) : MvPolynomial (Ix h ⊕ Ix h) D :=
  MvPolynomial.aeval (Sum.elim (fun j => sy (MvPolynomial.C ∘ γ j) (MvPolynomial.X ∘ Sum.inl)) fun j => sy (MvPolynomial.C ∘ γ j) (MvPolynomial.X ∘ Sum.inr)) F
variable (F : MvPolynomial (Ix h ⊕ Ix h) D)
def VectorTupleCondition (α : Ix h → D) {n : ℕ} (y : Fin n → Ix h → D) : Prop := ∃ c, ∀ β, e2 F α β = c * ∏ j, sy (y j) β
def FormVanishesOn (Z : Set (Ix h → D)) : Prop := IsSymmetricBihomogeneous (2 * h - 2) F ∧ ∀ y ∈ Z, ∀ α β, sy y α = 0 → sy y β = 0 → e2 F α β = 0
def IsChowFormOf {J : Type} (y : J → Ix h → D) (E L : J → J → Prop) : Prop := FormVanishesOn F (Set.range y) ∧ ∀ α (z : Fin (2 * h - 2) → J), (∀ j, sy (y (z j)) α = 0) → (∀ j l, E (z j) (z l) → j = l) →
  (∀ w, ∃ w', L w w' ∧ sy (y w') α ≠ 0) → VectorTupleCondition F α (y ∘ z)
def IsLimitOfChowForms (Z : Set (Ix h → D)) : Prop := FormVanishesOn F Z ∧ VectorSetCondition {α | ∃ y : Fin (2 * h - 2) → Ix h → D, (∀ j, y j ∈ Z ∧ sy (y j) α = 0) ∧ HasOneQuadraticRelationHalfRank y ∧ VectorTupleCondition F α y}
variable {s : ℕ} (c : Fin s → AffineCurveWithVectorField D h) (N : Finset (Ix h → D))
abbrev NodalAuxiliaryType : Type := Σ v, Fin ((c v).m + 1) → D
def FormZeroSet : Set (Ix h → D) := {y | ∃ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 ∧ y = (c z.1).jt z.2 0}
def IsGoodVector (α : Ix h → D) : Prop := (∀ n ∈ N, sy n α ≠ 0) ∧ ∀ v z, ¬ (c v).IsTangentHyperplane z α
def Cv : Prop := (∀ v, (c v).IsSmoothIrreducibleNotLine) ∧ 0 ∉ N ∧ VectorSetCondition {α | IsGoodVector c N α} ∧ ∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → (c z.1).JetsLinearIndependent z.2
end
def NodalCurve.IsChowForm₂ {k : Type} [Field k] {X : NodalCurve k} {h : ℕ} (ω : Fin h → X.Fn) (F : MvPolynomial (Fin h ⊕ Fin h) k) : Prop := IsSymmetricBihomogeneous (2 * h - 2) F ∧
  (∀ a b, e2 F a b = 0 ↔ ∃ z, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) z ∧ NodalCurve.NodalVanishesAt (∑ j, b j • ω j) z) ∧ ∀ a (z : Fin (2 * h - 2) → X.Pt), z.Injective → (∀ w, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) w ↔ w ∈ Set.range z) →
    (∀ l, z l ∉ Set.range X.nd ∧ NodalCurve.lo 1 (z l) = 0) → ∃ c ≠ 0, ∀ b, e2 F a b = c * ∏ l, NodalCurve.ev (∑ j, b j • ω j) (z l)
section
variable {I C K : Type} [Field C] [Field K] (𝒰 : Ultrafilter I) (κ : (I → C) →+* K)
def UltraproductFieldCondition : Prop := Function.Surjective κ ∧ ∀ a, κ a = 0 ↔ ∀ᶠ i in 𝒰, a i = 0
structure U1 (M : I → CoordinatisedFunctionField C) (L : CoordinatisedFunctionField K) (f : L.F → ∀ i, (M i).F) (q : L.FunctionFieldPlace → ∀ i, (M i).FunctionFieldPlace) : Prop where
  hom : ∀ a b, ∀ᶠ i in 𝒰, f (a + b) i = f a i + f b i ∧ f (a * b) i = f a i * f b i ∧ f (dx K _ a) i = dx C _ (f a i) ∧ (f a i = 0 ↔ a = 0)
  cs : ∀ a, ∀ᶠ i in 𝒰, f (L.κ (κ a)) i = (M i).κ (a i) ∧ f L.x i = (M i).x ∧ (M i).deg = L.deg ∧ gen C (M i).F = gen K L.F
  sf : ∀ (a : ∀ i, (M i).F) (n : ℤ), (∀ᶠ i in 𝒰, ∑ᶠ P : (M i).FunctionFieldPlace, max 0 (-ord P (a i)) ≤ n) → ∃ b, ∀ᶠ i in 𝒰, f b i = a i
  sq : ∀ P : ∀ i, (M i).FunctionFieldPlace, ∃! Q, ∀ᶠ i in 𝒰, q Q i = P i
  od : ∀ a P, (∀ᶠ i in 𝒰, ord (q P i) (f a i) = ord P a ∧ formOrder₂ (q P i) (f a i) = formOrder₂ P a) ∧ κ (fun i => CoordinatisedFunctionField.ev (q P i) (f a i)) = CoordinatisedFunctionField.ev P a ∧
    (-1 ≤ formOrder₂ P a → κ (fun i => placeResidue (q P i) (f a i)) = placeResidue P a)
structure IsUltraproductCurve (X : I → NodalCurve C) (B : I → Finset C) (Y : NodalCurve K) (B' : Finset K) (f : Y.Fn → ∀ i, (X i).Fn) (q : Y.Pt → ∀ i, (X i).Pt) : Prop where
  bb : ∀ a, κ a ∈ B' ↔ ∀ᶠ i in 𝒰, a i ∈ B i
  hom : ∀ a b c, ∀ᶠ i in 𝒰, f (a + b) i = f a i + f b i ∧ f (κ c • a) i = c i • f a i ∧ f (NodalCurve.d a) i = NodalCurve.d (f a i) ∧ f Y.x i = (X i).x
  sq : ∀ P : ∀ i, (X i).Pt, ∃! Q, ∀ᶠ i in 𝒰, q Q i = P i
  cp : ∀ P Q, ∀ᶠ i in 𝒰, (q P i).1 = (q Q i).1 ↔ P.1 = Q.1
  od : ∀ a P, κ (fun i => NodalCurve.ev (f a i) (q P i)) = NodalCurve.ev a P ∧ ∀ᶠ i in 𝒰, (f a i (q P i).1 ∈ (q P i).2.1 ↔ a P.1 ∈ P.2.1) ∧ (NodalCurve.NodalVanishesAt (f a i) (q P i) ↔ NodalCurve.NodalVanishesAt a P)
  bs : ∀ h (ω : Fin h → Y.Fn), NodalCurve.FormTupleCondition ω → ∀ᶠ i in 𝒰, NodalCurve.FormTupleCondition fun j => f (ω j) i
end
def NodalCurve.NodalCurveSizeCondition {k : Type} [Field k] (X : NodalCurve k) (B : Finset k) (n : ℕ) : Prop := Fintype.card X.V ≤ n ∧ B.card ≤ n ∧ ∀ v, (X.C v).deg ≤ n
section
variable (p : ℕ) {h : ℕ} {C₀ C : Type} [NormedField C₀] [NormedField C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C] (j : C₀ →+* C) (X : NodalCurve C₀) (B : Finset C₀) (y : X.Pt → Ix h → C)
abbrev NodalSheet : Type := X.Sk (‖·‖ ≤ 1) (‖·‖ < 1) B
def FunctionVectorRelation (f : X.Fn) (α : Ix h → C) : Prop := f ∈ X.W ∧ ∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → sy (y z) α = j (NodalCurve.ev f z)
structure Pf (Φ : (Ix h → SeriesGrowthTranscendence.Ab) → Submodule C (Ix h → C)) (c : ℝ) : Prop where
  ht : ∀ α, ∃ (n : ℕ) (a : Fin n → C) (f : Fin n → X.Fn), (∀ l, f l ∈ X.W) ∧ ∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → sy (y z) α = ∑ l, a l * j (NodalCurve.ev (f l) z)
  ub : ∀ (S : NodalSheet X B) α, ‖S.ρ‖ * ‖sy (y S.P) α‖ ≤ c * ‖α‖
  fb : ∀ f ∈ X.W, ∀ η : ℝ, NodalCurve.NodalFunctionCondition B (‖·‖ ≤ η) f → ∃ α, ‖α‖ ≤ c * η ∧ FunctionVectorRelation j X B y f α
  db : ∀ (S : NodalSheet X B) f α, ‖α‖ ≤ 1 → α ≠ 0 → FunctionVectorRelation j X B y f α → S.jt 0 f = 0 → S.jt 1 f = 0 → ∃ u : C, ‖u‖ = 1 ∧ HasDoubleZeroRow p α ((u * j S.ρ) • y S.P) Φ c
  gd : ∀ n (S : Fin n → NodalSheet X B) f α (η : ℝ), ‖α‖ ≤ 1 → 0 < η → FunctionVectorRelation j X B y f α → NodalCurve.SectionFamilyCondition S f (fun a b => η * ‖b‖ ≤ ‖a‖) → Gd p α Φ n c (c / η)
def DoubledVariablePolynomialCondition (F : MvPolynomial (Ix h ⊕ Ix h) C) : Prop := IsChowFormOf F (fun z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B} => y z) Eq fun z w => z.1.1 = w.1.1
end
def IsPolynomialLimit {I C D J : Type} [NormedField C] [NormedField D] (𝒰 : Ultrafilter I) (l : (I → C) → D) (F : I → MvPolynomial J C) (F' : MvPolynomial J D) : Prop :=
  F' ≠ 0 ∧ ∀ m, Fn 𝒰 (fun i => (F i).coeff m) ∧ l (fun i => (F i).coeff m) = F'.coeff m
def NodalCurve.HasSimpleOrdinaryZeros {k : Type} [Field k] {X : NodalCurve k} (f : X.Fn) {n : ℕ} (z : Fin n → X.Pt) : Prop := z.Injective ∧ (∀ j, X.G.GraphVertexCondition (z j).1 ∧ z j ∉ Set.range X.nd ∧ NodalCurve.lo 1 (z j) = 0) ∧
  ∀ w : X.Pt, X.G.GraphVertexCondition w.1 → f w.1 ≠ 0 ∧ formOrder₂ w.2 (f w.1) = if w ∈ Set.range z then 1 else if ∃ η, X.nd η = w ∧ ¬ X.G.Br η then -1 else 0
def FlowExistence : Prop := ∀ (Y : GenusWeightedGraph) (K : Type) [Field K], (∀ η, Y.Br η ↔ ∀ a : Y.H → K, Y.HalfEdgeWeightCondition a → a η = 0) ∧
  (∀ b : Y.H → K, (∀ a, Y.HalfEdgeWeightCondition a → ∑ η, a η * b η = 0) → ∃ φ : Y.V → K, ∀ η, b η - b (Y.ι η) = φ (Y.s η) - φ (Y.s (Y.ι η))) ∧
  (Y.IsConnectedGraph → 2 * Module.finrank K (Submodule.span K {a : Y.H → K | Y.HalfEdgeWeightCondition a}) + 2 * Fintype.card Y.V = Fintype.card Y.H + 2)
def GraphSumStatement : Prop := ∀ Y : GenusWeightedGraph, (∀ v, Y.GraphVertexCondition v ↔ 0 ≤ Y.dp v) ∧ (Y.IsConnectedGraph → Y.IsConnectedWithoutBridges → 0 < Y.eu → ∑ v with Y.GraphVertexCondition v, Y.dp v = Y.eu ∧ (Y.IsSemistableGraph → ∀ η, ¬ Y.Br η))
def ForAllGraphQuotients (T : ∀ (_ : ℕ) (Y : GenusWeightedGraph) (Γ : Type) [Group Γ], Y.Ac Γ → Subgroup Γ → ∀ Z : GenusWeightedGraph, (Y.V → Z.V) → (Y.H → Z.H) → Prop) : Prop :=
  ∀ (p : ℕ) (Y : GenusWeightedGraph) (Γ : Type) [Group Γ] [Finite Γ] (A : Y.Ac Γ) G Z q r, p.Prime → p ≠ 2 → IsPGroup p Γ → Y.IsConnectedGraph → GenusWeightedGraph.IsGraphQuotient A G Z q r → T p Y Γ A G Z q r
def CoveringStatement₂ : Prop := ForAllGraphQuotients fun _ Y _ _ _ G Z _ r => Z.IsConnectedGraph ∧ Y.eu = Nat.card G * Z.eu ∧ ∀ η, Y.Br η → Z.Br (r η)
def SharpCount : Prop := ForAllGraphQuotients fun p _ _ _ A G Z q r => ∀ m : ℕ, IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A G Z q r p → Nat.card G = p ^ m → Z.eu = m - 2 → GenusWeightedGraph.S1 A G Z q ∧ GenusWeightedGraph.S2 A G Z r
def AuxiliaryGraphStatement : Prop := ForAllGraphQuotients fun _ Y _ _ A G Z q r => GenusWeightedGraph.S1 A G Z q → GenusWeightedGraph.S2 A G Z r → Y.IsConnectedWithoutBridges
def LargenessStatement : Prop := ForAllGraphQuotients fun _ Y _ _ A G Z q _ => GenusWeightedGraph.S1 A G Z q → Y.IsConnectedWithoutBridges → Z.IsConnectedWithoutBridges → 0 < Y.eu → Y.Big
def ForAllBaseFields (T : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], T k
def FunctionAndNormValues₂ : Prop := ForAllBaseFields fun k _ => ∀ M : CoordinatisedFunctionField k, (∀ P : M.FunctionFieldPlace, IsResidueMap₂ P.1 (CoordinatisedFunctionField.ev P) ∧ 1 ≤ CoordinatisedFunctionField.e P ∧ ∀ a, CoordinatisedFunctionField.ev P (M.κ a) = a) ∧ ∀ x, {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P = x}.Finite ∧ ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x), CoordinatisedFunctionField.e P = M.deg ∧ ∀ f : M.F,
  ((∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) → RatFuncHasValueAt (Algebra.norm (RatFunc k) f) x (∏ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x), CoordinatisedFunctionField.ev P f ^ CoordinatisedFunctionField.e P)) ∧
  ((∀ a, ∃ b, RatFuncHasValueAt (Algebra.norm (RatFunc k) (f - M.κ a)) x b) → ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) ∧ rs (Algebra.trace (RatFunc k) _ f) x = ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x), placeResidue P f
def ComponentQuotient : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) (S : Set M.FunctionFieldPlace) (m : D → M.FunctionFieldPlace → M.FunctionFieldPlace → Prop), (∀ γ P Q, m γ P Q ↔ ∀ f, γ.1 f ∈ Q.1 ↔ f ∈ P.1) → S.Finite →
  (∀ γ P Q, m γ P Q → P ∈ S → Q ∈ S) → (∀ γ P, m γ P P → γ = 1 ∨ P ∈ S) → ∃ (L : CoordinatisedFunctionField k) (i : L.F →ₐ[RatFunc k] M.F) (q : M.FunctionFieldPlace → L.FunctionFieldPlace), (∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) ∧ (∀ P f, f ∈ (q P).1 ↔ i f ∈ P.1) ∧
    q.Surjective ∧ (∀ P Q, q P = q Q ↔ ∃ γ, m γ P Q) ∧ 2 * (gen k M.F : ℤ) - 2 + S.ncard = Nat.card D * (2 * gen k L.F - 2 + (q '' S).ncard) ∧ ∀ p : ℕ, p.Prime → IsElementaryAbelianQuotient p ⊥ D →
    ∃ x : L.FunctionFieldPlace → D, (∀ P γ, γ ∈ Subgroup.zpowers (x (q P)) ↔ m γ P P) ∧ (∀ χ : D →* Multiplicative (ZMod p), ∏ᶠ R ∈ q '' S, χ (x R) = 1) ∧ Nat.card D ≤ p ^ (2 * gen k L.F) * Nat.card (Subgroup.closure (x '' (q '' S)))
def QuotientStatement : Prop := ForAllBaseFields fun k _ => ∀ (p : ℕ) (X : NodalCurve k) (Γ : Type) [Group Γ] [Finite Γ] (A : X.Ac Γ) (G : Subgroup Γ), p.Prime → p ≠ 2 → IsPGroup p Γ →
  ∃ (Z : NodalCurve k) (q : _) (r : _), GenusWeightedGraph.IsGraphQuotient A.toAc G Z.G q r ∧ (IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A.toAc G Z.G q r p) ∧ ∀ [G.Normal], Nonempty (Z.Ac (Γ ⧸ G))
def DeepLayerStatement : Prop := ForAllBaseFields fun k _ => ∀ (p : ℕ) (X : NodalCurve k) (Γ : Type) [Group Γ], X.Ac Γ → X.G.IsConnectedGraph → HasTwoElementaryLayers p Γ X.G.eu → X.G.IsConnectedWithoutBridges ∧ X.G.Big
def DualisingSheafSections : Prop := ForAllBaseFields fun k _ => ∀ X : NodalCurve k, (Submodule.span k X.W : Set X.Fn) = X.W ∧ (∀ a, X.G.HalfEdgeWeightCondition a ↔ ∃ f ∈ X.W, NodalCurve.re f = a) ∧ (∀ f ∈ X.W, ∀ η, NodalCurve.NodalVanishesAt f (X.nd η) ↔ NodalCurve.re f η = 0) ∧
  (∀ (f : X.Fn) v, f v ≠ 0 → ∑ᶠ P, NodalCurve.lo f ⟨v, P⟩ = X.G.dg v) ∧ (X.G.IsConnectedGraph → ∀ h : ℕ, X.G.eu = 2 * h - 2 ↔ ∃ ω : Fin h → X.Fn, NodalCurve.FormTupleCondition ω)
def ReductionCombinedStatement : Prop := ForAllBaseFields fun k _ => ∀ (X : NodalCurve k) (n : ℕ) (z : Fin n → X.Pt), ∀ f ∈ X.W, X.G.IsConnectedGraph → X.G.IsSemistableGraph → X.G.eu = n → 0 < n → z.Injective →
  (∀ j, f (z j).1 ≠ 0 ∧ NodalCurve.NodalVanishesAt f (z j) ∧ z j ∉ Set.range X.nd) → ∀ w, NodalCurve.NodalVanishesAt f w → w ∈ Set.range z
def NoBasePoint : Prop := ForAllBaseFields fun k _ => ∀ (X : NodalCurve k) (z : X.Pt), X.G.GraphVertexCondition z.1 → (∀ η, X.nd η = z → X.G.Br η) → ∃ f ∈ X.W, f z.1 ≠ 0 ∧ formOrder₂ z.2 (f z.1) = 0
def ForAllNodalCurvesWithForms (T : ∀ (k : Type) [Field k] (X : NodalCurve k) (h : ℕ), (Fin h → X.Fn) → Prop) : Prop := ForAllBaseFields fun k _ => ∀ (X : NodalCurve k) (h : ℕ) ω, X.G.IsConnectedGraph → X.G.IsConnectedWithoutBridges → 2 ≤ h → NodalCurve.FormTupleCondition ω → T k X h ω
def LagrangianStatement : Prop := ForAllNodalCurvesWithForms fun _ _ X h ω => ∀ f ∈ X.W, ∀ n (z : Fin n → X.Pt), NodalCurve.HasSimpleOrdinaryZeros f z → n = 2 * h - 2 ∧ HasOneQuadraticRelationHalfRank fun j i => NodalCurve.ev (ω i) (z j)
def PencilStatement : Prop := ForAllNodalCurvesWithForms fun k _ X h ω => ∀ (γ : Fin h → Ix h → k) (S : Set X.Pt), LinearIndependent k γ → S.Finite → VectorSetCondition {α | ∃ (n : ℕ) (z : Fin n → X.Pt), NodalCurve.HasSimpleOrdinaryZeros (∑ j, sy (γ j) α • ω j) z ∧ ∀ j, z j ∉ S}
def MultiplicityFromSet : Prop := ∀ (D J : Type) [Field D] [Fintype J] (n : ℕ) (y : Fin n → J → D), HasOneQuadraticRelationHalfRank y → (∀ j, {l | ∃ c : D, y l = c • y j}.ncard ≤ 2) ∧
  ∀ y' : Fin n → J → D, HasOneQuadraticRelationHalfRank y' → (∀ j, ∃ (l : _) (c : D), y j = c • y' l) → (∀ l, ∃ (j : _) (c : D), y' l = c • y j) → ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → D), ∀ j, y j = c j • y' (σ j)
def NodalLimitStatement : Prop := ForAllNodalCurvesWithForms fun k _ X _ ω => ∀ v, 3 ≤ X.G.dp v → 3 ≤ Module.finrank k (Submodule.span k (Set.range (ω · v)))
def AffineModelExists : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (h : ℕ) (f : Ix h → M.F) (S : Set M.FunctionFieldPlace), S.Finite → 3 ≤ Module.finrank k (Submodule.span k (Set.range f)) →
  ∃ (c : AffineCurveWithVectorField k h) (q : _ → M.FunctionFieldPlace) (S' : Set M.FunctionFieldPlace), c.IsSmoothIrreducibleNotLine ∧ S ⊆ S' ∧ S'.Finite ∧ S'.Nonempty ∧ Set.BijOn q {z : _ → k | c.LiesOnAffineCurve z} S'ᶜ ∧
    ∀ z : _ → k, c.LiesOnAffineCurve z → c.JetsLinearIndependent z ∧ formOrder₂ (q z) (1 : M.F) = 0 ∧ ∀ e i, (dx k M.F)^[e] (f i) ∈ (q z).1 ∧ c.jt z e i = CoordinatisedFunctionField.ev (q z) ((dx k M.F)^[e] (f i))
def ReductionAuxiliaryStatement : Prop := ForAllNodalCurvesWithForms fun k _ X h ω => X.G.Big → ∀ (γ : Fin h → Ix h → k) (S : Set X.Pt), LinearIndependent k γ → S.Finite → ∃ (s : ℕ) (c : Fin s → AffineCurveWithVectorField k h) (N : _) (q : NodalAuxiliaryType c → X.Pt), Cv c N ∧
  (∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 → q z ∉ S ∧ ∀ e, (c z.1).jt z.2 e = cb γ fun j => NodalCurve.ev (NodalCurve.d^[e] (ω j)) (q z)) ∧ ∀ α, IsGoodVector c N α → ∃ z : Fin (2 * h - 2) → NodalAuxiliaryType c, (q ∘ z).Injective ∧
    (∀ l, (c (z l).1).LiesOnAffineCurve (z l).2 ∧ sy ((c (z l).1).jt (z l).2 0) α = 0) ∧ HasOneQuadraticRelationHalfRank fun l => (c (z l).1).jt (z l).2 0
def ComponentChowForm : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (E : Dv k M.F) (h m : ℕ) (w : Fin h → M.F) (Z : (Fin h → k) → M.FunctionFieldPlace → Prop), 1 ≤ m → 2 * (gen k M.F : ℤ) - 2 + deg E = m → (∀ j, w j ∈ WW (-E)) →
  (∀ a P, Z a P ↔ ∑ j, a j • w j = 0 ∨ -E P < formOrder₂ P (∑ j, a j • w j)) → ∃ F : MvPolynomial (Fin h ⊕ Fin h) k, F.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (m, m) ∧
    MvPolynomial.rename Sum.swap F = (-1) ^ m * F ∧ (∀ a b, e2 F a b = 0 ↔ ∃ P, Z a P ∧ Z b P) ∧ ∀ a (z : Fin m → M.FunctionFieldPlace), z.Injective → (∀ P, Z a P ↔ P ∈ Set.range z) →
      (∀ l, E (z l) = 0 ∧ formOrder₂ (z l) (1 : M.F) = 0) → ∃ c ≠ 0, ∀ b, e2 F a b = c * ∏ l, CoordinatisedFunctionField.ev (z l) (∑ j, b j • w j)
def ChowFormExists₂ : Prop := ForAllNodalCurvesWithForms fun _ _ X _ ω => X.G.IsSemistableGraph → ∃ F, NodalCurve.IsChowForm₂ ω F
def FormUniquenessStatement : Prop := ∀ (D J : Type) [Field D] [Infinite D] (r : ℕ) (F F' : MvPolynomial (J ⊕ J) D), IsSymmetricBihomogeneous r F → IsSymmetricBihomogeneous r F' → (∀ a b b', e2 F a b * e2 F' a b' = e2 F a b' * e2 F' a b) → ∃ c : D, c ≠ 0 ∧ F = c • F'
def ChowFormUnique : Prop := ∀ (C₀ C : Type) [NormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField C] (j : C₀ →+* C) (X : NodalCurve C₀) B (h : ℕ) (ω : Fin h → X.Fn) (γ : Fin h → Ix h → C) y F₀ F, X.IsAdmissibleNodalCurve B h → X.G.IsConnectedWithoutBridges → 2 ≤ h → NodalCurve.FormTupleCondition ω →
  LinearIndependent C γ → (∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → y z = cb γ fun l => j (NodalCurve.ev (ω l) z)) → NodalCurve.IsChowForm₂ ω F₀ → (DoubledVariablePolynomialCondition X B y F ↔ ∃ c : C, c ≠ 0 ∧ F = c • pb γ (F₀.map j))
def Sub {C D E : Type} [Field C] [Field D] [Field E] {h : ℕ} (e : C →+* E) (e' : D →+* E) (Z : Set (Ix h → C)) (Z' : Set (Ix h → D)) : Prop :=
  ∀ (f : MvPolynomial (Ix h) D) d, f.IsHomogeneous d → (∀ y ∈ Z', MvPolynomial.eval y f = 0) → ∀ y ∈ Z, MvPolynomial.eval₂ e' (e ∘ y) f = 0
def ChowFormLinearFactors : Prop := ∀ (C D E : Type) [Field C] [Field D] [Field E] [CharZero E] (h : ℕ) (e : C →+* E) (e' : D →+* E) (Z : Set (Ix h → C)) Z' F F', IsLimitOfChowForms F Z → IsLimitOfChowForms F' Z' → Sub e e' Z Z' → Sub e' e Z' Z →
  ∃ c : E, c ≠ 0 ∧ F.map e = c • F'.map e'
def ForAllValuationResidueMaps (T : ∀ (K k : Type) [Field K] [Field k], ValuationSubring K → (K → k) → Prop) : Prop := ForAllBaseFields fun K _ => ForAllBaseFields fun k _ => ∀ O π, IsResidueMap₂ O π → T K k O π
def ForAllGaussFamilies (T : ∀ (K k : Type) [Field K] [Field k] (O : ValuationSubring K) (π : K → k) (M : CoordinatisedFunctionField K) (I : Type) (c ρ : I → K), Fa O π M c ρ → Prop) : Prop :=
  ForAllValuationResidueMaps fun K k _ _ O π => ∀ M I c ρ Φ, (∀ j, ρ j ≠ 0) → T K k O π M I c ρ Φ
def GaussFamilyFirstStatement : Prop := ForAllValuationResidueMaps fun K _ _ _ O π => ∀ (M : CoordinatisedFunctionField K) (I : Type) [Finite I] (c ρ : I → K), (∀ j, ρ j ≠ 0) → Nonempty (Fa O π M c ρ)
def GaussValueGroupApproximation : Prop := ForAllGaussFamilies fun K k _ _ O π M _ c ρ Φ => Φ.i.Surjective ∧ (∀ v f, f ≠ 0 → ∃ a, (Φ.R v).valuation (M.κ a * f) = 1) ∧ (∀ j (g : ∀ v, (Φ.F v).F), ∃ f, ∀ v, Φ.i v = j → f ∈ Φ.R v ∧ Φ.r v f = g v) ∧
  ∀ v u u', G0 O π (c (Φ.i v)) (ρ (Φ.i v)) u u' ↔ algebraMap (RatFunc K) M.F u ∈ Φ.R v ∧ Φ.r v (algebraMap _ _ u) = algebraMap (RatFunc k) _ u'
def GaussValuationsDefectless : Prop := ForAllGaussFamilies fun K k _ _ O π M _ c ρ Φ => ∀ j, ∑ v with Φ.i v = j, (Φ.F v).deg = M.deg ∧ (∀ u v, Φ.i v = j → algebraMap (RatFunc K) M.F u ∈ Φ.R v → ∃ u', G0 O π (c j) (ρ j) u u') ∧
  (∃ b : Module.Basis (Fin M.deg) (RatFunc K) M.F, ∀ f, ((∀ v, Φ.i v = j → f ∈ Φ.R v) ↔ ∀ l, ∃ u', G0 O π (c j) (ρ j) (b.repr f l) u') ∧ ((∀ v, Φ.i v = j → sm (Φ.R v) f) ↔ ∀ l, G0 O π (c j) (ρ j) (b.repr f l) 0)) ∧
  ∀ f, (∀ v, Φ.i v = j → f ∈ Φ.R v) → G0 O π (c j) (ρ j) (Algebra.norm _ f) (∏ v with Φ.i v = j, Algebra.norm (RatFunc k) (Φ.r v f)) ∧
    G0 O π (c j) (ρ j) (Algebra.trace _ _ f) (∑ v with Φ.i v = j, Algebra.trace (RatFunc k) _ (Φ.r v f))
def GaussFamilySecondStatement : Prop := ForAllGaussFamilies fun K k _ _ _ _ M _ _ ρ Φ => ∀ v, ∀ f ∈ Φ.R v, M.κ (ρ (Φ.i v)) * dx K _ f ∈ Φ.R v ∧ Φ.r v (M.κ (ρ (Φ.i v)) * dx K _ f) = dx k _ (Φ.r v f)
def LatticesReduceFullDimension : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ (A I : Type) [Finite A] [Nonempty I] (M : A → CoordinatisedFunctionField K) (c ρ s : I → K) (Φ : ∀ a, Fa O π (M a) c ρ) (n : ℕ) (ω : Fin n → ∀ a, (M a).F), (∀ j, ρ j ≠ 0 ∧ s j ≠ 0) → LinearIndependent K ω →
  ∃ ω' : Fin n → ∀ a, (M a).F, LinearIndependent K ω' ∧ Submodule.span K (Set.range ω') = Submodule.span K (Set.range ω) ∧ (∀ l a v, (M a).κ (s ((Φ a).i v)) * ω' l a ∈ (Φ a).R v) ∧
    LinearIndependent k fun l (v : Σ a, (Φ a).V) => (Φ v.1).r v.2 ((M v.1).κ (s ((Φ v.1).i v.2)) * ω' l v.1)
def DiscTreeStatement : Prop := ForAllValuationResidueMaps fun K _ _ _ O π => ∀ B : Finset K, B.Nonempty → ∃ T, IsTreeOfFinset O π T B
def RegionValuesAndResidues : Prop := ForAllValuationResidueMaps fun _ k _ _ O π => ∀ T B, IsTreeOfFinset O π T B → (∀ x, ∃! w, In O π T w x) ∧ ∀ w, (∃ x, In O π T w x) ∧ (¬ IsAnnulusDirection π T w → ∃ x, Ce O π T B w x) ∧ ∀ u (u' : T.I → RatFunc k),
  ((∀ j ξ, rd π T j ξ = w → G0 O π (T.c j) (T.ρ j) u (u' j)) → (∀ x, In O π T w x → ∃ a, RatFuncHasValueAt u x a) → ∃ b, (∀ j ξ, rd π T j ξ = w → RatFuncHasValueAt (u' j) ξ b) ∧ ∀ x a, In O π T w x → RatFuncHasValueAt u x a → a ∈ O ∧ π a = b) ∧
  ((∀ j ξ, rd π T j ξ = w → G0 O π (T.c j) (T.ρ j) (RatFunc.C (T.ρ j) * u) (u' j)) → ∑ᶠ (x) (_ : In O π T w x), rs u x ∈ O ∧
    π (∑ᶠ (x) (_ : In O π T w x), rs u x) = ∑ᶠ (d : T.I × Option k) (_ : rd π T d.1 d.2 = w), rs (u' d.1) d.2)
def ForAllGaussValuationFamilies (S : ∀ (K k : Type) [Field K] [Field k] (O : ValuationSubring K) (π : K → k) (T : DiscTree₂ K) (_ : Finset K) (M : CoordinatisedFunctionField K), Fa O π M T.c T.ρ → Prop) : Prop :=
  ForAllValuationResidueMaps fun K k _ _ O π => ∀ T B M Φ, IsTreeOfFinset O π T B → CoordinatisedFunctionField.IsEtaleOutside M B → S K k O π T B M Φ
def CharacterMultisetStatement : Prop := ForAllGaussValuationFamilies fun _ _ _ _ O π T _ M Φ => (∀ w, ∀ f ∈ Φ.B w, (∀ P : M.FunctionFieldPlace, In O π T w (CoordinatisedFunctionField.xp P) → CoordinatisedFunctionField.ev P f ∈ O) ∧ ∀ δ, Φ.dw δ = w → Φ.r δ.1 f ∈ δ.2.1) ∧
  (∀ (P : M.FunctionFieldPlace) j ξ, In O π T (rd π T j ξ) (CoordinatisedFunctionField.xp P) → ∃ δ, Φ.en δ = (j, ξ) ∧ Φ.SpecializesToDirection P δ) ∧ ∀ δ, (∃ b ∈ Φ.B (Φ.dw δ), ∀ ε, Φ.dw ε = Φ.dw δ → Φ.ch ε b = if Φ.AreEdgeDirections ε δ then 1 else 0) ∧
    ∀ x, In O π T (Φ.dw δ) x → ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = ∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ), CoordinatisedFunctionField.e ε.2
def ReductionCountFormula : Prop := ForAllGaussValuationFamilies fun K k _ _ O π T B M Φ => (∀ δ ε, Φ.en δ = Φ.en ε → Φ.AreEdgeDirections δ ε → δ = ε) ∧ (∀ δ P Q, Ce O π T B (Φ.dw δ) (CoordinatisedFunctionField.xp P) → CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P → Φ.SpecializesToDirection P δ → Φ.SpecializesToDirection Q δ → P = Q) ∧
  ∑ v, (2 * (gen k (Φ.F v).F : ℤ) - 2) + {δ | IsAnnulusDirection π T (Φ.dw δ)}.ncard = 2 * gen K M.F - 2
def LocalDegreeStatement : Prop := ForAllGaussValuationFamilies fun K _ _ _ _ _ _ _ M Φ => ∀ f (s : Φ.V → K) δ, (∀ v, (Φ.R v).valuation (M.κ (s v) * f) = 1) →
  ∑ᶠ (P : M.FunctionFieldPlace) (_ : Φ.SpecializesToDirection P δ), ord P f = ∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.AreEdgeDirections ε δ), ord ε.2 (Φ.r ε.1 (M.κ (s ε.1) * f))
def ConnectednessStatement : Prop := ForAllGaussValuationFamilies fun _ _ _ _ _ _ _ _ _ Φ => ∀ φ : Φ.V → Prop, (∀ δ ε, Φ.AreEdgeDirections δ ε → φ δ.1 → φ ε.1) → ∀ v w, φ v → φ w
def LogarithmicFormsReduce : Prop := ForAllGaussValuationFamilies fun _ _ _ _ O π T B M Φ => ∀ f : M.F, (∀ P : M.FunctionFieldPlace, (if CoordinatisedFunctionField.LiesOutside P B then 0 else -1) ≤ formOrder₂ P f) → (∀ v, Φ.fm f v ∈ Φ.R v) →
  (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.LiesOutside P B → ∃ b ∈ B, CoordinatisedFunctionField.ev P f * (CoordinatisedFunctionField.ev P M.x - b) ∈ O) ∧ ∀ δ : Φ.GaussFamilyDirection, -1 ≤ formOrder₂ δ.2 (Φ.r δ.1 (Φ.fm f δ.1)) ∧
    (∀ ε, δ ≠ ε → Φ.AreEdgeDirections δ ε → placeResidue ε.2 (Φ.r ε.1 (Φ.fm f ε.1)) = -placeResidue δ.2 (Φ.r δ.1 (Φ.fm f δ.1))) ∧
    ∀ P, Ce O π T B (Φ.dw δ) (CoordinatisedFunctionField.xp P) → Φ.SpecializesToDirection P δ → placeResidue P f ∈ O ∧ π (placeResidue P f) = placeResidue δ.2 (Φ.r δ.1 (Φ.fm f δ.1))
def SheetsStatement : Prop := ForAllGaussValuationFamilies fun K k _ _ O _ T B M Φ => ∀ᶠ δ : Φ.GaussFamilyDirection in cofinite, (∀ ε, Φ.AreEdgeDirections ε δ → ε = δ) ∧ (∃ P, Φ.SpecializesToDirection P δ) ∧ (∀ f, (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.LiesOutside P B → f ∈ P.1) → (∀ v, Φ.fm f v ∈ Φ.R v) → Φ.fm f δ.1 ∈ Φ.B (Φ.dw δ)) ∧
  (∃ u, ∀ P, Φ.SpecializesToDirection P δ → CoordinatisedFunctionField.IsSheetFunction P (sm O) (sm O) B (T.ρ (Φ.i δ.1)) u ∧ CoordinatisedFunctionField.U P (sm O) (sm O) (T.ρ (Φ.i δ.1)) u = {Q | Φ.SpecializesToDirection Q δ}) ∧ ∀ f ∈ Φ.B (Φ.dw δ), Φ.fm (dx K _ f) δ.1 ∈ Φ.B (Φ.dw δ) ∧
    (Φ.ch δ f = 0 → CoordinatisedFunctionField.ev δ.2 (dx k _ (Φ.r δ.1 f)) ≠ 0 → ∃ P, Φ.SpecializesToDirection P δ ∧ ∀ Q, Φ.SpecializesToDirection Q δ → O.valuation (T.ρ (Φ.i δ.1) * CoordinatisedFunctionField.ev Q f) = O.valuation (CoordinatisedFunctionField.ev Q M.x - CoordinatisedFunctionField.ev P M.x))
def ReductionGraphStatement : Prop := ForAllValuationResidueMaps fun K _ _ _ O π => ∀ T B h (X : NodalCurve K) (Φ : ∀ a, Fa O π (X.C a) T.c T.ρ), IsTreeOfFinset O π T B → X.IsAdmissibleNodalCurve B h → ∃ (H : Type) (_ : Fintype H) (nd : _) (hi : _) (ι : _) (hv : _), ∀ z w, (rc Φ H nd hi ι hv).NodalPointRelation z w ↔ VertexPlaceRelation Φ z w
def ForAllNodalReductions (S : ∀ (K k : Type) [Field K] [Field k] (_ : ValuationSubring K) (_ : Finset K) (_ : ℕ) (X : NodalCurve K) (Y : NodalCurve k), Set X.Fn → (X.Fn → Y.Fn) → Prop) : Prop :=
  ForAllValuationResidueMaps fun K k _ _ O π => ∀ T B h (X : NodalCurve K) (Φ : ∀ a, Fa O π (X.C a) T.c T.ρ) (H : Type) [Fintype H] nd hi ι hv, IsTreeOfFinset O π T B → X.IsAdmissibleNodalCurve B h → (∀ z w, (rc Φ H nd hi ι hv).NodalPointRelation z w ↔ VertexPlaceRelation Φ z w) →
    S K k O B h X (rc Φ H nd hi ι hv) {f | ∀ a v, (Φ a).fm (f a) v ∈ (Φ a).R v} fun f v => (Φ v.1).r v.2 ((Φ v.1).fm (f v.1) v.2)
def ReductionNodesStatement : Prop := ForAllNodalReductions fun _ _ _ _ _ _ _ X Y _ _ => Y.G.IsConnectedGraph ∧ Y.G.eu = X.G.eu
def ReductionActionStatement : Prop := ForAllNodalReductions fun _ _ _ _ _ _ _ X Y _ _ => ∀ (Γ : Type) [Group Γ], X.Ac Γ → Nonempty (Y.Ac Γ)
def ReductionDifferentialsStatement : Prop := ForAllNodalReductions fun _ _ _ _ O B h X _ L r => ∃ ω : Fin h → X.Fn, NodalCurve.FormTupleCondition ω ∧ NodalCurve.FormTupleCondition (r ∘ ω) ∧ ∀ j, ω j ∈ L ∧ NodalCurve.NodalFunctionCondition B (· ∈ O) (ω j)
def SemistableReduction : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ B h (X : NodalCurve K), X.IsAdmissibleNodalCurve B h → ∃ (Y : NodalCurve k) (ω : Fin h → X.Fn) (ω' : Fin h → Y.Fn) (S : Set Y.Pt) (𝒮 : Y.Pt → Set (X.Sk (sm O) (sm O) B)), Y.G.IsConnectedGraph ∧ Y.G.eu = X.G.eu ∧
  (∀ (Γ : Type) [Group Γ], X.Ac Γ → Nonempty (Y.Ac Γ)) ∧ NodalCurve.FormTupleCondition ω ∧ NodalCurve.FormTupleCondition ω' ∧ (∀ j, NodalCurve.NodalFunctionCondition B (· ∈ O) (ω j)) ∧ S.Finite ∧ ∀ z ∉ S, (𝒮 z).Nonempty ∧
    (∀ U ∈ 𝒮 z, (∀ j, ∀ e ≤ 1, U.jt e (ω j) ∈ O ∧ π (U.jt e (ω j)) = NodalCurve.ev (NodalCurve.d^[e] (ω' j)) z) ∧ ∀ w ∉ S, ∀ U' ∈ 𝒮 w, z ≠ w → Disjoint U.U U'.U) ∧
    ∀ a : Fin h → K, (∀ j, a j ∈ O) → ∑ j, π (a j) * NodalCurve.ev (ω' j) z = 0 → ∑ j, π (a j) * NodalCurve.ev (NodalCurve.d (ω' j)) z ≠ 0 →
      ∃ U ∈ 𝒮 z, ∀ Q ∈ U.U, O.valuation (U.ρ ^ 2 * NodalCurve.ev (∑ j, a j • ω j) Q) = O.valuation (NodalCurve.ev X.x Q - NodalCurve.ev X.x U.P)
def ResidueCurvesAndSheets : Prop := ForAllValuationResidueMaps fun K k _ _ O π => ∀ p B (h : ℕ) (X : NodalCurve K) (Γ : Type) [Group Γ], X.IsAdmissibleNodalCurve B h → X.Ac Γ → HasTwoElementaryLayers p Γ (2 * h - 2) → ∃ ω : Fin h → X.Fn, NodalCurve.FormTupleCondition ω ∧ (∀ j, NodalCurve.NodalFunctionCondition B (· ∈ O) (ω j)) ∧
  (∃ U : Fin h → X.Sk (sm O) (sm O) B, (∀ l j, (U l).jt 0 (ω j) ∈ O) ∧ (Matrix.of fun l j => π ((U l).jt 0 (ω j))).det ≠ 0) ∧ ∀ γ : Fin h → Ix h → k, LinearIndependent k γ →
  ∃ (s : ℕ) (c : Fin s → AffineCurveWithVectorField k h) (N : _) (J : NodalAuxiliaryType c → X.Sk (sm O) (sm O) B → Prop), Cv c N ∧ (∀ z : NodalAuxiliaryType c, (c z.1).LiesOnAffineCurve z.2 ↔ ∃ U, J z U) ∧
    (∀ z U, J z U → ∀ e ≤ 1, (∀ j, U.jt e (ω j) ∈ O) ∧ (c z.1).jt z.2 e = cb γ fun j => π (U.jt e (ω j))) ∧ ∀ α (a : Fin h → K), IsGoodVector c N α → (∀ j, a j ∈ O ∧ π (a j) = sy (γ j) α) →
      ∃ (z : Fin (2 * h - 2) → NodalAuxiliaryType c) (U : _ → _), (∀ l, J (z l) (U l)) ∧ (HasOneQuadraticRelationHalfRank fun l => (c (z l).1).jt (z l).2 0) ∧ NodalCurve.SectionFamilyCondition U (∑ j, a j • ω j) fun x y => O.valuation x = O.valuation y
def ForAllUltrafilterHomomorphisms (T : ∀ (I C K : Type) [Field C] [Field K], Ultrafilter I → ((I → C) →+* K) → Prop) : Prop := ForAllBaseFields fun C _ => ForAllBaseFields fun K _ => ∀ I 𝒰 κ, UltraproductFieldCondition 𝒰 κ → T I C K 𝒰 κ
def UltraproductFirstStatement : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (M : I → CoordinatisedFunctionField C) (n : ℕ), (∀ i, (M i).deg ≤ n ∧ gen C (M i).F ≤ n) → ∃ (L : CoordinatisedFunctionField K) (f : _) (q : _), U1 𝒰 κ M L f q
def UltraproductCurveStatement : Prop := ForAllUltrafilterHomomorphisms fun I C K _ _ 𝒰 κ => ∀ (X : I → NodalCurve C) (B : I → Finset C) (h n : ℕ), (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ (X i).NodalCurveSizeCondition (B i) n) → ∃ (Y : NodalCurve K) (B' : _) (f : _) (q : _), IsUltraproductCurve 𝒰 κ X B Y B' f q ∧ Y.IsAdmissibleNodalCurve B' h ∧
  ∀ (Γ : Type) [Group Γ] [Finite Γ], (∀ i, (X i).Ac Γ) → Nonempty (Y.Ac Γ)
def FiniteElementsStatement : Prop := ∀ (I C₀ C D : Type) [NormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField C] [IsUltrametricDist C] [NormedField D] (j : C₀ →+* C) (𝒰 : Ultrafilter I) (l : (I → C) → D) (ν : I → ℕ),
  Isometry j → DenseRange j → IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop → IsAlgClosed D ∧ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (κ : (I → C₀) →+* K) (O : ValuationSubring K) (π : K → D),
    UltraproductFieldCondition 𝒰 κ ∧ IsResidueMap₂ O π ∧ ∀ a, (κ a ∈ O ↔ Fn 𝒰 a) ∧ (Fn 𝒰 a → π (κ a) = l (j ∘ a))
def ReductionSecondAuxiliaryStatement : Prop := ∀ (I C K : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [Field K] (𝒰 : Ultrafilter I) (κ : (I → C) →+* K) (O : ValuationSubring K) (ν : I → ℕ) X B (Y : NodalCurve K) B' f q (g : Y.Fn),
  UltraproductFieldCondition 𝒰 κ → (∀ a, κ a ∈ O ↔ Fn 𝒰 a) → Tendsto ν 𝒰 atTop → IsUltraproductCurve 𝒰 κ X B Y B' f q → (NodalCurve.NodalFunctionCondition B' (· ∈ O) g → ∃ η : ℝ, ∀ᶠ i in 𝒰, NodalCurve.NodalFunctionCondition (B i) (‖·‖ ≤ η) (f g i)) ∧
  ∀ n (U : Fin n → Y.Sk (sm O) (sm O) B') (r : Fin n → I → C), (∀ l, κ (r l) = (U l).ρ) → ∃ ε : C, ε ≠ 0 ∧ ∃ η > (0 : ℝ), ∀ᶠ i in 𝒰, ∃ S : Fin n → NodalSheet (X i) (B i),
    (∀ l, (S l).P = q (U l).P i ∧ (S l).ρ = ε * r l i) ∧ (NodalCurve.SectionFamilyCondition U g (fun x y => O.valuation x = O.valuation y) → NodalCurve.SectionFamilyCondition S (f g i) fun a b => η * ‖b‖ ≤ ‖a‖)
def ChangeOfScale : Prop := AV fun p h C _ _ _ => ∀ (α y : Ix h → C) Φ b, (∀ u : C, HasDoubleZeroRow p α y Φ b → HasDoubleZeroRow p α (u • y) Φ (‖u‖ * b)) ∧ (‖α‖ ≤ 1 →
  (HasDoubleZeroRow p ((p : C) • α) y Φ b → ∃ b', HasDoubleZeroRow p α y Φ b') ∧ ∀ n B, Gd p ((p : C) • α) Φ n b B → ∃ b' B', Gd p α Φ n b' B')
def PeriodStatement : Prop := AV fun p h C _ _ _ => ∀ (C₀ : Type) [NormedField C₀] [CharZero C₀] [IsAlgClosed C₀] (j : C₀ →+* C) (X : NodalCurve C₀) B y Φ c (ω : Fin h → X.Fn), Pf p j X B y Φ c → X.IsAdmissibleNodalCurve B h → NodalCurve.FormTupleCondition ω →
  ∃ γ : Fin h → Ix h → C, (∀ z : X.Pt, CoordinatisedFunctionField.LiesOutside z.2 B → y z = cb γ fun l => j (NodalCurve.ev (ω l) z)) ∧ ∀ (a : Fin h → C₀) α, FunctionVectorRelation j X B y (∑ l, a l • ω l) α ↔ ∀ l, sy (γ l) α = j (a l)
def NodalCurveLimits : Prop := AV fun p h C _ _ _ => ∀ (I C₀ D Γ : Type) [NontriviallyNormedField C₀] [CharZero C₀] [IsAlgClosed C₀] [NormedField D] [CharZero D] [Algebra SeriesGrowthTranscendence.Ab D] [Group Γ] (j : C₀ →+* C) (𝒰 : Ultrafilter I)
  (l : (I → C) → D) (ν : I → ℕ) (X : I → NodalCurve C₀) (B : I → Finset C₀) (y : ∀ i, (X i).Pt → Ix h → C) (Φ : I → _) (b : ℝ) (n : ℕ), Isometry j → DenseRange j → IsStandardPartMap 𝒰 l → Tendsto ν 𝒰 atTop →
  (∀ x, l (fun _ => algebraMap SeriesGrowthTranscendence.Ab C x) = algebraMap SeriesGrowthTranscendence.Ab D x) → HasTwoElementaryLayers p Γ (2 * h - 2) → (∀ i, (X i).Ac Γ) → (∀ i, (X i).IsAdmissibleNodalCurve (B i) h ∧ (X i).NodalCurveSizeCondition (B i) n ∧ Pf p j (X i) (B i) (y i) (Φ i) b ∧ Dim p (Φ i)) →
  ∃ (s : ℕ) (c : Fin s → AffineCurveWithVectorField D h) (N : _), CurvesCarryingRows p (fun ζ => ls 𝒰 l (Φ · ζ)) c N ∧ ∀ F F', (∀ i, DoubledVariablePolynomialCondition (X i) (B i) (y i) (F i)) → IsPolynomialLimit 𝒰 l F F' → IsLimitOfChowForms F' (FormZeroSet c)
def NodalCurveExamples : Prop := (∃ (X : NodalCurve ℂ) (B : _), X.IsAdmissibleNodalCurve B 2 ∧ Nonempty X.H) ∧ (∃ (Γ : Type) (_ : Group Γ) (r : ℤ), HasTwoElementaryLayers 3 Γ r) ∧ ¬ ForAllGaussValuationFamilies fun _ _ _ _ _ _ T _ _ _ => Subsingleton T.I
def NodalReductionImplications : Prop := (FlowExistence → GraphSumStatement ∧ CoveringStatement₂ ∧ DualisingSheafSections) ∧ (FlowExistence → CoveringStatement₂ → SharpCount ∧ AuxiliaryGraphStatement) ∧ (GraphSumStatement → CoveringStatement₂ → LargenessStatement) ∧ (ComponentQuotient → QuotientStatement) ∧ (QuotientStatement → CoveringStatement₂ → SharpCount → AuxiliaryGraphStatement → LargenessStatement → DeepLayerStatement) ∧ (DualisingSheafSections → ReductionCombinedStatement) ∧ (FunctionAndNormValues₂ → FlowExistence → DualisingSheafSections → NoBasePoint) ∧
  (FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → LagrangianStatement ∧ PencilStatement) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → LagrangianStatement → PencilStatement → MultiplicityFromSet → NodalLimitStatement) ∧ (FunctionAndNormValues₂ → AffineModelExists ∧ ComponentChowForm ∧ UltraproductFirstStatement) ∧ (FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → LagrangianStatement → PencilStatement → NodalLimitStatement → AffineModelExists → ReductionAuxiliaryStatement) ∧
  (FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → ComponentChowForm → ChowFormExists₂) ∧ (FunctionAndNormValues₂ → GraphSumStatement → DualisingSheafSections → ReductionCombinedStatement → PencilStatement → FormUniquenessStatement → ChowFormUnique) ∧ (MultiplicityFromSet → FormUniquenessStatement → ChowFormLinearFactors) ∧ (GaussFamilyFirstStatement → DiscTreeStatement → NodalCurveExamples) ∧ (GaussValueGroupApproximation → GaussValuationsDefectless) ∧ (GaussValueGroupApproximation → GaussValuationsDefectless → GaussFamilySecondStatement ∧ LatticesReduceFullDimension) ∧ (FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → RegionValuesAndResidues → CharacterMultisetStatement) ∧
  (FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → LatticesReduceFullDimension → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula) ∧ (FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → GaussFamilySecondStatement → RegionValuesAndResidues → CharacterMultisetStatement → LocalDegreeStatement) ∧ (FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → LocalDegreeStatement → ConnectednessStatement) ∧ (FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → LogarithmicFormsReduce ∧ ReductionGraphStatement ∧ ReductionActionStatement) ∧
  (FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussFamilySecondStatement → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → LocalDegreeStatement → SheetsStatement) ∧ (FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → ConnectednessStatement → ReductionNodesStatement) ∧ (FunctionAndNormValues₂ → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → DualisingSheafSections → LatticesReduceFullDimension → LogarithmicFormsReduce → ReductionNodesStatement → ReductionDifferentialsStatement) ∧
  (FunctionAndNormValues₂ → GaussFamilyFirstStatement → GaussFamilySecondStatement → DiscTreeStatement → RegionValuesAndResidues → CharacterMultisetStatement → SheetsStatement → ReductionGraphStatement → ReductionNodesStatement → ReductionActionStatement → ReductionDifferentialsStatement → SemistableReduction) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → ReductionCombinedStatement → SemistableReduction → DeepLayerStatement → ReductionAuxiliaryStatement → ResidueCurvesAndSheets) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → UltraproductFirstStatement → UltraproductCurveStatement) ∧ (FunctionAndNormValues₂ → DualisingSheafSections → PeriodStatement) ∧
  (FunctionAndNormValues₂ → DualisingSheafSections → LimitsOfRows → FiniteElementsStatement → UltraproductCurveStatement → ReductionSecondAuxiliaryStatement → ChangeOfScale → PeriodStatement → ResidueCurvesAndSheets → NodalCurveLimits)
end ProPGrothendieck.NodalCurveReduction

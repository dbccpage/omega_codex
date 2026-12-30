import Mathlib
import Gln.AnabelianGeometry.RiemannExistence.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

section
variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

def Nice (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), U ∈ nhds x → ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ SimplyConnectedSpace V

def IsFiniteCovering (p : C(Y, X)) : Prop := IsCoveringMap p ∧ ∀ x, (p ⁻¹' {x}).Finite

def MovesInCover (p : C(Y, X)) (g : G X) (r s : Y) : Prop := g ∈ profinitePathMap p '' P r s

def Emb (A : Set C(X, ℂ)) : Prop := Topology.IsEmbedding (fun (x : X) (f : A) => f.1 x)

structure IsVar (O : Subalgebra ℂ C(X, ℂ)) : Prop where
  sm : Algebra.Smooth ℂ O
  emb : Emb (O : Set C(X, ℂ))
  pts : ∀ φ : O →ₐ[ℂ] ℂ, ∃ x, ∀ f : O, φ f = f.1 x
  nice : Nice X

def IntegralFunctions (O : Subalgebra ℂ C(X, ℂ)) (p : C(Y, X)) : Set C(Y, ℂ) :=
  {f | ∃ (n : ℕ) (c : Fin n → C(X, ℂ)), (∀ i, c i ∈ O) ∧
    ∀ y, f y ^ n + ∑ i, c i (p y) * f y ^ (i : ℕ) = 0}

def Mor (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(Y, ℂ)) (h : C(X, Y)) : Prop :=
  ∀ f ∈ O', f.comp h ∈ O

def CarriesFunctionsAlong (τ : ℂ ≃+* ℂ) (t : X ≃ X') (A : Set C(X, ℂ)) (A' : Set C(X', ℂ)) : Prop :=
  (∀ f ∈ A, ∃ f' ∈ A', ∀ x, f' (t x) = τ (f x)) ∧ ∀ f' ∈ A', ∃ f ∈ A, ∀ x, f' (t x) = τ (f x)

structure ConjugateVarietyPair (τ : ℂ ≃+* ℂ) (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ))
    (O' : Subalgebra ℂ C(X', ℂ)) : Prop where
  l : IsVar O
  r : IsVar O'
  tw : CarriesFunctionsAlong τ t (O : Set C(X, ℂ)) (O' : Set C(X', ℂ))

structure CjC (τ : ℂ ≃+* ℂ) (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(X', ℂ))
    (p : C(Y, X)) (p' : C(Y', X')) (ψ : Y ≃ Y') : Prop where
  l : IsFiniteCovering p
  r : IsFiniteCovering p'
  projComm : ∀ y, p' (ψ y) = t (p y)
  tw : CarriesFunctionsAlong τ ψ (IntegralFunctions O p) (IntegralFunctions O' p')

def Rel (τ : ℂ ≃+* ℂ) (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(X', ℂ))
    (x y : X) (g : G X) (g' : G X') : Prop :=
  g' ∈ P (t x) (t y) ∧ ∀ (Y Y' : Type) [TopologicalSpace Y] [TopologicalSpace Y'] (p : C(Y, X))
    (p' : C(Y', X')) (ψ : Y ≃ Y'), CjC τ t O O' p p' ψ → ∀ r s, p r = x → p s = y →
    MovesInCover p g r s → MovesInCover p' g' (ψ r) (ψ s)

def IsGaloisTransport (τ : ℂ ≃+* ℂ) (t : X ≃ X') (O : Subalgebra ℂ C(X, ℂ)) (O' : Subalgebra ℂ C(X', ℂ))
    (E : G X →ₜ* G X') : Prop := ∀ x y, ∀ g ∈ P x y, Rel τ t O O' x y g (E g)
end

abbrev Lf (S : Set ℂ) : Type := {z : ℂ // z ∉ S}

def LineFunctionAlgebra (S : Set ℂ) : Subalgebra ℂ C(Lf S, ℂ) :=
  Algebra.adjoin ℂ {f | (∀ z, f z = z.1) ∨ ∃ s ∈ S, ∀ z, f z * (z.1 - s) = 1}

def ModuliFunctionAlgebra (I : Type) : Subalgebra ℂ C(M I, ℂ) :=
  Algebra.adjoin ℂ {f | ∃ i j k l : I, k ≠ l ∧
    ∀ a : PlaneConfiguration I, f (mk a) * (a.1 k - a.1 l) = a.1 i - a.1 j}

def ex (s : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)

def Circ {S : Set ℂ} (b : ℂ) {z : Lf S} (γ : Path z z) : Prop :=
  b ∈ S ∧ (∀ s ∈ S, s ≠ b → ‖z.1 - b‖ < ‖s - b‖) ∧
    ∀ u : unitInterval, (γ u).1 = b + ex u * (z.1 - b)

def one : ProfiniteInt₃ := Hat.of (Multiplicative.ofAdd 1)

def Chi (τ : ℂ ≃+* ℂ) (m : ProfiniteInt₃) : Prop :=
  ∀ N k : ℕ, 0 < N → τ (ex (1 / N)) = ex (1 / N) ^ k → ∃ w : ProfiniteInt₃, lp one m = one ^ k * w ^ N

def IsActionOnLine (τ : ℂ ≃+* ℂ) {S S' : Set ℂ} (t : Lf S ≃ Lf S') (E : G (Lf S) →ₜ* G (Lf S')) : Prop :=
  S.Finite ∧ (∀ z, (t z).1 = τ z.1) ∧ IsGaloisTransport τ t (LineFunctionAlgebra S) (LineFunctionAlgebra S') E

def IsTowerAction (τ : ℂ ≃+* ℂ) (t : ∀ I, M I ≃ M I) (E : Fam) : Prop :=
  ∀ (I : Type) [Finite I], (∀ a a' : PlaneConfiguration I, (∀ i, a'.1 i = τ (a.1 i)) → t I (mk a) = mk a') ∧
    IsGaloisTransport τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (E I)

def C1 : Prop := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (p : C(Y, X)), IsFiniteCovering p →
  ∀ (r : Y) (y : X), ∀ g ∈ P (p r) y, ∃! s, p s = y ∧ MovesInCover p g r s
def C2 : Prop := ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (p : C(Y, X)) (h : C(Z, X)), IsFiniteCovering p → ∀ q : C({w : Z × Y // h w.1 = p w.2}, Z),
  (∀ w, q w = w.1.1) → IsFiniteCovering q ∧ (IsFiniteCovering h → IsFiniteCovering (h.comp q))
def C3 : Prop := ∀ (X Γ : Type) [TopologicalSpace X] [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  [DiscreteTopology Γ] (ρ : G X →ₜ* Γ), Nice X →
  ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y, X)) (e : X × Γ ≃ Y), IsFiniteCovering p ∧
    (∀ w, p (e w) = w.1) ∧ ∀ x y a b g, MovesInCover p g (e (x, a)) (e (y, b)) → b = ρ g * a
def GaloisTopologyFact1 : Prop := ∀ S : Set ℂ, S.Finite → Nice (Lf S) ∧ PathConnectedSpace (Lf S)
def FillingStatement : Prop := ∀ (S S' : Set ℂ) (i : C(Lf S', Lf S)), S'.Finite → (∀ z, (i z).1 = z.1) →
  ∀ x y : Lf S', Set.SurjOn (profinitePathMap i) (P x y) (P (i x) (i y)) ∧
  ∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (ρ : G (Lf S') →ₜ* Γ),
    (∀ b ∈ S', b ∉ S → ∃ (z : Lf S') (γ : Path z z), Circ b γ ∧ ρ (cls γ) = 1) →
    ∀ g ∈ P x y, ∀ h ∈ P x y, profinitePathMap i g = profinitePathMap i h → ρ g = ρ h

section
variable (X Y X' Y' : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']
def R1' : Prop := ∀ (O : Subalgebra ℂ C(X, ℂ)) (p : C(Y, X)), IsVar O → IsFiniteCovering p → Emb (IntegralFunctions O p)
def R2' : Prop := ∀ τ (t : X ≃ X') O O' (p : C(Y, X)), ConjugateVarietyPair τ t O O' → IsFiniteCovering p →
  ∃ (Z : Type) (_ : TopologicalSpace Z) (p' : C(Z, X')) (ψ : Y ≃ Z), CjC τ t O O' p p' ψ
def R4' : Prop := ∀ τ (t : X ≃ X') O O' (p : C(Y, X)) (p' : C(Y', X')) ψ, ConjugateVarietyPair τ t O O' →
  CjC τ t O O' p p' ψ → ∀ r s, Joined r s → Joined (ψ r) (ψ s)
def R0' : Prop := ∀ O : Subalgebra ℂ C(X, ℂ), IsVar O → IntegralFunctions O (ContinuousMap.id X) = O ∧
  ∀ f ∈ O, ∀ g : C(X, ℂ), f * g = 1 → g ∈ O
def G1' : Prop := ∀ τ (t : X ≃ X') O O', ConjugateVarietyPair τ t O O' → ∀ x y, ∀ g ∈ P x y,
  ∃! g', Rel τ t O O' x y g g'
def G2' : Prop := ∀ τ (t : X ≃ X') O O', ConjugateVarietyPair τ t O O' → ∃ E, IsGaloisTransport τ t O O' E
def G3' : Prop := ∀ τ (t : X ≃ X') (u : Y ≃ Y') O O' Q Q' E F (h : C(X, Y)) (h' : C(X', Y')),
  ConjugateVarietyPair τ t O O' → ConjugateVarietyPair τ u Q Q' → IsGaloisTransport τ t O O' E → IsGaloisTransport τ u Q Q' F → Mor O Q h →
  (∀ x, h' (t x) = u (h x)) → ∀ g, profinitePathMap h' (E g) = F (profinitePathMap h g)
def G4' : Prop := ∀ τ (t : X ≃ X') O O' E, ConjugateVarietyPair τ t O O' → IsGaloisTransport τ t O O' E →
  ∀ x y, Set.BijOn E (P x y) (P (t x) (t y))
def G5' : Prop := ∀ (τ : ℂ ≃+* ℂ) (t : X ≃ X') O O' (h : C(X, X')), ConjugateVarietyPair τ t O O' → Continuous τ →
  (∀ x, h x = t x) → IsGaloisTransport τ t O O' (profinitePathMap h)
def V3' : Prop := ∀ (O : Subalgebra ℂ C(X, ℂ)) (J : Type) (l : C(X, M J)) (h : J → C(X, ℂ)),
  IsVar O → (∀ j, h j ∈ O) → Rep l (fun x j => h j x) → Mor O (ModuliFunctionAlgebra J) l
end
def A1 (F : ∀ (X : Type) [TopologicalSpace X], Prop) : Prop := ∀ (X : Type) [TopologicalSpace X], F X
def A2 (F : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], Prop) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], F X Y
def A4 (F : ∀ (X Y Z W : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W], Prop) : Prop :=
  ∀ (X Y Z W : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W], F X Y Z W
def R0 : Prop := A1 R0'
def R1 : Prop := A2 R1'
def R2 : Prop := ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z],
  R2' X Y Z
def R4 : Prop := A4 R4'
def G1 : Prop := A2 G1'
def G2 : Prop := A2 G2'
def G3 : Prop := A4 G3'
def G4 : Prop := A2 G4'
def G5 : Prop := A2 G5'
def V3 : Prop := A1 V3'

def R3 : Prop := ∀ (X Y X' Y' U V U' V' : Type) [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace U'] [TopologicalSpace V'] τ (t : X ≃ X') (u : Y ≃ Y') O O' Q Q'
  (p : C(U, X)) (p' : C(U', X')) (ψ : U ≃ U') (q : C(V, Y)) (q' : C(V', Y')) (φ : V ≃ V')
  (h : C(X, Y)) (k : C(U, V)), IsVar Q' → CjC τ t O O' p p' ψ → CjC τ u Q Q' q q' φ →
  Mor O Q h → (∀ w, q (k w) = h (p w)) → Continuous (fun w => φ (k (ψ.symm w)))
def V0 : Prop := ∀ (X n d : Type) [TopologicalSpace X] [Finite n] [Finite d] (c : n → C(X, ℂ))
  (D : d → MvPolynomial n ℂ) (O : Subalgebra ℂ C(X, ℂ)),
  Topology.IsEmbedding (fun x i => c i x) →
  Set.range (fun x i => c i x) = {v | ∀ j, MvPolynomial.eval v (D j) ≠ 0} →
  O = Algebra.adjoin ℂ {f | (∃ i, f = c i) ∨
    ∃ j, ∀ x, f x * MvPolynomial.eval (fun i => c i x) (D j) = 1} → IsVar O
def V1 : Prop := ∀ S : Set ℂ, S.Finite → IsVar (LineFunctionAlgebra S)
def V2 : Prop := ∀ (I : Type) [Finite I], IsVar (ModuliFunctionAlgebra I) ∧ PathConnectedSpace (M I)
def V4 : Prop := ∀ τ : ℂ ≃+* ℂ,
  (∀ (S S' : Set ℂ) (t : Lf S ≃ Lf S'), (∀ z, (t z).1 = τ z.1) →
    CarriesFunctionsAlong τ t (LineFunctionAlgebra S : Set C(Lf S, ℂ)) (LineFunctionAlgebra S' : Set C(Lf S', ℂ))) ∧
  (∀ (I : Type) (t : M I ≃ M I),
    (∀ a a' : PlaneConfiguration I, (∀ i, a'.1 i = τ (a.1 i)) → t (mk a) = mk a') →
    CarriesFunctionsAlong τ t (ModuliFunctionAlgebra I : Set C(M I, ℂ)) (ModuliFunctionAlgebra I : Set C(M I, ℂ))) ∧
  ∀ I : Type, ∃ t : M I ≃ M I, ∀ a a' : PlaneConfiguration I, (∀ i, a'.1 i = τ (a.1 i)) → t (mk a) = mk a'
def L1 : Prop := ∀ τ : ℂ ≃+* ℂ,
  (∀ S S' : Set ℂ, S.Finite → S' = τ '' S → ∃ (t : Lf S ≃ Lf S') (E : _), IsActionOnLine τ t E) ∧
  (∀ S S' (t : Lf S ≃ Lf S') E, IsActionOnLine τ t E → ConjugateVarietyPair τ t (LineFunctionAlgebra S) (LineFunctionAlgebra S') ∧
    ∀ x y, Set.BijOn E (P x y) (P (t x) (t y))) ∧
  ∀ S S' T T' (t : Lf S ≃ Lf S') (u : Lf T ≃ Lf T') E F (h : ℂ[X]) (l : C(Lf S, Lf T))
    (l' : C(Lf S', Lf T')), IsActionOnLine τ t E → IsActionOnLine τ u F → (∀ z, (l z).1 = h.eval z.1) →
    (∀ z, (l' z).1 = (h.map (τ : ℂ →+* ℂ)).eval z.1) → ∀ g, profinitePathMap l' (E g) = F (profinitePathMap l g)
def L2 : Prop := ∀ τ : ℂ ≃+* ℂ, ∃ t E, IsTowerAction τ t E ∧
  (∀ (I : Type) [Finite I] x y, Set.BijOn (E I) (P x y) (P (t I x) (t I y))) ∧
  (∀ (I J : Type) [Finite I] (j : J ↪ I), (∀ x, fg j (t I x) = t J (fg j x)) ∧
    ∀ g, profinitePathMap (fg j) (E I g) = E J (profinitePathMap (fg j) g)) ∧
  ∀ (J : Type) [Finite J] S S' (u : Lf S ≃ Lf S') F (h : J → ℂ[X]) (l : C(Lf S, M J))
    (l' : C(Lf S', M J)), IsActionOnLine τ u F → Rep l (fun z j => (h j).eval z.1) →
    Rep l' (fun z j => ((h j).map (τ : ℂ →+* ℂ)).eval z.1) → ∀ g, profinitePathMap l' (F g) = E J (profinitePathMap l g)

structure PowerCoverData (S T T0 : Set ℂ) (b : ℂ) (N k : ℕ) (w : C(Lf T, Lf S)) (i : C(Lf T, Lf T0))
    (R : C(Lf T0, Lf T0)) (o : Lf T0) : Prop where
  fin : S.Finite
  pos : 0 < N
  mem : b ∈ S
  hT : T = {z | b + z ^ N ∈ S}
  hT0 : T0 = T \ {0}
  hw : ∀ z, (w z).1 = b + z.1 ^ N
  hi : ∀ z, (i z).1 = z.1
  hR : ∀ z, (R z).1 = ex (1 / N) ^ k * z.1
  ho : o.1 = 0
def GaloisTopologyFact2 : Prop := ∀ (S : Set ℂ) b N, S.Finite → b ∈ S → 0 < N → ∃ (T T0 : Set ℂ) (w : C(Lf T, Lf S)) (i : _) (o : _), T.Finite ∧
  Function.Surjective w ∧ ∀ k, ∃ R, PowerCoverData S T T0 b N k w i R o
def ArcOverCircle : Prop := ∀ S T T0 b N (w : C(Lf T, Lf S)) (i : C(Lf T, Lf T0)) o (v : Lf T) (γ : Path (w v) (w v)), Circ b γ →
  (∃ R, PowerCoverData S T T0 b N 0 w i R o) →
  (∃ η : Path v v, Circ 0 η ∧ profinitePathMap w (cls η) = cls γ ^ N) ∧ ∃ δ ∈ P o (i v), ∀ k R, PowerCoverData S T T0 b N k w i R o →
    ∃ v' : Lf T, i v' = R (i v) ∧ ∃ α ∈ P v v', profinitePathMap w α = cls γ ^ k ∧ profinitePathMap i α = profinitePathMap R δ * δ⁻¹
def RotationIsCuspLoopPower : Prop := ∀ S T T0 b N (w : C(Lf T, Lf S)) (i : C(Lf T, Lf T0)) o (z : Lf S) (γ : Path z z), Circ b γ →
  (∃ R, PowerCoverData S T T0 b N 0 w i R o) → ∀ v : Lf T, ∀ δ ∈ P o (i v), ∃ ε ∈ P z (w v),
    ∀ k R, PowerCoverData S T T0 b N k w i R o → ∀ v' : Lf T, i v' = R (i v) → ∀ α ∈ P v v',
    profinitePathMap i α = profinitePathMap R δ * δ⁻¹ →
    ∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
      (ρ : G (Lf S) →ₜ* Γ), (∀ a : Γ, a ^ N = 1) → ρ (profinitePathMap w α) = ρ (ε * cls γ ^ k * ε⁻¹)
def GaloisActionLimitStatement : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] (A κ : Type) [TopologicalSpace A] (C : Set A)
  (u : κ → A → H) (W : κ → Set H), IsCompact C → (∀ k, Continuous (u k)) → (∀ k, IsClosed (W k)) →
  (∀ (Γ : Type) [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] (ρ : H →ₜ* Γ),
    ∃ c ∈ C, ∀ k, ρ (u k c) ∈ ρ '' W k) → ∃ c ∈ C, ∀ k, u k c ∈ W k
def X1 : Prop := (∀ τ, ∃ m, Chi τ m) ∧ ∀ (H K : Type) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [Group K]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
  (φ : H →ₜ* K) (g c : H) (m : ProfiniteInt₃), φ (zp g m) = zp (φ g) m ∧ zp (c * g * c⁻¹) m = c * zp g m * c⁻¹ ∧
    lp g m = zp g (lp one m) ∧ zp g one = g ∧
    Set.range (zp g) = closure (Set.range fun k : ℕ => g ^ k)
def CuspStatement₂ : Prop := ∀ τ m S S' (t : Lf S ≃ Lf S') E b (z : Lf S) (γ : Path z z) (z' : Lf S')
  (γ' : Path z' z'), Chi τ m → IsActionOnLine τ t E → Circ b γ → Circ (τ b) γ' →
  ∃ ε ∈ P z' (t z), E (cls γ) = ε * lp (cls γ') m * ε⁻¹
def TurnIsCircleImage : Prop := ∀ (I : Type) [Finite I] (A : Set I) (b : PlaneConfiguration I) (c : ℂ) (h : I → ℂ[X]),
  (∀ i ∉ A, b.1 i ≠ c) → (∀ i ∈ A, h i = C c + C (b.1 i - c) * X) → (∀ i ∉ A, h i = C (b.1 i)) →
  ∀ S, S = {0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} → S.Finite ∧
  ∃ l : C(Lf S, PlaneConfiguration I), (∀ z i, (l z).1 i = (h i).eval z.1) ∧
    (∃ (z : Lf S) (γ : Path z z), Circ 0 γ ∧ Turn A (γ.map l.continuous)) ∧
    ∀ r : ℝ, (∀ i ∈ A, ‖b.1 i - c‖ < r) → (∀ i ∉ A, r < ‖b.1 i - c‖) →
      ∃ (z : Lf S) (γ : Path z z), z.1 = 1 ∧ Circ 0 γ
def TurnsConjugate : Prop := ∀ (I : Type) [Finite I] (A : Set I) (a : M I) g g', IsClusterTwist A a g → IsClusterTwist A a g' →
  ∃ c ∈ P a a, g' = c * g * c⁻¹
def Tow (τ : ℂ ≃+* ℂ) (t : ∀ I, M I ≃ M I) (E : Fam) : Prop := IsTowerAction τ t E ∧
  (∀ (I : Type) [Finite I] x y, Set.BijOn (E I) (P x y) (P (t I x) (t I y))) ∧
  (∀ (I J : Type) [Finite I] (j : J ↪ I), (∀ x, fg j (t I x) = t J (fg j x)) ∧
    ∀ g, profinitePathMap (fg j) (E I g) = E J (profinitePathMap (fg j) g)) ∧
  ∀ (J : Type) [Finite J] S S' (u : Lf S ≃ Lf S') F (h : J → ℂ[X]) (l : C(Lf S, M J))
    (l' : C(Lf S', M J)), IsActionOnLine τ u F → Rep l (fun z j => (h j).eval z.1) →
    Rep l' (fun z j => ((h j).map (τ : ℂ →+* ℂ)).eval z.1) → ∀ g, profinitePathMap l' (F g) = E J (profinitePathMap l g)
def TurnStatement : Prop := ∀ τ m t E, Chi τ m → Tow τ t E → ∀ (I : Type) [Finite I] (A : Set I) (a : M I) g,
  IsClusterTwist A a g → ∃ c ∈ P a (t I a), E I g = c * lp g m * c⁻¹
def SystemStatement : Prop := ∀ τ m t E, Chi τ m → Tow τ t E →
  ∃ B, Sys m B ∧ ∀ (I : Type) [Finite I] (a : M I), IsFamilyThenPath B a (t I a) (E I)
def SeparableRootCover : Prop := ∀ (S : Set ℂ) (g : ℂ[X][X]), S.Finite → g.Monic →
  (∀ z ∉ S, (g.map (evalRingHom z)).Separable) →
  ∀ p : C({w : Lf S × ℂ // g.evalEval w.1.1 w.2 = 0}, Lf S), (∀ w, p w = w.1.1) → IsFiniteCovering p
def GaloisTopologyFact3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (g : K[X][X]), g.Monic →
  (g.map (algebraMap K[X] (RatFunc K))).Separable → ∃ S : Set K, S.Finite ∧
    ∀ (ι : K →+* ℂ) (z : ℂ), z ∉ ι '' S → (g.map (eval₂RingHom ι z)).Separable
def FieldIsoExtension : Prop := (∀ (K : Type) [Field K] [Countable K] (ι σ : K →+* ℂ),
  ∃ τ : ℂ ≃+* ℂ, ∀ c, τ (ι c) = σ c) ∧ Countable RatFuncClosure₂
def GaloisTopologyStatement : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (ι σ : K →+* ℂ) (τ : ℂ ≃+* ℂ) t E,
  (∀ c, τ (ι c) = σ c) → Tow τ t E → Tr ι σ E

def galoisTopologyStatement1 : Prop := NonPolarizableAndCovers.RiemannExistenceTheorem → R0
def galoisTopologyStatement2 : Prop := NonPolarizableAndCovers.RiemannExistenceTheorem → R1
def lR2 : Prop := NonPolarizableAndCovers.RiemannExistenceTheorem → R2
def galoisTopologyStatement3 : Prop := R1 → R3
def galoisExistsUniqueImplication : Prop := C1 → C2 → C3 → R2 → R3 → R4 → G1
def galoisTopologyStatement4 : Prop := C1 → G1 → G2
def galoisTopologyStatement5 : Prop := C1 → C2 → R1 → R2 → R3 → G1 → G3
def galoisTopologyStatement6 : Prop := C1 → G1 → G4
def galoisTopologyStatement7 : Prop := R1 → G5
def galoisTopologyStatement8 : Prop := V0 → V1
def galoisTopologyStatement9 : Prop := R0 → V3
def lL1 : Prop := R0 → V1 → V4 → G2 → G3 → G4 → L1
def lL2 : Prop := V1 → V2 → V3 → V4 → G2 → G3 → G4 → L1 → L2
def rotationImplication : Prop := FillingStatement → GaloisTopologyFact2 → ArcOverCircle → RotationIsCuspLoopPower
def galoisTopologyStatement10 : Prop := L1 → GaloisTopologyFact2 → ArcOverCircle → RotationIsCuspLoopPower → GaloisActionLimitStatement → X1 → CuspStatement₂
def turnStatementImplication : Prop := V2 → L1 → X1 → CuspStatement₂ → TurnIsCircleImage → TurnsConjugate → TurnStatement
def systemImplication : Prop := V2 → TurnStatement → SystemStatement
def galoisTopologyImplication : Prop := L1 → R2 → SeparableRootCover → GaloisTopologyFact3 → GaloisTopologyStatement
def galoisActionConclusion : Prop := L2 → X1 → SystemStatement → FieldIsoExtension → GaloisTopologyStatement → GaloisActionStatement

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevels
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B B' G ι : Type} [Group G]

section
variable (H : Subgroup (𝔾 p)) (T : Set (Place p))

structure IsQuo (f : 𝔾 p → G) : Prop where
  mul : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g * f h
  lc : IsLocallyConstant fun g : H => f g
  unr : ∀ w ∉ T, ∀ g ∈ w.I ⊓ H, f g = 1

structure Generates (s : Set (𝔾 p)) : Prop where
  le : s ⊆ H
  gen : ∀ (G : Type) [Group G] [Finite G] (f : 𝔾 p → G), IsPGroup p G → IsQuo H T f → ∀ g ∈ H, f g ∈ Submonoid.closure (f '' s)

structure IsGens (b : ι → 𝔾 p) : Prop where
  mem : ∀ i, b i ∈ H
  surj : ∀ y : ι → Multiplicative (ZMod p), ∃ f, IsQuo H T f ∧ ∀ i, f (b i) = y i
  inj : ∀ f : 𝔾 p → Multiplicative (ZMod p), IsQuo H T f → (∀ i, f (b i) = 1) → ∀ g ∈ H, f g = 1

def Solves : Prop := ∀ (G G₀ : Type) [Group G] [Finite G] [Group G₀] (π : G →* G₀), IsPGroup p G → Function.Surjective π → Nat.card π.ker = p →
  ∀ f, IsQuo H T f → (∀ w ∈ T, ∃ l, IsQuo (w.D ⊓ H) .univ l ∧ ∀ g ∈ w.D ⊓ H, π (l g) = f g) → ∃ l, IsQuo H T l ∧ ∀ g ∈ H, π (l g) = f g

def IsEig (sg : Bool) (g : 𝔾 p) : Prop := ∀ (G : Type) [Group G] [Finite G] (f : 𝔾 p → G), IsPGroup p G → IsQuo H .univ f →
  f (complexConjugation p * g * (complexConjugation p)⁻¹) = if sg then f g else (f g)⁻¹

structure IsPair (w : Place p) (q : ℕ) (τ φ : 𝔾 p) : Prop where
  inertia : Generates (w.I ⊓ H) .univ {τ}
  gen : Generates (w.D ⊓ H) .univ {τ, φ}
  ex : ∀ (G : Type) [Group G] [Finite G] (a b : G), IsPGroup p G → Commute a b → a ^ q = 1 → ∃ f, IsQuo (w.D ⊓ H) .univ f ∧ f τ = a ∧ f φ = b

structure IsUnits (w : Place p) (u : ι → 𝔾 p) : Prop where
  mem : ∀ a, u a ∈ w.I ⊓ H
  gen : ∀ (B : Type) [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] (δ : ↥(w.D ⊓ H) →* B), IsCont B δ → (∀ g, δ g - 1 ∈ maximalIdeal B) →
    (∀ g : ↥(w.D ⊓ H), IsOfFinOrder (cl (w.D ⊓ H) .univ g) → δ g = 1) → ∀ g : ↥(w.D ⊓ H), g.1 ∈ w.I →
    ∀ e : ℕ, ∃ y ∈ Submonoid.closure (δ '' {h | h.1 ∈ Set.range u}), δ g - y ∈ maximalIdeal B ^ e

variable [CommRing B] [IsLocalRing B] (t : Fin n → B)

def Cong (e : ℕ) (y z : Mat n B) : Prop := ∀ i k, y i k - z i k ∈ maximalIdeal B ^ e
def Near (y : Mat n B) : Prop := ∀ i k, (y - 1) i k ∈ maximalIdeal B
def Conv (a : ℕ → B) (b : B) : Prop := ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, a m - b ∈ maximalIdeal B ^ e

structure IsResiduallyTrivialRep (x : 𝔾 p → Mat n B) : Prop where
  near : ∀ g ∈ H, Near (x g)
  mul : ∀ g ∈ H, ∀ h ∈ H, x (g * h) = triangularAlgebraMul t (x g) (x h)
  cont : ∀ i k, IsCont B fun g : H => x g i k
  unr : ∀ w ∉ T, ∀ g ∈ w.I ⊓ H, x g = 1

structure IsPr (x : 𝔾 p → Mat n B) : Prop extends IsResiduallyTrivialRep H T t x where
  par : ∀ g ∈ H, triangularAlgebraMul t (x (complexConjugation p * g * (complexConjugation p)⁻¹))ᵀ (x g) = 1

structure IsTri (c : 𝔾 p → Mat n B) : Prop extends IsResiduallyTrivialRep H .univ t c where
  upper : ∀ g ∈ H, c g ∈ tri n B true
  tors : ∀ g ∈ H, IsOfFinOrder (cl H .univ g) → ∀ i, c g i i = 1

def Word (b : ι → 𝔾 p) (y : ι → Mat n B) (g : 𝔾 p) (Y : Mat n B) : Prop := g ∈ H ∧ ∀ (G : Type) [Group G] [Finite G] (f : 𝔾 p → G), IsPGroup p G → IsQuo H T f →
  ∀ e, ∃ l : List ι, f g = (l.map fun i => f (b i)).prod ∧ Cong e Y ((l.map y).foldr (triangularAlgebraMul t) 1)

def diamondEquation (q : ℕ) (η : Fin (n + 1) → B) (Φ : Mat n B) : Polynomial B := ((1 + RankInduction₂.poly η) ^ q - 1) %ₘ (toMat t (Φ - 1)).charpoly

def Sep (Φ : Mat n B) (𝔮 : Ideal B) : Prop := ∀ (κ : Type) [Field κ] (f : B →+* κ), RingHom.ker f ≤ 𝔮 → ((toMat t Φ).charpoly.map f).Separable

end

def ShaVanishes (S : D.K.Lev) : Prop := ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, ∀ g : D.K.G, ↑g ∈ w.D → η g = 0) → η = 0

structure Mark (D : Setting p) (S : D.K.Lev) where
  V : Type
  Q : Type
  [finV : Fintype V]
  [finQ : Fintype Q]
  stable : IsStable D.F S.set
  w : V → Place p
  std : ∀ i, w i ∈ Set.range (Place.ofQ p)
  up : ∀ i, w i ∈ D.E.P
  wild : IsReps D.F (pPlaces p) w
  u : ∀ i, Fin ((w i).locDeg D.k) → 𝔾 p
  units : ∀ i, IsUnits D.k (w i) (u i)
  q : Q → ℕ → QPlace
  tame : IsReps D.F (tames S) fun i => .ofSeq p (q i)
  τ : Q → ℕ → GQ
  φ : Q → ℕ → GQ
  isTau : ∀ i, (Place.ofSeq p (q i)).IsTau D.K.G (ofSeq p (τ i))
  isFrob : ∀ i, (Place.ofSeq p (q i)).IsFrob D.K.G (ofSeq p (φ i))
  pair : ∀ i, IsPair D.k (.ofSeq p (q i)) 0 (ofSeq p (τ i)) (ofSeq p (φ i))
  lev : ℕ → D.K.Lev
  stages : Stages S lev
  lev_set : ∀ m, (lev m).set = pPlaces p ∪ ⋃ i, (Place.ofQ p (q i m)).prime D.F
  pairs : ∀ i (e : ℕ), ∀ᶠ m in NatHyperfilter, IsPair D.k (.ofQ p (q i m)) (p ^ e) (ofAbsGaloisRat p (τ i m)) (ofAbsGaloisRat p (φ i m))
attribute [instance] Mark.finV Mark.finQ

variable (M : Mark D S)

abbrev Mark.U : Type := Σ i, Fin ((M.w i).locDeg D.k)
def Mark.dim (n : ℕ) : ℕ := (Fintype.card M.U + Fintype.card M.Q) * (n + 1) + (n + (n + 1).choose 2 + Fintype.card M.V * (n + 2).choose 2)

structure ParallelSolutionData (n : ℕ) (B : Type) where
  t : Fin n → B
  x : 𝔾 p → Mat n B
  j : M.V → Mat n B
  c : M.V → 𝔾 p → Mat n B
  η : M.Q → Fin (n + 1) → B

variable {M} (Y : ParallelSolutionData M n B)

@[simps] def ParallelSolutionData.map (f : B → B') : ParallelSolutionData M n B' := ⟨f ∘ Y.t, fun g => (Y.x g).map f, fun i => (Y.j i).map f, fun i g => (Y.c i g).map f, fun i => f ∘ Y.η i⟩

variable [CommRing B] [IsLocalRing B]

structure IsSl (T : Set (Place p)) (s : (ℕ → GQ) → 𝔾 p) : Prop extends IsPr D.k T Y.t Y.x where
  t_mem : ∀ j, Y.t j ∈ maximalIdeal B
  j_near : ∀ i, Near (Y.j i)
  η_mem : ∀ i a, Y.η i a ∈ maximalIdeal B
  loc : ∀ i, IsTri ((M.w i).D ⊓ D.k) Y.t (Y.c i)
  frame : ∀ i, ∀ g ∈ (M.w i).D ⊓ D.k, triangularAlgebraMul Y.t (Y.x g) (Y.j i) = triangularAlgebraMul Y.t (Y.j i) (Y.c i g)
  chart : ∀ i, Y.x (s (M.τ i)) = 1 + orderPolyShift Y.t (Y.η i) (Y.x (s (M.φ i)))

abbrev ParallelSolutionData.AtLim : Prop := IsSl Y S.set (ofSeq p)
abbrev ParallelSolutionData.AtStage (m : ℕ) : Prop := IsSl Y (M.lev m).set fun s => ofAbsGaloisRat p (s m)

def ParallelSolutionData.wt [Algebra ℤ_[p] B] (u : M.U) (i : Fin (n + 1)) : B :=
  Y.c u.1 (M.u u.1 u.2) i i * algebraMap ℤ_[p] B ↑(ArtinSoluble.eps p (M.u u.1 u.2) ^ (2 * i.1 - n : ℤ))

structure Frames (Z : Rep p n B) : Prop where
  t : Z.t = Y.t
  x : Z.x = Y.x
  up : ∀ i, ∀ g ∈ D.k, ∃ b ∈ tri n B true, Z.j (g • M.w i) = triangularAlgebraMul Y.t (triangularAlgebraMul Y.t (Y.x g) (Y.j i)) b
  down : ∀ i, ∀ g ∈ D.k, triangularAlgebraMul Y.t (Z.j (complexConjugation p • g • M.w i))ᵀ (triangularAlgebraMul Y.t (Y.x g) (Y.j i)) ∈ tri n B true

def ParallelSolutionData.Spans : Prop := ∀ 𝔞 : Ideal B, (p : B) ∈ 𝔞 → (∀ j, Y.t j ∈ 𝔞) → (∀ g ∈ D.k, ∀ i k, (Y.x g - 1) i k ∈ 𝔞) → (∀ v i k, (Y.j v - 1) i k ∈ 𝔞) →
  (∀ v i, Y.η v i ∈ 𝔞) → maximalIdeal B ≤ 𝔞

def ParallelSolutionData.Integral : Prop := ∃ (σ : Type) (_ : Finite σ) (y : σ → B), (∀ I : Ideal B, (∀ v i, Y.η v i ∈ I) → ∀ a, y a ∈ I) ∧
  ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] (f : Λ →+* B) [IsLocalHom f], (∀ a, y a ∈ f.range) →
  (∀ v a i, Y.c v (M.u v a) i i ∈ f.range) → ∀ g ∈ D.k, ∀ i, f.IsIntegralElem ((toMat Y.t (Y.x g)).charpoly.coeff i)

structure IsSum (𝔵 : Ideal B) : Prop where
  t : ∀ j, Y.t j ∉ 𝔵
  x : ∀ g ∈ D.k, Pairwise fun i k => Y.x g i k ∈ 𝔵
  j : ∀ v, Pairwise fun i k => Y.j v i k ∈ 𝔵
  symm : ∃ g ∈ D.k, (Y.x g)ᵀ = Y.x g ∧ Pairwise fun i k => Y.x g i i - Y.x g k k ∉ 𝔵
  wild : ∀ v, ∃ g ∈ (M.w v).D ⊓ D.k, Pairwise fun i k => Y.x g i i - Y.c v g k k ∉ 𝔵
  dim : ringKrullDim (B ⧸ 𝔵) ≤ 1
  wt : ∃ v a i, Y.c v (M.u v a) i i - 1 ∉ 𝔵 ∧ ∀ v' a' i' (e : ℕ), ∃ m : ℕ, Y.c v' (M.u v' a') i' i' - Y.c v (M.u v a) i i ^ m ∈ 𝔵 ⊔ maximalIdeal B ^ e
  tame : ∃ 𝔯 ≤ 𝔵, 𝔯.IsPrime ∧ (p : B) ∈ 𝔯 ∧ ∀ v, ∃ 𝔮, (𝔮 = 𝔯 ∨ 𝔮 = 𝔵) ∧ (∀ i, Y.η v i ∈ 𝔮) ∧ Sep Y.t (Y.x (ofSeq p (M.φ v))) 𝔮

variable (D) in
def Stout {O : Type} [CommRing O] [IsCNL O] [Algebra ℤ_[p] O] (z : Rep p n O) : Prop := ∃ (s : Finset D.K.G) (e : ℕ), ∀ (Z : Rep p n O) (T a),
  IsRep D.E D.K.G T Z → Z.t = z.t → IsAlg D.E D.K.G a Z → (∀ g ∈ s, ∃ h ∈ D.K.G, Cong e (Z.x h) (z.x g)) →
  ∀ L : LimitField p, ∃ c : ℕ, ∀ y : Mat n O, (p : O) ^ c • y ∈ Submodule.span O (Z.x '' (D.K.G ⊓ L.toSubgroup ⊓ epsKer p : Subgroup _))

end ArtinAllFields.EF.MC.ParallelDensity

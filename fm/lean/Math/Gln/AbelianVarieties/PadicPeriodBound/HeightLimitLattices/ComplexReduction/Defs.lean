import Gln.AbcConjecture.Foundations.Places.Torsion
import Gln.AbcConjecture.Foundations.Places.Degree
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit

open Filter Topology Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations

section Forms
variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Form (ι : Type) := QuadraticForm ℝ (ι → ℝ)
def euc (ι : Type) [Fintype ι] : Form ι := ∑ i, QuadraticMap.proj i i
def pull (a : Matrix κ ι ℝ) (Q : Form κ) : Form ι := Q.comp a.mulVecLin
def normSqForm (a : Matrix κ ι ℝ) : Form ι := pull a (euc κ)
def re (g : Matrix κ ι ℚ) : Matrix κ ι ℝ := g.map (fun q => (q : ℝ))
def orthogonalSumForm (Q : Form ι) (Q' : Form κ) : Form (ι ⊕ κ) :=
  Q.comp (LinearMap.funLeft ℝ ℝ Sum.inl) + Q'.comp (LinearMap.funLeft ℝ ℝ Sum.inr)
def mu (m : ℕ) : ℝ := m * Real.log (2 * m + 2)
def er (h : ℝ) (m : ℕ) : ℝ := h * m + mu m
def Bd (h : ℝ) (t : Matrix κ ι ℝ) : Prop := ∀ v, euc κ (t *ᵥ v) ≤ Real.exp (2 * h) * euc ι v
end Forms

section Height
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]
def tauQ (g : Matrix κ ι ℚ) (S : A.M.Sub ι) : ℝ :=
  A.tau g.num S - FiniteLengthSystem.lg (S.map g : A.M.Sub κ) * Real.log g.den
abbrev kerQ (g : Matrix κ ι ℚ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ PP.Sub.comap g ⊥
def HeightForForm (dg : Degree A) (S : A.M.Sub ι) (Q : Form ι) : ℝ :=
  sSup {h | ∃ g : Matrix ι ι ℚ, Function.Injective g.mulVec ∧ (∀ x, euc ι (re g *ᵥ x) ≤ Q x) ∧
    h = tauQ g S - dg.deg (S.map g : A.M.Sub ι)}
end Height

structure Obj (A : Arith) (κ : Type) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  Q : Form ι
  a : Matrix κ ι ℝ
attribute [instance] Obj.fin

namespace Obj
variable {A : Arith} {κ κ' : Type} [Fintype κ] [Fintype κ']
def n (X : Obj A κ) : ℕ := Fintype.card X.ι
structure IsAdmissibleObject (X : Obj A κ) : Prop where
  word : A.Word X.S
  pos : X.Q.PosDef
  le : ∀ x, euc κ (X.a *ᵥ x) ≤ X.Q x
def len (dg : Degree A) (r : ℝ) (X : Obj A κ) : ℝ :=
  HeightForForm dg X.S (X.Q + Real.exp (2 * r) • normSqForm X.a) - HeightForForm dg X.S X.Q
def add (X Y : Obj A κ) : Obj A κ :=
  { ι := X.ι ⊕ Y.ι, S := X.S.oplus Y.S, Q := (2 : ℝ) • orthogonalSumForm X.Q Y.Q, a := fromCols X.a Y.a }
def meet (r : ℝ) (X Y : Obj A κ) : Obj A κ :=
  { ι := X.ι ⊕ Y.ι, S := X.S.oplus Y.S,
    Q := orthogonalSumForm X.Q Y.Q + Real.exp (2 * r) • normSqForm (fromCols X.a (-Y.a)), a := fromCols X.a 0 }
open Classical in
def plain (S : A.M.Sub κ) : Obj A κ := { ι := κ, S := S, Q := euc κ, a := 1 }
def top (A : Arith) (κ : Type) [Fintype κ] : Obj A κ := plain ⊤
def bot (A : Arith) (κ : Type) : Obj A κ := { ι := Empty, S := ⊥, Q := 0, a := 0 }
def map (t : Matrix κ' κ ℝ) (X : Obj A κ) : Obj A κ' :=
  { ι := X.ι, S := X.S, Q := X.Q + normSqForm (t * X.a), a := t * X.a }
open Classical in
def comap (r : ℝ) (t : Matrix κ' κ ℝ) (Y : Obj A κ') : Obj A κ :=
  { ι := Y.ι ⊕ κ, S := Y.S.oplus ⊤,
    Q := orthogonalSumForm Y.Q (euc κ) + Real.exp (2 * r) • normSqForm (fromCols Y.a (-t)), a := fromCols 0 1 }
def on (X : Obj A κ) (S : A.M.Sub X.ι) : Obj A κ := { ι := X.ι, S := S, Q := X.Q, a := X.a }
def ren (g : GG Name) (X : Obj A κ) : Obj A κ := X.on ((A.act.hom g).app X.ι X.S)
def Near (r h : ℝ) (X Y : Obj A κ) (φ : Matrix Y.ι X.ι ℚ) (x : X.ι → ℝ) : Prop :=
  Y.Q (re φ *ᵥ x) ≤ Real.exp (2 * h) * X.Q x ∧
    Real.exp (2 * r) * euc κ (X.a *ᵥ x - Y.a *ᵥ (re φ *ᵥ x)) ≤ Real.exp (2 * h) * X.Q x
def Mor (r h : ℝ) (X Y : Obj A κ) : Prop :=
  ∃ φ : Matrix Y.ι X.ι ℚ, X.S.map φ ≤ Y.S ∧ ∀ x, Near r h X Y φ x
def MorOn (r h : ℝ) (X Y : Obj A κ) {ρ : Type} [Fintype ρ] (b : Matrix ρ X.ι ℝ) : Prop :=
  ∃ φ : Matrix Y.ι X.ι ℚ, X.S.map φ ≤ Y.S ∧ ∀ x, b *ᵥ x = 0 → Near r h X Y φ x
end Obj

structure Scale where
  U : Ultrafilter ℕ
  le : (U : Filter ℕ) ≤ atTop
  r : ℕ → ℝ
  et : ℕ → ℝ
  w : ℕ → ℝ
  r_ge : ∀ j, 1 ≤ r j
  et_ge : ∀ j, 1 ≤ et j
  w_ge : ∀ j, 1 ≤ w j
  small : Tendsto (fun j => (et j + Real.log (2 * w j + 2)) / r j) U (𝓝 0)

namespace Scale
variable (s : Scale) {A : Arith}
structure Amb (s : Scale) : Type 1 where
  k : ℕ → Type
  [fin : ∀ j, Fintype (k j)]
  bdd : ∃ C : ℝ, ∀ᶠ j in (s.U : Filter ℕ), (Fintype.card (k j) : ℝ) ≤ C * s.w j
attribute [instance] Amb.fin
def NormalizedTendsto (f : ℕ → ℝ) (c : ℝ) : Prop := Tendsto (fun j => f j / (s.r j * s.w j)) s.U (𝓝 c)
variable {s} {k k' : s.Amb}
abbrev Seq (A : Arith) (k : s.Amb) := ∀ j, Obj A (k.k j)
abbrev AmbientOperator (k' k : s.Amb) := ∀ j, Matrix (k'.k j) (k.k j) ℝ
def Adm (X : Seq A k) : Prop :=
  (∀ᶠ j in (s.U : Filter ℕ), (X j).IsAdmissibleObject) ∧ s.NormalizedTendsto (fun j => er (s.et j) (X j).n) 0
def Mor (X Y : Seq A k) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (s.U : Filter ℕ), Obj.Mor (s.r j) (C * s.et j) (X j) (Y j)
def Tame (t : AmbientOperator k' k) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (s.U : Filter ℕ), Bd (C * s.et j) (t j)
def Close (t t' : AmbientOperator k' k) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in (s.U : Filter ℕ), Bd (C * s.et j - s.r j) (t j - t' j)
end Scale

open Scale in
structure Lim {A : Arith} (dg : Degree A) {s : Scale} (k : s.Amb) where
  W : Type 1
  [rk : RkLat W]
  cls : Seq A k → W
  rep : W → Seq A k
  rep_adm : ∀ x, Adm (rep x)
  cls_rep : ∀ x, cls (rep x) = x
  val_cls : ∀ X, Adm X → s.NormalizedTendsto (fun j => (X j).len dg (s.r j)) (val (cls X))
  le_of_mor : ∀ X Y, Adm X → Adm Y → Mor X Y → cls X ≤ cls Y
  cls_add : ∀ X Y, Adm X → Adm Y → cls (fun j => (X j).add (Y j)) = cls X ⊔ cls Y
  cls_meet : ∀ X Y, Adm X → Adm Y → cls (fun j => (X j).meet (s.r j) (Y j)) = cls X ⊓ cls Y
  cls_top : cls (fun j => Obj.top A (k.k j)) = ⊤
  cls_bot : cls (fun j => Obj.bot A (k.k j)) = ⊥
attribute [instance] Lim.rk

namespace Lim
open Scale
variable {A : Arith} {dg : Degree A} {s : Scale} {k k' : s.Amb}
def map (Λ : Lim dg k) (Λ' : Lim dg k') (t : AmbientOperator k' k) (x : Λ.W) : Λ'.W :=
  Λ'.cls fun j => (Λ.rep x j).map (t j)
def comap (Λ : Lim dg k) (Λ' : Lim dg k') (t : AmbientOperator k' k) (y : Λ'.W) : Λ.W :=
  Λ.cls fun j => (Λ'.rep y j).comap (s.r j) (t j)
def relabelLimit (Λ : Lim dg k) (g : ℕ → GG Name) (x : Λ.W) : Λ.W := Λ.cls fun j => (Λ.rep x j).ren (g j)
end Lim

section Field
open NumberField
variable {A : Arith} (L : Type) [Field L] [NumberField L] {G G' P : Type} [Fintype G] [Fintype G'] [Fintype P]
abbrev B : Type := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
variable {L}
def ratM (θ : Matrix G' G L) : Matrix (G' × B L) (G × B L) ℚ :=
  fun p q => (integralBasis L).repr (θ p.1 q.1 * integralBasis L q.2) p.2
def realOrImaginaryPart (e : Bool) (z : ℂ) : ℝ := if e then z.im else z.re
open Classical in
def embM (σ : P → L →+* ℂ) (G : Type) : Matrix (G × (P × Bool)) (G × B L) ℝ :=
  fun p q => if p.1 = q.1 then realOrImaginaryPart p.2.2 (σ p.2.1 (integralBasis L q.2)) else 0
open Classical in
def realMatrixOfComplexFamily (t : P → Matrix G' G ℂ) : Matrix (G' × (P × Bool)) (G × (P × Bool)) ℝ :=
  fun p q => if p.2.1 = q.2.1 then realOrImaginaryPart p.2.2 (t p.2.1 p.1 q.1 * (if q.2.2 then Complex.I else 1)) else 0
def EmbeddingNormSqForm (L : Type) [Field L] [NumberField L] (G : Type) [Fintype G] : Form (G × B L) :=
  normSqForm (embM (fun σ : L →+* ℂ => σ) G)
def Places (σ : P → L →+* ℂ) : Prop :=
  (∀ p, ¬ ComplexEmbedding.IsReal (σ p)) ∧ Function.Injective fun p => InfinitePlace.mk (σ p)
open Classical in
def Stable (S : A.M.Sub (G × B L)) : Prop := ∀ α : L, S.map (ratM (diagonal fun _ : G => α)) ≤ S
def ext (L : Type) [Field L] [NumberField L] (S : A.M.Sub G) : A.M.Sub (G × B L) := PP.Sub.pi fun _ => S
def redL (σ : P → L →+* ℂ) (S : A.M.Sub (G × B L)) : Obj A (G × (P × Bool)) :=
  { ι := G × B L, S := S, Q := EmbeddingNormSqForm L G, a := embM σ G }
def fam (S : P → A.M.Sub G) : A.M.Sub (G × (P × Bool)) := PP.Sub.pi fun p => S p.1
def Small (L : Type) [Field L] [NumberField L] (η : ℝ) : Prop :=
  ∃ ω : B L → 𝓞 L, LinearIndependent ℚ (fun b => (ω b : L)) ∧ ∀ b (σ : L →+* ℂ), ‖σ (ω b)‖ ≤ Real.exp η
end Field

end HeightLimitLattices

import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}

section
variable {R : Type} [CommRing R] (d Q Z e π) (τ : Fin n ⊕ J → R)

def parameters₂ (P : Pl D J n R) : Fin n ⊕ J → R := Sum.elim P.t P.l
def ex : Fin n ⊕ J → Fin (n + 1) → Fin (n + 1) → ℕ := Sum.elim (fun j i k => if k.1 ≤ j.1 ∧ j.1 < i.1 then 1 else 0) d
def mon (i k : Fin (n + 1)) : R := ∏ q with q ∈ Q, τ q ^ ex d q i k
def figureMatrix (y : Mat n R) : Mat k R := .of fun i j => mon d Qᶜ τ (e i) (e j) * y (e i) (e j)
def figureParam (j : Fin k) : R := mon d Q τ (e j.castSucc) (e j.succ) * mon d Q τ (e j.succ) (e j.castSucc)

def dat (P : Pl D J n R) : Dat D.K k R :=
  ⟨⟨P.w, fun v g => P.δ v g ∘ e⟩, fun v i => (poly (P.η v) %ₘ (figureMatrix d ∅ e (parameters₂ P) (P.x (frob v.1)).y - 1).charpoly).coeff i,
    fun v i => (figureMatrix d ∅ e (parameters₂ P) (P.x (frob v.1)).y - 1).charpoly.coeff i⟩
def figureAux (P : Pl D J n R) : Pl D Empty k R := P.push (figureMatrix d Q e (parameters₂ P)) e (figureParam d Q e (parameters₂ P)) Empty.elim (dat d e P).η
variable (O D) in
def figureAlgHom : PlainUniversalRingEmpty O D k →ₐ[O] PlainUniversalRing O D J n := (figureAux d Q e (uP O D J n)).hom O
variable (O D) in
def hk : 𝕋 O D.K k →ₐ[O] PlainUniversalRing O D J n := (dat d e (uP O D J n)).hom O

structure IsFigure : Prop where
  ok : d.Ok
  inj : Injective e
  add : ∀ q ∈ Q, ∀ i m j, i ≤ m → m ≤ j → ex d q (e i) (e m) + ex d q (e m) (e j) = ex d q (e i) (e j)
  pos : ∀ j : Fin k, ∃ q ∈ Q, 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)
  cut : Surjective e ∨ ∃ q ∈ Z, (∀ i j, ex d q (e i) (e j) = 0) ∧
    ((∀ i, ∀ m ∉ Set.range e, 0 < ex d q (e i) m) ∨ ∀ i, ∀ m ∉ Set.range e, 0 < ex d q m (e i))
  unit : ∀ q ∈ Z, q ∉ Q → ∀ i j, ex d q (e i) (e j) = 0
def Symm : Prop := ∀ q ∉ Q, ∀ i j, ex d q i j = ex d q j i

structure Flagged (P : Loc D.K n R) : Prop where
  w : P.w = 0
  tri : ∀ (v : WildPrime D.K) (g i k), Out (up v.1) i k → (P.c v g).y (π i) (π k) = 0
  chr : ∀ v g i, (P.c v g).y i i = P.δ v g i
variable (O S) in
def fl : Ideal (PlainUniversalRing O D J n) := plainSolutionIdeal O d D.K.G S ⊔ .span (parameters₂ (uP O D J n) '' Z) ⊔ .span {(uP O D J n).w} ⊔
  (⨆ (v : WildPrime D.K) (g) (i) (k) (_ : Out (up v.1) i k), .span {((uP O D J n).c v g).y (π i) (π k)}) ⊔
  ⨆ (v) (g) (i), .span {((uP O D J n).c v g).y i i - (uP O D J n).δ v g i}
variable {d Z π} in
theorem fl_le_ker_iff [Algebra O R] (f : PlainUniversalRing O D J n →ₐ[O] R) : fl O S d Z π ≤ RingHom.ker f ↔
    plainSolutionIdeal O d D.K.G S ≤ RingHom.ker f ∧ (∀ q ∈ Z, f (parameters₂ (uP O D J n) q) = 0) ∧ Flagged π ((uP O D J n).map f).toLoc := by
  simp only [fl, sup_le_iff, iSup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [Ideal.span_le, Set.image_subset_iff]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, t⟩, h⟩ => ⟨a, b, c, t, h⟩, fun ⟨a, b, c, t, h⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, t⟩, h⟩⟩
def edges (Z : Set ℕ) : Set (Fin k ⊕ Empty) := Sum.inl '' {j | j.1 ∈ Z}

def SplitAt (P : Loc D.K n R) : Prop := ∀ v g i, ∀ m ∉ Set.range e, (P.c v g).y (e i) m = 0 ∧ (P.c v g).y m (e i) = 0
structure IsTwist (P P' : Pl D J n R) : Prop where
  t : P.t = P'.t
  x : ∀ g, ∃ a : R, (P.x g).y = a • (P'.x g).y
  j : ∀ v, ∃ a : R, (P.j v).y = a • (P'.j v).y
def Spread [IsDomain R] (F : Polynomial R) : Prop := F.Splits ∧ ∀ k > 0, (F.roots.map (· ^ k)).Nodup
end

variable (S d) in
structure Good (𝔭 : Ideal (PlainUniversalRing O D J n)) : Prop where
  prime : 𝔭.IsPrime
  mem : plainSolutionIdeal O d D.K.G S ≤ 𝔭
  char : (p : PlainUniversalRing O D J n) ∉ 𝔭
  spans : SpansAt (fun g : D.Γ => (uP O D J n).r g) ⊤ 𝔭
  sep : ∀ v ∈ S.primes, ¬ Wild v → ((atP 𝔭).charpoly d (frob v)).Separable
  free : (atP 𝔭).Free d D.K.G (PlainUniversalRing O D J n ⧸ 𝔭) S .univ
  avoids : (uP O D J n).Avoids O 1 𝔭

variable (n J) in
def rootOf (r : Roots O A) : Ideal (PlainUniversalRing O D J n) := (r.root 0 n).comap (Pl.hom O ⟨(uP O D Unit n).toSol, 0, (uP O D Unit n).r⟩)
variable (d) in
structure IsOrigin (r : Roots O A) (a : J) (ω : Ideal (PlainUniversalRing O D J n)) : Prop where
  ok : d.Ok
  disc : d a = disc n ()
  lt : n < 3 * D.N
  prime : ω.IsPrime
  char : (p : PlainUniversalRing O D J n) ∉ ω
  level : ∃ S : A.Level, conditionSolutionIdeal O d D.F (.diag { zero := .univ }) S.1 ≤ ω
  avoids : (uP O D J n).Avoids O 1 ω
  l : ∀ a, (uP O D J n).l a ∈ ω
  le : ω ≤ rootOf n J r

section
variable (d) {R : ArtinLocalAlgebra E.κ} (x x' : Tay E (PlainUniversalRing O D J n) R)

variable (S) in
structure At (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (x : Tay E (PlainUniversalRing O D J n) R) : Prop where
  pt : x.pt = z
  mem : fl O S d ∅ 1 ≤ x.ker
  δ : ∀ v g i, x.sol.δ v g i = algebraMap _ _ (z ((uP O D J n).δ v g i))

structure Fam (ι : Type) where
  L : Loc D.K n (MvPolynomial ι E.κ)
  l : J → MvPolynomial ι E.κ
  f : MvPolynomial ι E.κ →ₐ[E.κ] R
  nil : ∀ i, IsNilpotent (f (.X i))
  loc : IsPlainLocalData d D.K.G E.Λ L l
  flag : Flagged 1 L
  map : L.map f = x.sol.toLoc
  map_l : f ∘ l = x.sol.l

def reframe {B : Type} [CommRing B] (N : WildPrime D.K → Mat n B) (P : Pl D J n B) : Pl D J n B :=
  { P with c := fun v g => ⟨P.mul d (1 - N v) (P.mul d (P.c v g).y (1 + N v)), 0⟩, j := fun v => ⟨P.mul d (P.j v).y (1 + N v), 0⟩ }

def Turns : Prop := ∃ (ι : Type) (_ : Finite ι) (F : Fam d x ι) (N : WildPrime D.K → Mat n (MvPolynomial ι E.κ)) (a : R),
  IsNilpotent a ∧ x'.pt = x.pt ∧ x'.sol = reframe d (fun v => a • (N v).map F.f) x.sol ∧ ∀ v, letI m := scaledMul d F.L.t F.l
    m (N v) (N v) = 0 ∧ ∀ g, m (N v) (m (F.L.c v g).y (N v)) = 0 ∧
      ∀ i k, Out (up v.1) i k ∨ i = k → m (N v) (F.L.c v g).y i k = m (F.L.c v g).y (N v) i k

variable (π) in
def Swaps : Prop := ∃ (ι : Type) (_ : Finite ι) (F : Fam d x ι) (N : WildPrime D.K → Mat n (MvPolynomial ι E.κ)) (a : MvPolynomial ι E.κ),
  Flagged π F.L ∧ a ≠ 0 ∧ (∀ q, Sum.elim F.L.t F.l q ≠ 0) ∧ ∀ v, letI m := scaledMul d F.L.t F.l
    m (N v) (N v) = 0 ∧ (∀ g, m (N v) (F.L.c v g).y = m (F.L.c v g).y (N v)) ∧ ∀ y ∈ tri n _ (up v.1),
      letI y' := (m (a • 1 - N v) (m y (a • 1 + N v))).submatrix π π; y' ∈ tri n _ (up v.1) ∧ ∀ i, y' i i = a ^ 2 * y i i

variable (S π) in
structure IsFn (𝔭 : Ideal (PlainUniversalRing O D J n)) (P : Polynomial (𝕋 O D.K n)) (s t : 𝕋 O D.K n) (a b : PlainUniversalRing O D J n) : Prop where
  monic : P.Monic
  ne : b ∉ 𝔭
  eq : hk O D d π t * a - hk O D d π s * b ∈ sat (fl O S d ∅ π) 𝔭
  root : ((P.map (hk O D d π).toRingHom).scaleRoots b).eval a ∈ sat (fl O S d ∅ π) 𝔭

variable (S) in
def Dom (𝔭 : Ideal (PlainUniversalRing O D J n)) (t : 𝕋 O D.K n) : Prop := ∀ (E : Scal O) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ), IsLocalHom z → z.Finite →
  fl O S d ∅ 1 ≤ RingHom.ker z → RingHom.ker z ≤ 𝔭 → (∀ q, z (parameters₂ (uP O D J n) q) ≠ 0) → ∃ (R : _) (x : Tay E _ R), x.pt = z ∧ fl O S d ∅ 1 ≤ x.ker ∧
    (∀ q, x.f (parameters₂ (uP O D J n) q) = algebraMap _ _ (z (parameters₂ (uP O D J n) q))) ∧ x.f (hk O D d (1 : Equiv.Perm (Fin (n + 1))) t) ≠ 0
end

section
variable (D)
abbrev n₃ : ℕ := 6 * D.b + 2
@[simps] def vx (a : Fin 3) (i : Fin (2 * D.b + 1)) : Fin (n₃ D + 1) := ⟨a * (2 * D.b + 1) + i, by unfold n₃; nlinarith [a.2, i.2]⟩
@[simps] def ab (i : Fin (2 * D.b + 2 * D.b + 1 + 1)) : Fin (n₃ D + 1) := ⟨i, by unfold n₃; omega⟩
@[simps] def bc (i : Fin (2 * D.b + 2 * D.b + 1 + 1)) : Fin (n₃ D + 1) := ⟨2 * D.b + 1 + i, by unfold n₃; omega⟩
@[simps] def ac (i : Fin (2 * D.b + 2 * D.b + 1 + 1)) : Fin (n₃ D + 1) := ⟨if i.1 ≤ 2 * D.b then i else 2 * D.b + 1 + i, by unfold n₃; split_ifs <;> omega⟩
def swapFirstTwoBlocks : Equiv.Perm (Fin (n₃ D + 1)) := Involutive.toPerm
  (fun i => ⟨if i.1 ≤ 2 * D.b then 2 * D.b + 1 + i else if i.1 ≤ 4 * D.b + 1 then i - (2 * D.b + 1) else i, by have := i.2; unfold n₃ at *; split_ifs <;> omega⟩)
  fun i => Fin.ext (by dsimp only; split_ifs <;> omega)
theorem swapFirstTwoBlocks_val (i) : (swapFirstTwoBlocks D i).1 = if i.1 ≤ 2 * D.b then 2 * D.b + 1 + i else if i.1 ≤ 4 * D.b + 1 then i - (2 * D.b + 1) else i := rfl

def d₃ : Exp (Fin 3) (n₃ D) := ![disc _ (), fun i k => if (swapFirstTwoBlocks D i).1 ≤ 2 * D.b ∧ 2 * D.b < (swapFirstTwoBlocks D k).1 then 1 else 0, fun i k => Nat.dist (swapFirstTwoBlocks D i) (swapFirstTwoBlocks D k)]
def sIx : Fin 3 → Fin (n₃ D) ⊕ Fin 3 := ![.inl ⟨2 * D.b, by unfold n₃; omega⟩, .inr 1, .inl ⟨4 * D.b + 1, by unfold n₃; omega⟩]
def Q₂ : Set (Fin (n₃ D) ⊕ Fin 3) := {q | q ≠ .inr 0 ∧ q ≠ .inr 2}
variable (O)
abbrev U₃ : Type := PlainUniversalRing O D (Fin 3) (n₃ D)
abbrev u₃ := uP O D (Fin 3) (n₃ D)
abbrev leg (e : Fin (k + 1) → Fin (n₃ D + 1)) : PlainUniversalRingEmpty O D k →ₐ[O] U₃ O D := figureAlgHom O D (d₃ D) (Q₂ D) e
end

structure Shape {Λ : Type} [CommRing Λ] [Algebra O Λ] (μ : WildPrime D.K → ℤ) (z : U₃ O D →ₐ[O] Λ) : Prop where
  loc : IsLocalHom z
  flag : Flagged 1 ((u₃ O D).map z).toLoc
  parameterEqZeroIff : ∀ q, z (parameters₂ (u₃ O D) q) = 0 ↔ q ∈ Set.range (sIx D)
  c : ∀ v g a b i k, z (((u₃ O D).c v g).y (vx D a i) (vx D b k)) =
    if a = b then epow O g.1 (if a = 2 then μ v else 0) * z (((u₃ O D).c v g).y (vx D 0 i) (vx D 0 k)) else 0

variable (S) in
structure IsRatio (z : U₃ O D →ₐ[O] E.Λ) (G : ∀ R, Tay E (U₃ O D) R → R) (G₂ : ∀ R, Tay E (PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1)) R → R) : Prop where
  nat : ∀ {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (x), At S (d₃ D) z x → G R' (x.map f) = f (G R x)
  nat₂ : ∀ {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (x), At S 0 (z.comp (leg O D (ab D))) x → G₂ R' (x.map f) = f (G₂ R x)
  a : ∀ {R} (x), At S (d₃ D) z x → parameters₂ x.sol (sIx D 0) = 0 → G R x = 0
  b : ∀ {R} (x), At S (d₃ D) z x → parameters₂ x.sol (sIx D 1) = 0 → Swaps (d₃ D) (swapFirstTwoBlocks D) x → G R x = 0
  c : ∀ {R} (x), At S (d₃ D) z x → parameters₂ x.sol (sIx D 2) = 0 → G R x = G₂ R (x.comp (leg O D (ab D)))
  turn : ∀ {R} (x x'), At S (d₃ D) z x → At S (d₃ D) z x' → Turns (d₃ D) x x' → G R x' = G R x

end ArtinAllFields.EF.LocalAtP.TripodSolutions

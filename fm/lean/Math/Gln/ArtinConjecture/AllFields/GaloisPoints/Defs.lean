import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' : Type}

@[ext] structure GPt (F : Fld E) (n : ℕ) (R : Type) where
  t : Fin n → R
  x : F.G → El n R
  k : F.Prime → Mat n R
  η : F.Prime → Fin (n + 1) → R

inductive Coord (F : Fld E) (n : ℕ) : Type
  | t (j : Fin n) | y (g : F.G) (i k : Fin (n + 1)) | e (g : F.G) (j : Fin n)
  | k (v : F.Prime) (i k : Fin (n + 1)) | η (v : F.Prime) (i : Fin (n + 1))

namespace GPt
variable (P : GPt F n R)
@[simps] def map (f : R → R') : GPt F n R' := ⟨f ∘ P.t, fun g => (P.x g).map f, fun v => (P.k v).map f, fun v => f ∘ P.η v⟩
def coord : Coord F n → R
  | .t j => P.t j | .y g i k => (P.x g).y i k | .e g j => (P.x g).e j | .k v i k => P.k v i k | .η v i => P.η v i
def ofCoord (c : Coord F n → R) : GPt F n R :=
  ⟨fun j => c (.t j), fun g => ⟨.of fun i k => c (.y g i k), fun j => c (.e g j)⟩, fun v => .of fun i k => c (.k v i k),
    fun v i => c (.η v i)⟩
@[simp] theorem ofCoord_coord : ofCoord P.coord = P := rfl
@[simp] theorem coord_ofCoord (c : Coord F n → R) : (ofCoord c).coord = c := funext fun a => by cases a <;> rfl
@[simp] theorem coord_map (f : R → R') (c) : (P.map f).coord c = f (P.coord c) := by cases c <;> rfl

variable [CommRing R] [CommRing R']
def mat (g : F.G) : Mat n R := toMat P.t (P.x g).y
def loc (v : F.Prime) (g : F.G) : El n R := unipotentConj P.t (P.k v) (P.x g)
def δ (v : F.Prime) (i : Fin (n + 1)) (g : F.G) : R := (P.loc v g).y i i
def χ (i : Fin (n + 1)) (g : F.G) : R := (P.x g).y i i
@[simp] theorem mat_map (f : R →+* R') (g) : (P.map f).mat g = (P.mat g).map f := (map_toMat ..).symm
@[simp] theorem loc_map (f : R →+* R') (v g) : (P.map f).loc v g = (P.loc v g).map f := (map_uconj ..).symm
@[simp] theorem δ_map (f : R →+* R') (v i g) : (P.map f).δ v i g = f (P.δ v i g) := by simp [δ]
@[simp] theorem χ_map (f : R →+* R') (i g) : (P.map f).χ i g = f (P.χ i g) := rfl

def trivialityIdeal (g : F.G) : Ideal R := Ideal.span {r | ∃ i k, ((P.x g).y - 1) i k = r}
def ηIdeal (w : F.Prime) : Ideal R := Ideal.span (Set.range (P.η w))
end GPt

structure Root (F : Fld E) (n : ℕ) where
  v : F.Prime
  wild : Wild v
  j : Fin n
def Root.i (α : Root F n) : Fin (n + 1) := if up α.v then α.j.castSucc else α.j.succ
def Root.k (α : Root F n) : Fin (n + 1) := if up α.v then α.j.succ else α.j.castSucc

variable [CommRing R]

def GPt.rootIdeal (P : GPt F n R) (α : Root F n) : Ideal R :=
  Ideal.span ((fun g => P.δ α.v α.i g - P.δ α.v α.k g) '' Dec α.v ∪ (fun g => (P.loc α.v g).y α.i α.k) '' Tors α.v)

structure Frame (F : Fld E) where
  A : Set (Place p)
  ψ : F.G → ZMod p
  level : ∃ S : F.Lev, ψ ∈ S.homs (ZMod p)

@[simps] def Frame.std (F : Fld E) (A : Set (Place p)) : Frame F := ⟨A, 0, wildLev F, zero_mem _⟩

variable (b : Frame F) (S : F.Lev)

def Frame.deg (w : F.Prime) : ℕ := if b.ψ (tau w) = 0 ∧ b.ψ (frob w) ≠ 0 then p else 1
@[simp] theorem Frame.deg_std (A w) : (Frame.std F A).deg w = 1 := by simp [Frame.deg]

open Classical in
variable (n R) in
def Frame.o : GPt F n R := ⟨0, 1, fun v => .of fun i k =>
  if i = k ∨ Wild v ∧ v.place ∉ b.A ∧ Out (up v) i k ∧ (i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) then 1 else 0, 0⟩

variable (A : Type) [CommRing A] [Algebra A R] (P : GPt F n R)

structure IsFlagged : Prop where
  one : P.x 1 = 1
  mul : ∀ g h, P.x (g * h) = groupLaw₂ P.t (P.x g) (P.x h)
  cont_y : ∀ i k, IsCont A fun g => (P.x g).y i k
  cont_e : ∀ j, IsCont A fun g => (P.x g).e j
  unr : ∀ g ∈ inertiaOff F.G S.set, P.x g = 1
  uni : ∀ v, IsUni (!up v) (P.k v)
  k_tame : ∀ v, ¬ Wild v → P.k v = 1
  tri : ∀ v, Wild v → ∀ g ∈ Dec v, (P.loc v g).y ∈ tri n R (up v)
  tors : ∀ v, Wild v → ∀ g ∈ Tors v, (∀ i, P.δ v i g = 1) ∧ (P.loc v g).e = 0

structure IsPt : Prop extends IsFlagged S A P where
  chart : ∀ w, Deep w → (P.x (tau w)).y = 1 + orderPolyShift P.t (P.η w) (P.x (frob w ^ b.deg w)).y
  η_zero : ∀ w, ¬ (Deep w ∧ w.place ∈ S) → P.η w = 0

structure IsNilPt : Prop extends IsPt b S ℤ P where
  nil_p : IsNilpotent (p : R)
  nil : ∀ c, IsNilpotent (P.coord c - (b.o n R).coord c)

structure IsLocPt : Prop extends IsPt b S R P where
  p_mem : (p : R) ∈ nonunits R
  mem : ∀ c, P.coord c - (b.o n R).coord c ∈ nonunits R

variable {b S A P} in
theorem IsPt.mono (h : IsPt b S A P) {T : F.Lev} (l : S ≤ T) : IsPt b T A P :=
  { h with
    unr := fun g ⟨w, a, c⟩ => h.unr g ⟨w, fun e => a (l e), c⟩
    η_zero := fun w a => h.η_zero w fun e => a ⟨e.1, l e.2⟩ }

namespace Build
variable (p) {B : Type} [CommRing B] [Algebra ℤ_[p] B]
def pro (𝒥 : Set (Ideal B)) : Subalgebra ℤ_[p] (∀ J : 𝒥, B ⧸ J.1) where
  carrier := {y | ∀ s : Finset (Ideal B), ∃ f : B, ∀ J : 𝒥, J.1 ∈ s → y J = Ideal.Quotient.mk _ f}
  mul_mem' a b s := let ⟨f, hf⟩ := a s; let ⟨g, hg⟩ := b s; ⟨f * g, fun J h => by simp [hf J h, hg J h]⟩
  add_mem' a b s := let ⟨f, hf⟩ := a s; let ⟨g, hg⟩ := b s; ⟨f + g, fun J h => by simp [hf J h, hg J h]⟩
  algebraMap_mem' r _ := ⟨algebraMap _ _ r, fun _ _ => rfl⟩
def toPro (𝒥 : Set (Ideal B)) : B →+* pro p 𝒥 :=
  ⟨⟨⟨fun f => ⟨fun _ => Ideal.Quotient.mk _ f, fun _ => ⟨f, fun _ _ => rfl⟩⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
def proMap {𝒥 𝒥' : Set (Ideal B)} (h : 𝒥 ⊆ 𝒥') : pro p 𝒥' →+* pro p 𝒥 :=
  ⟨⟨⟨fun y => ⟨fun J => y.1 ⟨J, h J.2⟩, fun s => (y.2 s).imp fun _ H J => H ⟨J, h J.2⟩⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
variable {p} (n)
def ideals : Set (Ideal (MvPolynomial (Coord F n) ℤ_[p])) :=
  {J | Finite (MvPolynomial (Coord F n) ℤ_[p] ⧸ J) ∧ IsNilPt b S (.ofCoord fun c => Ideal.Quotient.mk J (.X c))}
end Build

variable (n)

def Y : Type := Build.pro p (Build.ideals n b S)
instance : CommRing (Y n b S) := inferInstanceAs (CommRing (Build.pro p _))
instance : Algebra ℤ_[p] (Y n b S) := inferInstanceAs (Algebra ℤ_[p] (Build.pro p _))
def upt : GPt F n (Y n b S) := .ofCoord fun c => Build.toPro p (Build.ideals n b S) (.X c)
def expectedDimension : ℕ := (2 * n + 1) * (F.d + tamePrimeCount S.primes) + (n + 1) ^ 2 + n

variable {S} {T U : F.Lev}
def lower (h : S ≤ T) : Y n b T →+* Y n b S :=
  Build.proMap p (𝒥 := Build.ideals n b S) (𝒥' := Build.ideals n b T) fun _ H => ⟨H.1, H.2.1.mono h, H.2.2, H.2.3⟩
@[simp] theorem universalPoint_map_lower (h : S ≤ T) : (upt n b T).map (lower n b h) = upt n b S := rfl
@[simp] theorem lower_t (h : S ≤ T) (j) : lower n b h ((upt n b T).t j) = (upt n b S).t j := rfl
@[simp] theorem lower_comp (h : S ≤ T) (h' : T ≤ U) : (lower n b h).comp (lower n b h') = lower n b (h.trans h') := rfl
@[simp] theorem lower_refl : lower n b (le_refl S) = .id _ := rfl
@[simp] theorem lower_algebraMap (h : S ≤ T) (r : ℤ_[p]) : lower n b h (algebraMap _ _ r) = algebraMap _ _ r := rfl

attribute [irreducible] Y upt lower

end ArtinAllFields.Gal

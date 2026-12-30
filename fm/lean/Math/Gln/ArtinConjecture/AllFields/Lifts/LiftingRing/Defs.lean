import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble Gal Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R R' : Type} [CommRing R]

def Δ (v : F.Prime) : ℕ := Nat.card (CommGroup.torsion v.H) / F.q
def sigma (v : F.Prime) : F.G := tau v ^ Δ v

variable (F) in
structure Base where
  A : Set (Place p)
  stable : IsStable F.G A
  lev : F.Lev
  ram : Finset F.Prime
  ram_le : ram ⊆ lev.primes
  shallow : ∀ v ∈ ram, ¬ Wild v ∧ ¬ Deep v
  loose : Finset F.Prime
  loose_le : loose ⊆ lev.primes
  null : Finset F.Prime := ∅
  null_le : null ⊆ ram := by simp
  r : F.Prime → F.G → ℕ := 0
  r_mul : ∀ w ∈ null, ∀ g h, r w (g * h) = (r w g + r w h) % Δ w := by simp
  r_cont : ∀ w ∈ null, IsLocallyConstant (r w) := by simp
  r_unr : ∀ w ∈ null, ∀ g ∈ inertiaOff F.G lev.set, r w g = 0 := by simp
  r_self : ∀ w ∈ null, r w (tau w) = 1 ∧ r w (frob w) = 0 := by simp
  r_other : ∀ w ∈ null, ∀ v ≠ w, ∀ g ∈ Dec v, v ∈ ram ∨ g ∈ Tors v → r w g = 0 := by simp

namespace Base
variable (b : Base F) (S : F.Lev)
def Ram (v : F.Prime) : Prop := v.place ∈ S ∧ (Wild v ∨ Deep v ∨ v ∈ b.ram)
def Chart (v : F.Prime) : Prop := Deep v ∧ v ∉ b.loose
abbrev frame : Frame F := .std F b.A
def carry (t : Fin n → R) (κ : F.Prime → El n R) (g h : F.G) : El n R :=
  (TriangularMonoid.of t).symm ({w ∈ b.null | Δ w ≤ b.r w g + b.r w h}.toList.map fun w => TriangularMonoid.of t (κ w)).prod
end Base

def kappa (t : Fin n → R) (x : F.G → El n R) (w : F.Prime) : El n R := groupLaw₂ t (x (tau w)) (x (tau w)⁻¹)
def dets (t : Fin n → R) (g : El n R) : Fin (n + 1) → R := Fin.cons (toMat t g.y).det (g.a t)

variable (b : Base F) (S : F.Lev) (A : Type) [CommRing A] [Algebra A R] (P : GPt F n R)

structure IsLift : Prop where
  one : P.x 1 = 1
  mul_y : ∀ g h, (P.x (g * h)).y = triangularAlgebraMul P.t (P.x g).y (P.x h).y
  mul : ∀ g h, groupLaw₂ P.t (P.x (g * h)) (b.carry P.t (kappa P.t P.x) g h) = groupLaw₂ P.t (P.x g) (P.x h)
  cont_y : ∀ i k, IsCont A fun g => (P.x g).y i k
  cont_e : ∀ j, IsCont A fun g => (P.x g).e j
  unr : ∀ g ∈ inertiaOff F.G {w | b.Ram S (F.prime w)}, P.x g = 1
  uni : ∀ v, IsUni (!up v) (P.k v)
  k_tame : ∀ v, ¬ Wild v → P.k v = 1
  tri : ∀ v, Wild v → ∀ g ∈ Dec v, (P.loc v g).y ∈ tri n R (up v)
  tors : ∀ v, Wild v → ∀ g ∈ Tors v, (∀ i, P.δ v i g = 1) ∧ (P.loc v g).e = 0
  dets : ∀ v ∈ b.ram, dets P.t (P.x (sigma v)) = 1
  chart : ∀ w, b.Chart w → (P.x (tau w)).y = 1 + orderPolyShift P.t (P.η w) (P.x (frob w)).y
  η_zero : ∀ w, ¬ (b.Chart w ∧ w.place ∈ S) → P.η w = 0

structure IsNilLift : Prop extends IsLift b S ℤ P where
  nil_p : IsNilpotent (p : R)
  nil : ∀ c, IsNilpotent (P.coord c - (b.frame.o n R).coord c)

structure IsLocLift : Prop extends IsLift b S R P where
  p_mem : (p : R) ∈ nonunits R
  mem : ∀ c, P.coord c - (b.frame.o n R).coord c ∈ nonunits R

variable {b S A P} in
theorem IsLift.mono (h : IsLift b S A P) {T : F.Lev} (l : S ≤ T) : IsLift b T A P :=
  { h with
    unr := fun g ⟨w, a, c⟩ => h.unr g ⟨w, fun e => a ⟨l e.1, e.2⟩, c⟩
    η_zero := fun w a => h.η_zero w fun e => a ⟨e.1, l e.2⟩ }

variable (n)

def ideals : Set (Ideal (MvPolynomial (Coord F n) ℤ_[p])) :=
  {J | Finite (MvPolynomial (Coord F n) ℤ_[p] ⧸ J) ∧ IsNilLift b S (.ofCoord fun c => Ideal.Quotient.mk J (.X c))}

def 𝒴 : Type := Build.pro p (ideals n b S)
instance : CommRing (𝒴 n b S) := inferInstanceAs (CommRing (Build.pro p _))
instance : Algebra ℤ_[p] (𝒴 n b S) := inferInstanceAs (Algebra ℤ_[p] (Build.pro p _))
def universalLift : GPt F n (𝒴 n b S) := .ofCoord fun c => Build.toPro p (ideals n b S) (.X c)

variable {S} {T U : F.Lev}
def low (h : S ≤ T) : 𝒴 n b T →+* 𝒴 n b S :=
  Build.proMap p (𝒥 := ideals n b S) (𝒥' := ideals n b T) fun _ H => ⟨H.1, H.2.1.mono h, H.2.2, H.2.3⟩
@[simp] theorem universalLift_map_low (h : S ≤ T) : (universalLift n b T).map (low n b h) = universalLift n b S := rfl
@[simp] theorem low_comp (h : S ≤ T) (h' : T ≤ U) : (low n b h).comp (low n b h') = low n b (h.trans h') := rfl
@[simp] theorem low_refl : low n b (le_refl S) = .id _ := rfl
@[simp] theorem low_algebraMap (h : S ≤ T) (r : ℤ_[p]) : low n b h (algebraMap _ _ r) = algebraMap _ _ r := rfl
attribute [irreducible] 𝒴 universalLift low

variable {n b}
def pt (f : 𝒴 n b S →+* R) : GPt F n R := (universalLift n b S).map f
theorem pt_comp [CommRing R'] (f : 𝒴 n b S →+* R) (g : R →+* R') : pt (g.comp f) = (pt f).map g := rfl
@[simp] theorem pt_low (f : 𝒴 n b S →+* R) (h : S ≤ T) : pt (f.comp (low n b h)) = pt f := congrArg (·.map f) (universalLift_map_low n b h)

def IsTrunc (f : 𝒴 (n + 1) b S →+* R) (f' : 𝒴 n b S →+* R) : Prop :=
  (pt f).t (.last n) = 0 ∧ f'.range ≤ f.range ∧ pt f' = (pt f).trunc b.frame

variable (b) in
structure IsTame (t : Fin n → R) (v : F.Prime) (φ : F.G) (Φ T Z : El n R) : Prop where
  y : Z.y = opow t T.y (Δ v)
  pow : v ∉ b.null → TriangularMonoid.of t Z = TriangularMonoid.of t T ^ Δ v
  dets : dets t Z = 1
  rel : ∃ a e : ℕ, TriangularMonoid.of t Z ^ p ^ a = 1 ∧ (Δ v * p ^ a : ℤ_[p]) ∣ F.ε φ - 1 - Δ v * e ∧ TriangularMonoid.of t Φ * TriangularMonoid.of t T = TriangularMonoid.of t T * TriangularMonoid.of t Z ^ e * TriangularMonoid.of t Φ

end ArtinAllFields.GaloisLifts.LiftingRing

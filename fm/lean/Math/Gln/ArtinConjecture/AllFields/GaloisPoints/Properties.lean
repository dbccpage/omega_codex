import Gln.ArtinConjecture.AllFields.GaloisPoints.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {R M k : Type} [CommRing R] [CommRing M] [Field k]

structure Ok (n : ℕ) (b : Frame F) (S : F.Lev) : Prop where
  base : F.IsBase (n + 1) b.A
  deep : S.IsDeep
  l1 : S.L1

variable (n b S) in
abbrev I0 : Ideal (Y n b S) := fibre p (upt n b S).t
variable (n b S) in
abbrev ts : Set (Y n b S) := Set.range (upt n b S).t
def Point.pt (z : Point (Y n b S)) : GPt F n z.k := (upt n b S).map z.f
abbrev Point.at (z : Point (Y n b S)) {T : F.Lev} (h : S ≤ T) : Point (Y n b T) := z.comap (lower n b h)
@[simp] theorem Point.pt_at (z : Point (Y n b S)) {T : F.Lev} (h : S ≤ T) : (z.at h).pt = z.pt :=
  congrArg (fun P => P.map z.f) (universalPoint_map_lower n b h)

def rootVec (i l : Fin (n + 1)) : Fin (n + 1) → ℤ := Pi.single i 1 - Pi.single l 1

namespace GPt
variable (P : GPt F n k) (v : F.Prime)
def Spans : Prop := Submodule.span k ((fun g => (P.x g).y) '' {g | F.ε g = 1}) = ⊤
def SpansAt : Prop := Submodule.span k ((fun g => (P.loc v g).y) '' {g | g ∈ Dec v ∧ F.ε g = 1}) = tri n k (up v)
def Rel (a : Fin (n + 1) → ℤ) : Prop := ∀ g ∈ Dec v, F.ε g = 1 → ∏ i, P.δ v i g ^ a i = 1
def Indep : Prop := ∀ a, P.Rel v a → a = 0
def OnlyRel (i l : Fin (n + 1)) : Prop := ∀ a, P.Rel v a ↔ ∃ m : ℤ, a = m • rootVec i l
def Distinct : Prop := Pairwise fun i l => ∃ g ∈ Dec v, P.δ v i g ≠ P.δ v l g
def Jordan (i : Fin (n + 1)) : Prop := ∀ s : Bool,
  ((Matrix.of fun a c => if Out s a c then 0 else (P.x (frob v)).y a c) - P.χ i (frob v) • 1 : Mat n k).rank = n
def Good (S : F.Lev) : Prop := Fresh v S ∧ Function.Injective fun i => P.χ i (frob v)
end GPt

def GPt.fib (P : GPt F n R) (f : R →+* M) (J : Finset F.Prime) : Submodule M ((R → M) × (F.Prime → Mat n M)) where
  carrier := {d | d.1 ∈ Der f (Set.range P.t) ∧ (∀ v, Wild v → d.2 v ∈ tri n M (up v)) ∧ (∀ v, ¬ Wild v → v ∉ J → d.2 v = 0) ∧
    (∀ v ∈ J, ∀ i, d.1 (P.η v i) = 0) ∧
    ∀ v, Wild v ∨ v ∈ J → ∀ g ∈ Dec v, ∀ i l, d.1 ((P.loc v g).y i l) = algebraCommutator (f ∘ P.t) (d.2 v) ((P.loc v g).y.map f) i l}
  zero_mem' := by simp [algebraCommutator]
  add_mem' := fun ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => ⟨add_mem a1 b1, fun v h => add_mem (a2 v h) (b2 v h),
    fun v h h' => by simp [a3 v h h', b3 v h h'], fun v h i => by simp [a4 v h, b4 v h],
    fun v h g hg i l => by simp [a5 v h g hg, b5 v h g hg, algebraCommutator, orderMul_add, add_orderMul]; ring⟩
  smul_mem' := fun r _ ⟨a1, a2, a3, a4, a5⟩ => ⟨Submodule.smul_mem _ r a1, fun v h => Submodule.smul_mem _ r (a2 v h),
    fun v h h' => by simp [a3 v h h'], fun v h i => by simp [a4 v h],
    fun v h g hg i l => by simp [a5 v h g hg, algebraCommutator, orderMul_smul, smul_orderMul]; ring⟩

structure IsFree (J : Finset F.Prime) (z : Point (Y n b S)) : Prop where
  p_mem : (p : Y n b S) ∈ z.ker
  subset : J ⊆ S.primes
  spans : z.pt.Spans
  le : finrank z.k ((upt n b S).fib z.f J) + F.d * ((n + 1) * (n + 2)) + (n + 1) * tamePrimeCount J ≤ expectedDimension n S

structure Clean (n : ℕ) (b : Frame F) (S : F.Lev) : Prop extends Ok n b S where
  free : ∀ z : Point (Y n b S), (p : Y n b S) ∈ z.ker → IsFree ∅ z ∨ z.dim + (F.d / 4 + 20) ≤ expectedDimension n S

variable (S) in
def arrows (A : Type) [CommRing A] [Algebra A M] (ℓ : F.G → M) (sl : F.Prime → M) (side : Bool) (u : F.Prime → F.G → M) :
    Submodule M ((F.G → M) × (F.Prime → M)) where
  carrier := {h | (∀ g g', h.1 (g * g') = h.1 g + ℓ g * h.1 g') ∧ IsCont A h.1 ∧ (∀ g ∈ inertiaOff F.G S.set, h.1 g = 0) ∧
    (∀ w, Deep w → h.1 (tau w) = sl w * h.1 (frob w)) ∧ (∀ v, Wild v ∧ up v = side → ∀ g ∈ Dec v, h.1 g = u v g * h.2 v) ∧
    ∀ v, ¬ (Wild v ∧ up v = side) → h.2 v = 0}
  zero_mem' := ⟨by simp, .const 0, by simp⟩
  add_mem' := fun ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ => ⟨fun _ _ => by simp [a1, b1]; ring, a2.add b2,
    fun g h => by simp [a3 g h, b3 g h], fun w h => by simp [a4 w h, b4 w h, mul_add],
    fun v h g hg => by simp [a5 v h g hg, b5 v h g hg, mul_add], fun v h => by simp [a6 v h, b6 v h]⟩
  smul_mem' := fun r _ ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨fun _ _ => by simp [a1]; ring, a2.const_smul r,
    fun g h => by simp [a3 g h], fun w h => by simp [a4 w h, mul_left_comm],
    fun v h g hg => by simp [a5 v h g hg, mul_left_comm], fun v h => by simp [a6 v h]⟩

def GPt.ratio (P : GPt F n R) (i l : Fin (n + 1)) (g : F.G) : R := P.χ i g * P.χ l g⁻¹
def GPt.entry (P : GPt F n R) (i l : Fin (n + 1)) (g : F.G) : R := (P.x g).y i l * P.χ l g⁻¹
variable (b) in
def GPt.slope (P : GPt F n R) (i l : Fin (n + 1)) (w : F.Prime) : R :=
  let φ := frob w ^ b.deg w
  (∑ a, P.η w a * ∑ c ∈ .range a.1, (P.χ i φ - 1) ^ c * (P.χ l φ - 1) ^ (a.1 - 1 - c)) * P.χ l φ * P.χ l (tau w)⁻¹ *
    ∑ c ∈ .range (b.deg w), P.ratio i l (frob w) ^ c

variable (z : Point (Y n b S)) (i l : Fin (n + 1))
abbrev Point.arrowsWith (u : F.Prime → F.G → z.k) := arrows S (Y n b S) (z.pt.ratio i l) (z.pt.slope b i l) (decide (l < i)) u
abbrev Point.arrows := z.arrowsWith i l fun _ g => z.pt.ratio i l g - 1
def Point.corank : ℕ := finrank z.k (z.arrows i l) - 1
def Point.coranks : ℕ := ∑ l, ∑ i ∈ .Iio l, z.corank i l

end ArtinAllFields.Gal

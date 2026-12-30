import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
noncomputable section
namespace ArtinAllFields.GaloisLifts.EnlargementTwists
open ArtinSoluble Fld
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {M : ℕ} (Γ : Subgroup (𝔾 p)) (S T : F.Lev)

def kerEps (N : LimitField p) : Subgroup (𝔾 p) := N.toSubgroup ⊓ epsKer p

structure IsKer : Prop where
  eq : ∃ N, Γ = kerEps N
  le : Γ ≤ F.G
  level : ∀ g ∈ clKer F.G S.set, ↑g ∈ Γ
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ F.G, ∃ d ∈ w.D, d⁻¹ * g ∈ Γ
  tors : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ F.G, IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → g ∈ Γ
  deep : ∀ w ∈ S, w.IsDeep F.G → w.D ⊓ F.G ≤ Γ

structure Adds : Prop extends S.DeepLE T where
  split : ∀ w ∈ T, w ∉ S → w.D ≤ Γ

def HasDenseFrobenius (𝒮 : Set F.Prime) : Prop := ∀ T U, S.DeepLE T → Gal.IsTest T U → (∃ g ∈ U, ↑g ∈ Γ) →
  ∃ v ∈ 𝒮, Gal.Fresh v T ∧ Gal.frob v ∈ U ∧ Adds Γ T (T.add v.place)

def After (P : F.Lev → Prop) : Prop := ∀ 𝒮, HasDenseFrobenius Γ S 𝒮 → ∃ T, Adds Γ S T ∧ (∀ v ∈ T.primes, v ∉ S.primes → v ∈ 𝒮) ∧ P T

def EventuallyAlongEnlargements (P : F.Lev → Prop) : Prop := After Γ S fun T => ∀ T', Adds Γ T T' → P T'

variable (F) in
def Tied (Z : Set (Place p)) (w : Place p) : Prop := ∃ V, IsPrimeSet F.G V ∧ (∀ v ∈ V, v.IsFixed ∧ v ∉ pPlaces p ∧ v ∉ Z) ∧
  ∀ L : LimitField p, IsFixedField L.toSubgroup → (∀ v ∈ V, v.D ⊓ F.G ≤ L) → w.D ⊓ F.G ≤ L

structure Generic (Z : Set (Place p)) (S : F.Lev) : Prop where
  fixed : IsFixedField F.G
  tied : ∀ w ∈ S, ¬ w.IsFixed → Tied F Z w

variable (F) in
def Delta (w : Place p) (m : ℕ) : Prop := ∀ g ∈ w.D ⊓ F.G, (F.q * p ^ m : ℤ_[p]) ∣ eps p g - 1

variable (F M) in
structure Chars where
  pos : M ≠ 0
  ψ : F.G → ZMod (p ^ M)
  ξ : F.G → ZMod (p ^ M)
  B : F.Lev
  R : Set (Place p)
  N : LimitField p
  N_le : N ≤ F.K
  mem_N : ∀ g : F.G, ↑g ∈ N ↔ ψ g = 0 ∧ ξ g = 0
  ψ_mem : ψ ∈ B.homs _
  ξ_mem : ξ ∈ B.homs _
  shallow : ∀ w ∈ B, ¬ w.IsDeep F.G
  stable : IsStable F.G R
  R_ne : R.Nonempty
  R_le : ∀ w ∈ R, w ∈ B ∧ w ∉ pPlaces p
  tors : ∀ w ∈ B, w ∉ R → ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ↑g ∈ N
  delta : ∀ w ∈ R, Delta F w M
  wild : ∀ w ∈ pPlaces p, ∀ s a b, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g = s ∧ ψ g = a ∧ ξ g = b
  indep : ∀ w ∈ R, ∀ a b, ∃ g : F.G, ↑g ∈ w.D ∧ ψ g = a ∧ ξ g = b
  ram : ∀ w ∈ R, ∃ g : F.G, ↑g ∈ w.I ∧ IsUnit (ψ g) ∧ IsUnit (ψ g + ξ g)
  inert : ∀ w ∈ B, w ∉ R → w ∉ pPlaces p → (∃ g : F.G, ↑g ∈ w.D ∧ ψ g = 1) ∧ ∀ g : F.G, ↑g ∈ w.D → ξ g = 0

namespace Chars
variable (c : Chars F M)

protected abbrev Γ : Subgroup (𝔾 p) := kerEps c.N

def ψb (g : F.G) : ZMod p := ZMod.castHom (dvd_pow_self p c.pos) _ (c.ψ g)
def ξb (g : F.G) : ZMod p := ZMod.castHom (dvd_pow_self p c.pos) _ (c.ξ g)

def Splits : Prop := ∀ w ∈ S, w ∉ c.B → w.D ⊓ F.G ≤ c.N

structure Fits : Prop where
  le : c.B ≤ S
  splits : c.Splits S

protected structure Generic : Prop extends EnlargementTwists.Generic {w | ¬ w.D ⊓ F.G ≤ c.N} S where
  B_fixed : ∀ w ∈ c.B, w.IsFixed

def plus : Chars F M := { c with
  ψ := c.ψ + c.ξ
  ξ := -c.ξ
  mem_N g := by simp +contextual [c.mem_N]
  ψ_mem := add_mem c.ψ_mem c.ξ_mem
  ξ_mem := neg_mem c.ξ_mem
  wild w h s a b := (c.wild w h s (a + b) (-b)).imp fun _ h => by simp [h]
  indep w h a b := (c.indep w h (a + b) (-b)).imp fun _ h => by simp [h]
  ram w h := (c.ram w h).imp fun _ h => by simp [h]
  inert w a b t := have k := c.inert w a b t; ⟨k.1.imp fun g h => by simp [h, k.2 g], fun g h => by simp [k.2 g h]⟩ }

def shearCharacters (t : ZMod (p ^ M)) : Chars F M := { c with
  ψ := c.ψ + (p * t) • c.ξ
  mem_N g := by simp +contextual [c.mem_N]
  ψ_mem := add_mem c.ψ_mem (Submodule.smul_mem _ _ c.ξ_mem)
  wild w h s a b := (c.wild w h s (a - p * t * b) b).imp fun _ h => by simp [h]
  indep w h a b := (c.indep w h (a - p * t * b) b).imp fun _ h => by simp [h]
  ram w h := (c.ram w h).imp fun g h =>
    have n : IsNilpotent (p * t * c.ξ g) := ⟨M, by rw [mul_assoc, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
    ⟨h.1, n.isUnit_add_left_of_commute h.2.1 (.all _ _), by simpa [add_right_comm] using n.isUnit_add_left_of_commute h.2.2 (.all _ _)⟩
  inert w a b t := have k := c.inert w a b t; ⟨k.1.imp fun g h => by simp [h, k.2 g], k.2⟩ }

def side : Bool → Chars F M
  | false => c
  | true => c.plus

def tw (s : Bool) (t : ZMod (p ^ M)) : Chars F M := (c.side s).shearCharacters t

structure IsLayer (k : ℕ) (L : Fld E) : Prop where
  le : L ≤ F
  mem : ∀ g : F.G, ↑g ∈ L.G ↔ (p : ZMod (p ^ M)) ^ k ∣ c.ψ g

theorem exists_layer (k) : ∃ L, c.IsLayer k L := by
  let H := (Ideal.span {(p : ZMod (p ^ M)) ^ k}).toAddSubgroup.toSubgroup.comap (MonoidHom.mk' (fun g => Multiplicative.ofAdd (c.ψ g)) c.ψ_mem.1)
  have mem (g : F.G) : ↑g ∈ H.map F.G.subtype ↔ (p : ZMod (p ^ M)) ^ k ∣ c.ψ g :=
    (Subgroup.mem_map_iff_mem F.G.subtype_injective).trans (Ideal.mem_span_singleton (x := c.ψ g))
  exact ⟨F.extend ⟨H.map F.G.subtype, Subgroup.isOpen_mono (H₁ := c.N) (fun g h => (mem ⟨g, c.N_le h⟩).2 (by
    rw [((c.mem_N ⟨g, c.N_le h⟩).1 h).1]; exact dvd_zero _)) c.N.isOpen⟩ (Subgroup.map_subtype_le H), Subgroup.map_subtype_le H, mem⟩

def step (s : Bool) : Fld E := ((c.side s).exists_layer 1).choose

@[reducible] def L (s : Bool) (t : ZMod (p ^ M)) : ℕ → Fld E
  | 0 => F
  | 1 => c.step s
  | k + 2 => ((c.tw s t).exists_layer (k + 2)).choose

structure IsRes (k : ℕ) {L : Fld E} (c' : Chars L (M - k)) : Prop extends c.IsLayer k L where
  ψ : ∀ g, c.ψ (Fld.res le g) = p ^ k * (c'.ψ g).val
  ξ : ∀ g, c'.ξ g = ZMod.castHom (pow_dvd_pow p (M.sub_le k)) _ (c.ξ (Fld.res le g))
  B : c'.B = c.B.above le
  R : c'.R = c.R

structure IsFor (J R₀ : Set (Place p)) : Prop where
  splits : c.Splits S
  B : ∀ w ∈ S, w ∈ c.B ↔ w ∈ pPlaces p ∨ w ∈ J
  R : c.R = R₀ ∪ (c.B.set \ S.set)
  card : (c.B.primes \ S.primes).card ≤ 4
  onto : ∀ a b, ∃ g : F.G, ↑g ∈ ramKer F.G S.set ∧ c.ψ g = a ∧ c.ξ g = b

end Chars

structure IsKind (J R₀ : Set (Place p)) (M : ℕ) : Prop where
  f1 : F.F1
  pos : M ≠ 0
  stable : IsStable F.G J
  stable' : IsStable F.G R₀
  tame : ∀ w ∈ J, w ∈ S ∧ w ∉ pPlaces p ∧ ¬ w.IsDeep F.G
  delta : ∀ w ∈ R₀, w ∈ J ∧ Delta F w M

end ArtinAllFields.GaloisLifts.EnlargementTwists

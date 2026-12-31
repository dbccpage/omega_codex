import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinAllFields
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

@[ext] structure Fld (E : ImagQuad p) where
  K : LimitField p
  odd : p ≠ 2
  le : K ≤ E.E
  mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1

namespace Fld
instance : PartialOrder (Fld E) := .lift Fld.K fun _ _ => Fld.ext
variable (F : Fld E)

abbrev G : Subgroup (𝔾 p) := F.K.toSubgroup
def extend (L : LimitField p) (h : L ≤ F.K) : Fld E := ⟨L, F.odd, h.trans F.le, fun g hg => F.mu g (h hg)⟩
abbrev star : Fld E.star := ⟨F.K, F.odd, F.le, F.mu⟩
def d : ℕ := F.G.relIndex E.E
def q : ℕ := p ^ sSup {n : ℕ | ∀ g ∈ F.K, (p : ℤ_[p]) ^ n ∣ eps p g - 1}
def ε : F.G →* ℤ_[p]ˣ := (eps p).toMonoidHom.comp F.G.subtype
def dε (g : F.G) : ℤ_[p] := Classical.epsilon fun c => (F.ε g : ℤ_[p]) = 1 + F.q * c
def σ (g : F.G) : ZMod p := PadicInt.toZMod (F.dε g)
def IsWitness (w : Place p) : Prop := ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0
def F1 : Prop := ∀ w ∈ pPlaces p, F.IsWitness w

def Prime : Type := MulAction.orbitRel.Quotient F.G (Place p)
instance : DecidableEq F.Prime := Classical.decEq _
def prime (w : Place p) : F.Prime := Quotient.mk _ w

variable {F} in
def Prime.place (v : F.Prime) : Place p := Quotient.out v
variable {F} in
abbrev Prime.D (v : F.Prime) : Subgroup (𝔾 p) := v.place.D ⊓ F.G
variable {F} in
abbrev Prime.H (v : F.Prime) : Type := Cl v.D Set.univ

@[simp] theorem prime_place (v : F.Prime) : F.prime v.place = v := Quotient.out_eq _
theorem prime_eq_iff {v w : Place p} : F.prime v = F.prime w ↔ ∃ g ∈ F.G, g • w = v :=
  ⟨fun h => let ⟨g, e⟩ := Quotient.exact h; ⟨g, g.2, e⟩, fun ⟨g, h, e⟩ => Quotient.sound ⟨⟨g, h⟩, e⟩⟩
def mover (w : Place p) : 𝔾 p := (F.prime_eq_iff.1 (F.prime_place (F.prime w))).choose
theorem mover_mem (w : Place p) : F.mover w ∈ F.G := (F.prime_eq_iff.1 (F.prime_place (F.prime w))).choose_spec.1
theorem mover_smul (w : Place p) : F.mover w • w = (F.prime w).place :=
  (F.prime_eq_iff.1 (F.prime_place (F.prime w))).choose_spec.2

structure Lev where
  set : Set (Place p)
  isLevel : IsLevel F.G set

namespace Lev
variable {F} {F' : Fld E} {M : Type} [CommGroup M] {N : ℕ}
instance : SetLike F.Lev (Place p) := ⟨set, by rintro ⟨⟩ ⟨⟩ h; congr⟩
instance : SemilatticeSup F.Lev where
  __ := PartialOrder.ofSetLike F.Lev (Place p)
  sup S T := ⟨S.set ∪ T.set, S.isLevel.union T.isLevel.1⟩
  le_sup_left _ _ _ h := .inl h
  le_sup_right _ _ _ h := .inr h
  sup_le _ _ _ a b _ h := h.elim (a ·) (b ·)
variable (S' : F'.Lev) (S : F.Lev)
@[simp] theorem mem_set {w : Place p} : w ∈ S.set ↔ w ∈ S := .rfl

def add (w : Place p) : F.Lev := ⟨S.set ∪ w.prime F.G, S.isLevel.union (w.isPrimeSet_prime _)⟩
def above (h : F' ≤ F) : F'.Lev := ⟨S.set, S.isLevel.mono h⟩
def IsDeep : Prop := ∀ w ∈ S, w ∈ pPlaces p ∨ w.IsDeep F.G
structure DeepLE (T : F.Lev) : Prop where
  le : S ≤ T
  deep : ∀ w ∈ T, w ∉ S → w.IsDeep F.G

theorem finite_primes : {v : F.Prime | v.place ∈ S}.Finite := by
  obtain ⟨n, w, h⟩ := S.isLevel.1.exists_reps
  refine (Set.finite_range fun i => F.prime (w i)).subset fun v hv => ?_
  obtain ⟨i, hi⟩ := h.surj _ hv
  exact ⟨i, (F.prime_eq_iff.2 hi).symm.trans (F.prime_place v)⟩
def primes : Finset F.Prime := S.finite_primes.toFinset
theorem mem_primes {v : F.Prime} : v ∈ S.primes ↔ v.place ∈ S := Set.Finite.mem_toFinset _

protected abbrev LevelClassGroup : Type := ArtinSoluble.Cl F.G S.set
protected abbrev toCl : F.G →ₜ* S.LevelClassGroup := ArtinSoluble.toCl F.G S.set
def out : S.LevelClassGroup → F.G := Function.surjInv (toCl_surjective _ _)

instance : IsFiniteZpModule p S.LevelClassGroup where
  prime := Fact.out
  isTopologicalGroup := inferInstance
  compactSpace := inferInstance
  totallyDisconnectedSpace := inferInstance
  pow_mem U g := (Cl.exists_pow_mem U).imp fun _ h => h g
  fg := (Cl.fg S.isLevel.1).imp fun _ h => dense_iff_closure_eq.2 (congrArg SetLike.coe h)

def homs (A : Type) [CommRing A] : Submodule A (F.G → A) where
  carrier := {η | (∀ g h, η (g * h) = η g + η h) ∧ ∀ g ∈ clKer F.G S.set, η g = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨fun g h => by simp only [Pi.add_apply, a.1, b.1]; ring, fun g h => by simp [a.2 g h, b.2 g h]⟩
  smul_mem' c _ a := ⟨fun g h => by simp [a.1, mul_add], fun g h => by simp [a.2 g h]⟩

def Has (χ : F.G → M) : Prop := ∀ g ∈ clKer F.G S.set, χ g = 1
open Classical in
def desc (χ : F.G →* M) : S.LevelClassGroup →* M := if h : S.Has χ then QuotientGroup.lift (clKer F.G S.set) χ h else 1

def H : Type := ∀ v : S.primes, v.1.H
instance : CommGroup S.H := inferInstanceAs (CommGroup (∀ v : S.primes, v.1.H))
instance : TopologicalSpace S.H := inferInstanceAs (TopologicalSpace (∀ v : S.primes, v.1.H))
instance : IsTopologicalGroup S.H := inferInstanceAs (IsTopologicalGroup (∀ v : S.primes, v.1.H))
instance : T2Space S.H := inferInstanceAs (T2Space (∀ v : S.primes, v.1.H))

def proj (v : S.primes) : S.H →ₜ* v.1.H := ⟨Pi.evalMonoidHom (fun v : S.primes => v.1.H) v, continuous_apply v⟩
def incl (v : F.Prime) : v.H →ₜ* S.H :=
  ⟨MonoidHom.pi fun u : S.primes => (Pi.evalMonoidHom _ u.1).comp (MonoidHom.mulSingle (fun v : F.Prime => v.H) v),
    continuous_pi fun u => (continuous_apply u.1).comp (continuous_mulSingle (A := fun v : F.Prime => v.H) v)⟩
def loc (w : Place p) (g : 𝔾 p) : S.H := S.incl (F.prime w) (cl _ _ (F.mover w * g * (F.mover w)⁻¹))
def lift [TopologicalSpace M] [IsTopologicalGroup M] (f : ∀ v : S.primes, v.1.H →ₜ* M) : S.H →ₜ* M :=
  ∏ v, (f v).comp (S.proj v)
open Classical in
def part (V : Set S.primes) : S.H →ₜ* S.H := S.lift fun v => if v ∈ V then S.incl v.1 else 1

def art : S.H →ₜ* S.LevelClassGroup := S.lift fun _ => Cl.map inf_le_right (Set.subset_univ _)
def U : Subgroup S.H := S.art.toMonoidHom.ker

def levelConjugationHom (g : 𝔾 p) (h : ∀ x ∈ F'.G, g * x * g⁻¹ ∈ F.G) : S'.H →ₜ* S.H :=
  S'.lift fun v => (S.incl (F.prime (g • v.1.place))).comp <| Cl.conj (F.mover (g • v.1.place) * g)
    (fun x hx => Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul, ← mul_smul]; exact Place.conj_mem_D_smul.2 hx.1, by
      simpa only [mul_assoc, mul_inv_rev] using
        mul_mem (mul_mem (F.mover_mem (g • v.1.place)) (h x hx.2)) (inv_mem (F.mover_mem (g • v.1.place)))⟩)
    fun _ _ => trivial
def mapH (h : F' ≤ F) : S'.H →ₜ* S.H := S'.levelConjugationHom S 1 fun x hx => by rw [inv_one, one_mul, mul_one]; exact h hx

structure HasSplitArtinAndInjectiveUnits : Prop where
  split : ∃ s : S.LevelClassGroup →ₜ* S.H, ∀ c, S.art (s c) = c
  cyclic : IsCyclic (CommGroup.torsion S.U)

def L1 : Prop := ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) → ∃ c : ZMod p, η = c • F.σ

def IsKummer (a : S.H) (η : F.G → ZMod p) : Prop :=
  η ∈ S.homs (ZMod p) ∧ ∀ w ∉ S, w.IsMoving → w.I ≤ F.G → ∀ φ : F.G, w.IsFrob F.G φ →
    ∃ τ ∈ w.I, (S.add w).art (S.mapH (S.add w) le_rfl a) = cl _ _ τ ∧ PadicInt.toZMod (w.tame τ) = η φ
def kummerClass (a : S.H) : F.G → ZMod p := Classical.epsilon (S.IsKummer a)
def U₀ : Set S.H := {a ∈ S.U | ∀ g, IsOfFinOrder (S.toCl g) → S.kummerClass a g = 0}

def J (A : Type) [CommRing A] : Ideal (Iwasawa A S.LevelClassGroup) :=
  ∏ v ∈ S.primes, Iwasawa.augIdeal A (Set.range fun h => S.art (S.incl v h))

abbrev Tor (N : ℕ) : Type := Fin N → S.H

def sum (χ : Fin N → F.G →* M) : S.Tor N →* M :=
  ∏ i, (S.desc (χ i)).comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ i))
def snoc (ρ : S.Tor N →* M) (χ : F.G →* M) : S.Tor (N + 1) →* M :=
  ρ.comp (MonoidHom.pi fun i => Pi.evalMonoidHom _ i.castSucc) *
    (S.desc χ).comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ (Fin.last N)))

def IsFamily (I : S.primes → Finset (Fin N)) : Prop := ∃ r, 0 < r ∧ r < N ∧ ∀ v, (I v).card = r
def torusElementOfFamily (I : S.primes → Finset (Fin N)) : S.H →* S.Tor N := MonoidHom.pi fun i => (S.part {v | i ∈ I v}).toMonoidHom
def Contributes (δ : S.Tor N → M) (I : S.primes → Finset (Fin N)) : Prop := S.IsFamily I ∧ ∀ a ∈ S.U, δ (S.torusElementOfFamily I a) = 1
def IsInterior (δ : S.Tor N → M) : Prop := ∀ I, ¬ S.Contributes δ I
def IsRegular (δ : S.Tor N → M) : Prop := ∀ I, S.Contributes δ I → ∀ u v, I u = I v
def perm (v : S.primes) (s : Equiv.Perm (Fin N)) : S.Tor N →ₜ* S.Tor N where
  toFun t i := S.part {v}ᶜ (t i) * S.part {v} (t (s⁻¹ i))
  map_one' := funext fun _ => by simp
  map_mul' _ _ := funext fun _ => by simp only [Pi.mul_apply, map_mul]; exact mul_mul_mul_comm ..
  continuous_toFun := by fun_prop
end Lev

def _root_.ArtinAllFields.torMap {A B : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B] (N : ℕ)
    (f : A →ₜ* B) : (Fin N → A) →ₜ* (Fin N → B) :=
  ⟨f.toMonoidHom.compLeft _, continuous_pi fun i => f.continuous.comp (continuous_apply i)⟩

variable {F} in
def res {F' : Fld E} (h : F' ≤ F) : F'.G →ₜ* F.G := ⟨Subgroup.inclusion h, continuous_inclusion h⟩

structure IsStep (F' : Fld E) (ψ : F.G → ZMod p) : Prop where
  le : F' ≤ F
  map_mul : ∀ g h, ψ (g * h) = ψ g + ψ h
  ne_zero : ψ ≠ 0
  ker : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0
  ram : ∀ w : Place p, w ∈ pPlaces p ∨ w.IsDeep F.G ∨ w.Unram F.G F'.G
  torsion : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ψ g = 0
  witness : ∀ w ∈ pPlaces p, ∃ g : F.G, ↑g ∈ w.D ∧ F.σ g ≠ 0 ∧ ψ g = 0

def degOn (A : Set (Place p)) : ℕ := ∑ᶠ (v : F.Prime) (_ : v.place ∈ A), v.place.locDeg F.G

structure IsBase (N : ℕ) (A : Set (Place p)) : Prop where
  f1 : F.F1
  deg_ge : ∀ w ∈ pPlaces p, 100 * N ^ 4 ≤ w.locDeg F.G
  deg_le : ∀ w ∈ pPlaces p, 4 * w.locDeg F.G ≤ F.d
  subset : A ⊆ pPlaces p
  stable : IsStable F.G A
  half_eq : F.degOn (A ∩ E.ConjugatePlaces) = F.degOn (A ∩ E.P)
  half_ge : 12 * F.d ≤ 25 * F.degOn (A ∩ E.P)
  half_le : 2 * F.degOn (A ∩ E.P) ≤ F.d

end Fld
end ArtinAllFields

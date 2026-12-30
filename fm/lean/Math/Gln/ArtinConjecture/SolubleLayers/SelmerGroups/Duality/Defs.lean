import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.DiscreteModules
noncomputable section
namespace ArtinSoluble
open Filter
variable {p : ℕ}

namespace PoitouTate₃

def Idx (p : ℕ) : Type := OpenNormalSubgroup (𝔾 p) × ℕ

def ApproximationUltrafilter (p : ℕ) : Ultrafilter (Idx p) :=
  (Ultrafilter.of (atBot : Filter (OpenNormalSubgroup (𝔾 p)))).bind fun N => NatHyperfilter.map fun m => (N, m)

def quoSeq (N : OpenNormalSubgroup (𝔾 p)) : ℕ → GQ →* 𝔾 p ⧸ N.toSubgroup :=
  Classical.epsilon fun q => (∀ m, IsOpen ((q m).ker : Set GQ)) ∧
    ∀ s : ℕ → GQ, ∀ᶠ m in NatHyperfilter, q m (s m) = (ofSeq p s : 𝔾 p ⧸ N.toSubgroup)

def placeSeq (N : OpenNormalSubgroup (𝔾 p)) (w : Place p) : ℕ → QPlace :=
  haveI : Nonempty (ℕ → QPlace) := ⟨(Quot.out w).2⟩
  Classical.epsilon fun v => ∃ n ∈ N, w = n • Place.ofSeq p v

def limitLocalInvariant [Fact p.Prime] (K : Subgroup (𝔾 p)) (w : Place p) : InvMap (𝔾 p) := fun A _ c =>
  Classical.epsilon fun x : A => ∀ᶠ i : Idx p in ApproximationUltrafilter p,
    numberFieldLocalInvariant p ((K.map (QuotientGroup.mk' i.1.toSubgroup)).comap (quoSeq i.1 i.2)) (placeSeq i.1 w i.2) A
      (fun a b => c (quoSeq i.1 i.2 a).out (quoSeq i.1 i.2 b).out) = x

def ext2 {G A : Type} [Group G] [TopologicalSpace G] [Nonempty A] {K : Subgroup G} (H : Subgroup G)
    (c : K → K → A) : G → G → A :=
  Classical.epsilon fun c' => IsContinuousCochain2 c' ∧ ∀ a b : K, (a : G) ∈ H → (b : G) ∈ H → c' a b = c a b

end PoitouTate₃

namespace Dual
open DiscreteCohomology
variable {K : Subgroup (𝔾 p)} {R R' M M' A X : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R' M'] [AddCommGroup A]

def Z1S (ρ : Representation R K M) (S : Set (Place p)) : Submodule R (K → M) where
  carrier := {h | h ∈ Z1 ρ ⊤ ∧ ∀ w ∉ S, ∀ g : K, (g : 𝔾 p) ∈ w.I → h g = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun w hw g hg => by simp [a.2 w hw g hg, b.2 w hw g hg]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun w hw g hg => by simp [a.2 w hw g hg]⟩

def Pairs (ρ : Representation R K M) (S : Set (Place p)) {ι : Type} (v : ι → Place p) (Z : Finset ι) :
    Set ((K → M) × (Z → M)) :=
  {x | x.1 ∈ Z1S ρ S ∧ ∀ (i : Z) (g : K), (g : 𝔾 p) ∈ (v i).D → x.1 g = ρ g (x.2 i) - x.2 i}

def Unram2 (H : Subgroup (𝔾 p)) (w : Place p) (c : K → K → X) : Prop :=
  ∀ a b j : K, (a : 𝔾 p) ∈ H → (b : 𝔾 p) ∈ H → (j : 𝔾 p) ∈ w.I → c (a * j) b = c a b ∧ c a (b * j) = c a b

variable [Fact p.Prime]

def inv (w : Place p) (c : K → K → A) : A := PoitouTate₃.limitLocalInvariant K w A (PoitouTate₃.ext2 w.D c)

def pair (w : Place p) (B : M →+ M' →+ A) (h : K → M) (h' : K → M') : A := inv w (cupOneOne B h h')

structure IsTwist (α : Representation R K M) : Prop where
  tors : IsTorsionKilledByPow p M
  apply : ∀ (g : K) (a : M), α g a = pmul (eps p g : ℤ_[p]) a

def twist (K : Subgroup (𝔾 p)) (h : IsTorsionKilledByPow p A) : Representation ℤ K A where
  toFun g := (pmul (eps p g : ℤ_[p]) : A →+ A).toIntLinearMap
  map_one' := by ext a; simpa using pmul_one h a
  map_mul' g g' := by ext a; simpa using pmul_mul h _ _ a

theorem isTwist_twist (K : Subgroup (𝔾 p)) (h : IsTorsionKilledByPow p A) : IsTwist (twist K h) := ⟨h, fun _ _ => rfl⟩

structure IsPairing (ρ : Representation R K M) (ρ' : Representation R' K M') (B : M →+ M' →+ A) : Prop where
  tors : IsTorsionKilledByPow p A
  equiv : ∀ (g : K) x y, B (ρ g x) (ρ' g y) = pmul (eps p g : ℤ_[p]) (B x y)

structure IsDual (ρ : Representation R K M) (ρ' : Representation R' K M') (B : M →+ M' →+ A) : Prop
    extends IsPairing ρ ρ' B where
  left : IsFin p ρ
  right : IsFin p ρ'
  cyclic : IsAddCyclic A
  sepLeft : ∀ x, (∀ y, B x y = 0) → x = 0
  sepRight : ∀ y, (∀ x, B x y = 0) → y = 0

theorem IsPairing.flip {ρ : Representation R K M} {ρ' : Representation R' K M'} {B : M →+ M' →+ A}
    (h : IsPairing ρ ρ' B) : IsPairing ρ' ρ B.flip := ⟨h.tors, fun g x y => h.equiv g y x⟩

theorem IsDual.flip {ρ : Representation R K M} {ρ' : Representation R' K M'} {B : M →+ M' →+ A}
    (h : IsDual ρ ρ' B) : IsDual ρ' ρ B.flip :=
  ⟨h.toIsPairing.flip, h.right, h.left, h.cyclic, h.sepRight, h.sepLeft⟩

def coinvRel (ρ : Representation R K M) (w : Place p) : Submodule R M :=
  Submodule.span R {x | ∃ (g : K) (m : M), (g : 𝔾 p) ∈ w.D ∧ x = ρ g m - pmul (eps p g : ℤ_[p]) m}

def trace (ρ : Representation R K M) (w : Place p) (c : K → K → M) : M ⧸ coinvRel ρ w :=
  inv w fun a b => (coinvRel ρ w).mkQ (c a b)

open Classical in
def pDeg (K : Subgroup (𝔾 p)) (w : Place p) : ℕ := if w ∈ pPlaces p then w.locDeg K else 0

end Dual
end ArtinSoluble

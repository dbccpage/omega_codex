import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Places
noncomputable section
namespace ArtinSoluble.PoitouTate₃

section
variable {G X : Type} [Group G] (H : Subgroup G) (J : Set G)

def IsRightInvariantOneCochainOn (f : G → X) : Prop := ∀ a ∈ H, ∀ j ∈ J, f (a * j) = f a
def IsRightInvariantTwoCochainOn (c : G → G → X) : Prop := ∀ a ∈ H, ∀ b ∈ H, ∀ j ∈ J, c (a * j) b = c a b ∧ c a (b * j) = c a b
def Triv {M : Type} [AddCommGroup M] (ρ : G → M →+ M) (J : Set G) : Prop := ∀ j ∈ J, ∀ m, ρ j m = m

structure GlobalDuality [TopologicalSpace G] {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ) (H : Subgroup G) (J : Set G)
    {ι : Type} [Fintype ι] (D : ι → Subgroup G) (inv : ι → InvMap G) : Prop where
  sum : ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw ε A) H c → IsRightInvariantTwoCochainOn H J c → ∑ i, inv i A c = 0
  one : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual ε H ρ ρ' B → Triv ρ J → ∀ x : ι → G → M, (∀ i, Z1 ρ (D i) (x i)) →
    (∀ h', Z1 ρ' H h' → (∀ j ∈ J, h' j = 0) → ∑ i, inv i A (cupOneOne B (x i) h') = 0) →
    ∃ h, Z1 ρ H h ∧ (∀ j ∈ J, h j = 0) ∧ ∀ i, OneCoboundary ρ (D i) (h - x i)
  two : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual ε H ρ ρ' B → Triv ρ J → ∀ x : ι → G → G → M, (∀ i, Z2 ρ (D i) (x i)) →
    (∀ y ∈ H0 ρ' H, ∑ i, inv i A (fun a b => B (x i a b) y) = 0) →
    ∃ c, Z2 ρ H c ∧ IsRightInvariantTwoCochainOn H J c ∧ ∀ i, IsContinuousCoboundary2 ρ (D i) (c - x i)
end

variable (p : ℕ)

structure QLevel (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) : Prop where
  isOpen : IsOpen (U : Set GQ)
  complex : ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U
  inj : ∀ i j, ∀ g ∈ U, g • v i = v j → i = j
  over_p : ∀ w : QPlace, w.char = p → ∃ i, ∃ g ∈ U, g • v i = w

def InertiaOutsidePlaces (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) : Set GQ :=
  {x | x ∈ U ∧ ∃ w : QPlace, (∀ i, ∀ g ∈ U, g • v i ≠ w) ∧ x ∈ w.I}

variable [Fact p.Prime]

def ratCyclotomicCharacter : GQ →* ℤ_[p]ˣ := (cyclotomicCharacter Qb p).comp (MulSemiringAction.toRingAut GQ Qb)

structure IsInvSystem (inv : Subgroup GQ → QPlace → InvMap GQ) : Prop where
  loc : ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → ∀ v, LocalDuality (ratCyclotomicCharacter p) (v.D ⊓ U) (inv U v)
  res : ∀ {U U' : Subgroup GQ}, IsOpen (U' : Set GQ) → U' ≤ U → ∀ (v : QPlace) {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) (v.D ⊓ U) c → inv U' v A c = U'.relIndex (v.D ⊓ U) • inv U v A c
  tame : ∀ v : QPlace, v.char ≠ p → ∀ (n : ℕ) (χ : GQ → ZMod (p ^ n)), Z1 (fun _ => .id _) v.D χ →
    (∀ j ∈ v.I, χ j = 0) → ∀ φ, v.IsFrob φ →
    inv ⊤ v _ (fun a b => PadicInt.toZModPow n (Qb.kummer p v.char a) * χ b) = χ φ
  glob : ∀ {U : Subgroup GQ} {ι : Type} [Fintype ι] {v : ι → QPlace}, QLevel p U v →
    GlobalDuality (ratCyclotomicCharacter p) U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) fun i => inv U (v i)

open Classical in
def numberFieldLocalInvariant : Subgroup GQ → QPlace → InvMap GQ :=
  if h : ∃ inv, IsInvSystem p inv then h.choose else fun _ _ _ _ _ => 0

end ArtinSoluble.PoitouTate₃

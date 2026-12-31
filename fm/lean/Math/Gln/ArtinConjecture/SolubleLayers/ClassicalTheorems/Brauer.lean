import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
namespace ArtinSoluble.PoitouTate₃

structure IsBrauer (p : ℕ) [Fact p.Prime] (inv : Subgroup GQ → QPlace → InvMap GQ) : Prop where
  loc : ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → ∀ v, IsInv (ratCyclotomicCharacter p) (v.D ⊓ U) (inv U v)
  res : ∀ {U U' : Subgroup GQ}, IsOpen (U' : Set GQ) → U' ≤ U → ∀ (v : QPlace) {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) (v.D ⊓ U) c → inv U' v A c = U'.relIndex (v.D ⊓ U) • inv U v A c
  tame : ∀ v : QPlace, v.char ≠ p → ∀ (n : ℕ) (χ : GQ → ZMod (p ^ n)), Z1 (fun _ => .id _) v.D χ →
    (∀ j ∈ v.I, χ j = 0) → ∀ φ, v.IsFrob φ →
    inv ⊤ v _ (fun a b => PadicInt.toZModPow n (Qb.kummer p v.char a) * χ b) = χ φ
  smul : ∀ {U : Subgroup GQ}, IsOpen (U : Set GQ) → (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) → ∀ {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) U c → ∀ g ∈ U, ∀ v, inv U (g • v) A c = inv U v A c
  finite : ∀ {U : Subgroup GQ}, IsOpen (U : Set GQ) → (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) → ∀ {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) U c → ∃ n, ∀ v : QPlace, n < v.char → inv U v A c = 0
  sum : ∀ {U : Subgroup GQ}, IsOpen (U : Set GQ) → (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) → ∀ {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) U c → ∀ {ι : Type} [Fintype ι] (v : ι → QPlace),
    (∀ i j, ∀ g ∈ U, g • v i = v j → i = j) → (∀ w, (∀ i, ∀ g ∈ U, g • v i ≠ w) → inv U w A c = 0) →
    ∑ i, inv U (v i) A c = 0
  hasse : ∀ {U : Subgroup GQ}, IsOpen (U : Set GQ) → (∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U) → ∀ {A : Type} [AddCommGroup A],
    IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) U c → (∀ v, inv U v A c = 0) → IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) A) U c


end ArtinSoluble.PoitouTate₃

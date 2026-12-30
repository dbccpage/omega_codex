import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.BrauerInvariants
namespace ArtinSoluble.ClassicalResults
open PoitouTate₃ GreenbergWiles₃
variable {p : ℕ} [Fact p.Prime] {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {U : Subgroup GQ} {ι : Type} [Fintype ι]

theorem poitouTate (p : ℕ) [Fact p.Prime] : ∃ inv, IsInvSystem p inv := (brauer p).imp fun _ b => Glob.isInvSystem b b.counted

theorem localEuler (hU : IsOpen (U : Set GQ)) (v : QPlace) (h : IsDual (ratCyclotomicCharacter p) (v.D ⊓ U) ρ ρ' B) :
    numClasses ρ (v.D ⊓ U) {h | Z1 ρ (v.D ⊓ U) h} =
      Nat.card (H0 ρ (v.D ⊓ U)) * Nat.card (H0 ρ' (v.D ⊓ U)) *
        Nat.card M ^ (if v.char = p then U.relIndex v.D else 0) :=
  (poitouTate p).elim fun inv I => LocEuler.localEuler (inv := inv ⊤ v) (by simpa using I.loc ⊤ isOpen_univ v) hU h

theorem greenberg_wiles_formula [DecidableEq ι] {v : ι → QPlace} (hv : QLevel p U v) (h : IsDual (ratCyclotomicCharacter p) U ρ ρ' B)
    (hu : Triv ρ (InertiaOutsidePlaces U v)) (Z : Finset ι) :
    numClasses ρ U (SelmerCocycles₃ ρ U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Z) * Nat.card (H0 ρ' U) *
        Nat.card M ^ (U.index / 2) * ∏ i, Nat.card (H0 ρ ((v i).D ⊓ U)) =
      numClasses ρ' U (SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Zᶜ) * Nat.card (H0 ρ U) *
        ∏ i ∈ Zᶜ, numClasses ρ ((v i).D ⊓ U) {h | Z1 ρ ((v i).D ⊓ U) h} := by
  revert h hu Z; intro d t S
  obtain ⟨inv, b⟩ := brauer p
  have := b.base.greenberg_wiles_formula hv.any d t S (b.count hv.any d t)
  rwa [ar, if_pos hv.complex, d.card_eq] at this

theorem sha_two_vanishes_of_dual_sha_one {v : ι → QPlace} (hv : QLevel p U v) (h : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (hu : Triv ρ (InertiaOutsidePlaces U v))
    (h1 : ∀ h' ∈ SelmerCocycles₃ ρ' U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) Finset.univ, OneCoboundary ρ' U h')
    {c : GQ → GQ → M} (hc : Z2 ρ U c) (hl : IsRightInvariantTwoCochainOn U (InertiaOutsidePlaces U v) c) (hloc : ∀ i, IsContinuousCoboundary2 ρ ((v i).D ⊓ U) c) :
    ∃ u, IsContinuousCochain1 u ∧ IsRightInvariantOneCochainOn U (InertiaOutsidePlaces U v) u ∧ ∀ a ∈ U, ∀ b ∈ U, c a b = d1 ρ u a b := by
  have d := h; have t := hu; revert c; revert h1
  obtain ⟨inv, b⟩ := brauer p
  exact fun h c z l loc => by simpa only [one_smul] using Glob.sha_smul_eq_d1_of_locally_trivial (k := 1) b hv.any (b.counted hv.any) d t (b.count hv.any d.flip (triv_dual d t (out_eps hv.any))).1 (by simpa only [one_smul] using h) z l loc

end ArtinSoluble.ClassicalResults

import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.TateShafarevich
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.Main
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ArtinSymbol
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Main
namespace ArtinSoluble
open PoitouTate₃ GreenbergWiles₃
variable {p : ℕ} [Fact p.Prime] {inv : Subgroup GQ → QPlace → InvMap GQ} {U : Subgroup GQ} {ι M M' A : Type} [Fintype ι] {v : ι → QPlace}
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A}

theorem PoitouTate₃.IsBrauer.base (b : IsBrauer p inv) : Base p inv where
  loc := ClassicalResults.localDuality b.loc b.res
  euler := by
    intro _ _ _ _ _ _ _ _ _ _ hU v h
    exact LocEuler.localEuler (inv := inv ⊤ v) (by simpa using ClassicalResults.localDuality b.loc b.res ⊤ isOpen_univ v) hU h
  sum hv _ _ t _ := b.sum_level hv t

theorem PoitouTate₃.IsBrauer.counted (b : IsBrauer p inv) (hv : ALevel p U v) : Glob.Counted p U v inv (ar U) :=
  ⟨b.base.ctx hv, fun d t l l' => (b.base.eq_of_le hv d t l l').2⟩

theorem PoitouTate₃.IsBrauer.count (b : IsBrauer p inv) (hv : ALevel p U v) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (t : Triv ρ (InertiaOutsidePlaces U v)) :
    Nat.card (ZcS ρ U v) * ar U (GreenbergWiles₃.res U ρ') = Nat.card (LevelCocycles ρ' U v) ∧ ∀ x, OneAt ρ ρ' B U v inv x :=
  b.base.eq_of_le hv d t (Glob.ineq_all b hv (b.counted hv) d t) (Glob.ineq_all b hv (b.counted hv) d.flip (triv_dual d t (out_eps hv)))

theorem ClassicalResults.brauer (p : ℕ) [Fact p.Prime] : ∃ inv, IsBrauer p inv :=
  ⟨_, Brauer.isBrauer Brauer.Artin0.symbols Brauer.nonempty_tower.some⟩

end ArtinSoluble

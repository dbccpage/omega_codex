import Mathlib

namespace UnramifiedPlaces
open Function
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable (G) in
def FinitelyManyOpenNormalSubgroups₂ : Prop := ∀ n ≠ 0, {K : Subgroup G | K.Normal ∧ IsOpen (K : Set G) ∧ K.index ∣ n}.Finite

theorem FinitelyManyOpenNormalSubgroups₂.of_surjective (h : FinitelyManyOpenNormalSubgroups₂ G) (f : G →* H) (c : Continuous f) (s : Surjective f) : FinitelyManyOpenNormalSubgroups₂ H := fun n z =>
  ((h n z).preimage (Subgroup.comap_injective s).injOn).subset fun K ⟨a, b, d⟩ =>
    ⟨a.comap f, b.preimage c, by rwa [K.index_comap_of_surjective s]⟩

theorem FinitelyManyOpenNormalSubgroups₂.of_comap (h : FinitelyManyOpenNormalSubgroups₂ H) (f : G →* H) (k : ∀ K : Subgroup G, K.Normal → IsOpen (K : Set G) → K.index ≠ 0 →
    ∃ U : Subgroup H, U.Normal ∧ IsOpen (U : Set H) ∧ U.index = K.index ∧ U.comap f = K) : FinitelyManyOpenNormalSubgroups₂ G := fun n z =>
  ((h n z).image (Subgroup.comap f)).subset fun K ⟨a, b, d⟩ =>
    have ⟨U, x, y, e, w⟩ := k K a b (ne_zero_of_dvd_ne_zero z d)
    ⟨U, ⟨x, y, e ▸ d⟩, w⟩

theorem FinitelyManyOpenNormalSubgroups₂.of_ker (h : FinitelyManyOpenNormalSubgroups₂ H) (f : G →* H) (o : IsOpenMap f) (s : Surjective f)
    (k : ∀ K : Subgroup G, K.Normal → IsOpen (K : Set G) → K.index ≠ 0 → f.ker ≤ K) : FinitelyManyOpenNormalSubgroups₂ G :=
  h.of_comap f fun K a b d => ⟨K.map f, a.map f s, o _ b, K.index_map_eq s (k K a b d), Subgroup.comap_map_eq_self (k K a b d)⟩

end UnramifiedPlaces

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PrimeIndexStep

namespace PadicSections
namespace G

theorem ptTwGenusUpA_ind {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {l : ℕ} (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (H : Subgroup G) (P : Subgroup G → Prop) (h0 : P H)
    (hs : ∀ R K : Subgroup G, IsOpen (R : Set G) → IsOpen (K : Set G) → K ≤ R → R ≤ H →
      (K.subgroupOf R).Normal → K.relIndex R = l → P R → P K) :
    ∀ H' : Subgroup G, IsOpen (H' : Set G) → H' ≤ H → P H' := by
  intro H' hH'
  have hfi : ∀ K : Subgroup G, IsOpen (K : Set G) → K.index ≠ 0 := fun K hK => by
    have := K.quotient_finite_of_isOpen hK
    exact (Subgroup.finiteIndex_of_finite_quotient (H := K)).index_ne_zero
  induction h : H'.index using Nat.strong_induction_on generalizing H' with
  | _ n ih =>
    intro hle
    by_cases hne : H' = H
    · rw [hne]; exact h0
    obtain ⟨R, hR1, hR2, hidx, hnor⟩ := ptTwGenusUpA_step hl hP H H' hH' hle hne
    have hRo : IsOpen (R : Set G) := Subgroup.isOpen_mono hR1 hH'
    have hmul := Subgroup.relIndex_mul_index hR1
    rw [hidx] at hmul
    have hRlt : R.index < n := by
      rw [← h, ← hmul]
      exact lt_mul_left (Nat.pos_of_ne_zero (hfi R hRo)) hl.one_lt
    exact hs R H' hRo hH' hR1 hR2 hnor hidx (ih _ hRlt R hRo rfl hR2)

end G
end PadicSections

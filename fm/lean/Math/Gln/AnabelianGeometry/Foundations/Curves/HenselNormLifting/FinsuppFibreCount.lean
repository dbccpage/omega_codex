import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem finsupp_eq_sum_fibre {X Y : Type} (ρ : X → Y) (Du : X →₀ ℤ) (Db : Y →₀ ℤ) (pu : X → Prop)
    (pb : Y → Prop) [DecidablePred pu] [DecidablePred pb] [DecidableEq X] [DecidableEq Y] (m : ℤ)
    (hDb : ∀ W, Db W = ∑ V ∈ Du.support, if ρ V = W then Du V else 0)
    (hpos : ∀ V, 0 < Du V ↔ pu V) (hreg : ∀ V, pb (ρ V) → 0 ≤ Du V)
    (hbpos : ∀ W, 0 < Db W ↔ pb W)
    (hZ : ∑ V ∈ Du.support.filter pu, Du V = m)
    (hZb : ∑ W ∈ Db.support.filter pb, Db W = m) :
    (∀ W, pb W → Db W = ∑ V ∈ Du.support.filter (fun V => pu V ∧ ρ V = W), Du V) ∧
      ∀ V, pu V → pb (ρ V) := by
  have h2 : ∀ W, pb W → Db W = ∑ V ∈ Du.support.filter (fun V => pu V ∧ ρ V = W), Du V := by
    intro W hW
    rw [hDb, ← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro V hV
      simp only [Finset.mem_filter] at hV ⊢
      exact ⟨hV.1, hV.2.2⟩
    · intro V hV hV'
      simp only [Finset.mem_filter, not_and] at hV hV'
      have h0 := hreg V (hV.2 ▸ hW)
      have h1 : ¬ pu V := fun hp => hV' hV.1 hp hV.2
      have h3 : ¬ 0 < Du V := fun hp => h1 ((hpos V).1 hp)
      omega
  refine ⟨h2, ?_⟩
  set T := Db.support.filter pb
  set s := (Du.support.filter pu).filter (fun V => ρ V ∈ T)
  have hmaps : ∀ V ∈ s, ρ V ∈ T := fun V hV => (Finset.mem_filter.1 hV).2
  have hs : ∑ V ∈ s, Du V = m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← hZb]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [h2 W (Finset.mem_filter.1 hW).2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext V
    simp only [Finset.mem_filter, s]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h4 ▸ hW⟩, h4⟩
  intro V hV
  by_contra hc
  have hVt : V ∈ Du.support.filter pu :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (ne_of_gt ((hpos V).2 hV)), hV⟩
  have hVs : V ∉ s := fun h => hc (Finset.mem_filter.1 (hmaps V h)).2
  have hlt := Finset.sum_lt_sum_of_subset (f := fun V => Du V) (Finset.filter_subset _ _) hVt hVs
    ((hpos V).2 hV) (fun j hj _ => le_of_lt ((hpos j).2 (Finset.mem_filter.1 hj).2))
  rw [hs, hZ] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections

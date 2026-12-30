import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
theorem isPGroup_iff_prime_dvd_card_mem_singleton {p : ℕ} [Fact p.Prime] (G : Type) [Group G] [Finite G] : IsPGroup p G ↔ ∀ q, q.Prime → q ∣ Nat.card G → q ∈ ({p} : Set ℕ) :=
  ⟨fun h q a b => by
    obtain ⟨n, e⟩ := IsPGroup.iff_card.1 h
    exact (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (e ▸ b)),
   fun h => .of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun a b => h _ a b)⟩
theorem groupTupleLemma_holds : GroupTupleLemma := by
  intro p _ Q _ _ _ _ _ r x p2 ⟨a, b⟩ O
  obtain ⟨y, n, h⟩ := (OpenImageReduction.sf p {p} Q ⟨p2, rfl, fun U q c d => by
    obtain ⟨e, k⟩ := a U.toOpenSubgroup
    exact (Nat.prime_dvd_prime_iff_eq c Fact.out).1 (c.dvd_of_dvd_pow (k ▸ d))⟩ O.toSubgroup O.isOpen).2 _ x
    ⟨by omega, fun G _ _ k => b G ((isPGroup_iff_prime_dvd_card_mem_singleton G).2 k)⟩
  generalize FreeGroupTowers.rk O.toSubgroup (r + 2) = m at y n h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' n
  refine ⟨s, y, fun U => ?_, fun G _ _ k => h G ((isPGroup_iff_prime_dvd_card_mem_singleton G).1 k)⟩
  obtain ⟨e, k⟩ := a ⟨U.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ U.isOpen⟩
  have : U.toSubgroup.index ∣ p ^ e := Dvd.intro _ ((Subgroup.index_map_subtype (H := O.toSubgroup) U.toSubgroup).symm.trans k)
  exact ((Nat.dvd_prime_pow Fact.out).1 this).imp fun _ o => o.2
end ProPGrothendieck.CurveTowers.A

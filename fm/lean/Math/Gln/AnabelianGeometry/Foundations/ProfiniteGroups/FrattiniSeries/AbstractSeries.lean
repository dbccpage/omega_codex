import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbstractGroupFrattiniSeries

def frattiniSeriesOfAbstractGroup (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ frattiniSeriesOfAbstractGroup G l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeriesOfAbstractGroup G l j, ∃ c ∈ frattiniSeriesOfAbstractGroup G l j, x = a * c * a⁻¹ * c⁻¹})

instance frattiniSeriesOfAbstractGroup_normal (G : Type) [Group G] (l : ℕ) : ∀ j, (frattiniSeriesOfAbstractGroup G l j).Normal
  | 0 => by rw [frattiniSeriesOfAbstractGroup]; infer_instance
  | _ + 1 => by rw [frattiniSeriesOfAbstractGroup]; infer_instance

theorem frattiniSeriesOfAbstractGroup_map {G G' : Type} [Group G] [Group G'] (l : ℕ) (f : G →* G') :
    ∀ j, frattiniSeriesOfAbstractGroup G l j ≤ (frattiniSeriesOfAbstractGroup G' l j).comap f
  | 0 => by intro x _; simp [frattiniSeriesOfAbstractGroup]
  | j + 1 => by
    have ih := frattiniSeriesOfAbstractGroup_map l f j
    rw [frattiniSeriesOfAbstractGroup]
    apply Subgroup.normalClosure_le_normal
    rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
    · show f (y ^ l) ∈ frattiniSeriesOfAbstractGroup G' l (j + 1)
      rw [frattiniSeriesOfAbstractGroup, map_pow]
      exact Subgroup.subset_normalClosure (Or.inl ⟨f y, ih hy, rfl⟩)
    · show f (a * c * a⁻¹ * c⁻¹) ∈ frattiniSeriesOfAbstractGroup G' l (j + 1)
      rw [frattiniSeriesOfAbstractGroup]
      simp only [map_mul, map_inv]
      exact Subgroup.subset_normalClosure (Or.inr ⟨f a, ih ha, f c, ih hc, rfl⟩)

theorem frattiniSeriesOfAbstractGroup_bot (l : ℕ) (hl : l.Prime) : ∀ (a : ℕ) (G : Type) [Group G] [Finite G],
    Nat.card G = l ^ a → frattiniSeriesOfAbstractGroup G l a = ⊥ := by
  have : Fact l.Prime := Fact.mk hl
  intro a
  induction a with
  | zero =>
    intro G _ _ h
    rw [pow_zero] at h
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact Subsingleton.elim _ _
  | succ a ih =>
    intro G _ _ h
    have hnt : Nontrivial G := by
      rw [← Finite.one_lt_card_iff_nontrivial, h]
      exact Nat.one_lt_pow (Nat.succ_ne_zero a) hl.one_lt
    have hp : IsPGroup l G := IsPGroup.of_card h
    have := hp.center_nontrivial
    have hdvd : l ∣ Nat.card (Subgroup.center G) := by
      obtain ⟨m, hm⟩ := (hp.to_subgroup (Subgroup.center G)).exists_card_eq
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hm
        have := Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (Subgroup.center G))
        omega
      rw [hm]
      exact dvd_pow_self l hm0
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) l hdvd
    set z : G := (g : G) with hz
    have hoz : orderOf z = l := by rw [hz, Subgroup.orderOf_coe, hg]
    set C := Subgroup.zpowers z with hC
    have hCc : C ≤ Subgroup.center G := (Subgroup.zpowers_le).mpr g.2
    have hCn : C.Normal := ⟨fun n hn x => by
      have := Subgroup.mem_center_iff.mp (hCc hn) x
      rw [this, mul_inv_cancel_right]
      exact hn⟩
    have hcardC : Nat.card C = l := by rw [hC, Nat.card_zpowers, hoz]
    have hQ : Nat.card (G ⧸ C) = l ^ a := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup C
      rw [h, hcardC, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hl.pos this).symm
    have hih := ih (G ⧸ C) hQ
    have hle : frattiniSeriesOfAbstractGroup G l a ≤ C := by
      have := frattiniSeriesOfAbstractGroup_map l (QuotientGroup.mk' C) a
      rw [hih, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
      exact this
    rw [eq_bot_iff, frattiniSeriesOfAbstractGroup]
    apply Subgroup.normalClosure_le_normal
    rintro x (⟨y, hy, rfl⟩ | ⟨b, hb, c, hc, rfl⟩)
    · have h1 : orderOf y ∣ l := by
        rw [← hcardC]; exact Subgroup.orderOf_dvd_natCard C (hle hy)
      exact (orderOf_dvd_iff_pow_eq_one.mp h1 : y ^ l = 1)
    · have hbc : b * c = c * b := (Subgroup.mem_center_iff.mp (hCc (hle hc)) b)
      show b * c * b⁻¹ * c⁻¹ = 1
      rw [hbc, mul_inv_cancel_right, mul_inv_cancel]

end AbstractGroupFrattiniSeries
end G
end PadicSections

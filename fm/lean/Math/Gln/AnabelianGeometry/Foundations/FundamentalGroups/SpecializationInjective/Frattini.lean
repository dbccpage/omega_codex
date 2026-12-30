import Mathlib

namespace PadicSections
namespace G

def ClosedKernelFrattiniStep : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
  (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ g ∉ N ∧ ∃ a : ℕ, N.index = l ^ a) →
  ∀ K : Subgroup G, (∀ H : Subgroup G, IsOpen (H : Set G) → ∀ hKH : K ≤ H,
      ∀ f : H →* Multiplicative (ZMod l), IsOpen (f.ker : Set H) →
        ∀ (k : G) (hk : k ∈ K), f ⟨k, hKH hk⟩ = 1) → K = ⊥

theorem closed_kernel_frattini_step : ClosedKernelFrattiniStep := by
  intro l hl G _ _ _ hsep K hK
  have := Fact.mk hl
  rcases Subgroup.bot_or_exists_ne_one K with h | ⟨g, hgK, hg1⟩
  · exact h
  exfalso
  obtain ⟨N, hNn, hNo, hgN, a, ha⟩ := hsep g hg1
  have hcardP : Nat.card (G ⧸ N) = l ^ a := by rw [← Subgroup.index_eq_card]; exact ha
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcardP]; exact pow_ne_zero _ hl.ne_zero)
  let Kb : Subgroup (G ⧸ N) := K.map (QuotientGroup.mk' N)
  have hKbdvd : Nat.card Kb ∣ l ^ a := hcardP ▸ Subgroup.card_subgroup_dvd_card Kb
  obtain ⟨b, -, hKbc⟩ := (Nat.dvd_prime_pow hl).1 hKbdvd
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hm : (QuotientGroup.mk' N g) ∈ Kb := ⟨g, hgK, rfl⟩
    rw [pow_zero, Subgroup.card_eq_one] at hKbc
    rw [hKbc, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm
    exact hgN hm
  obtain ⟨M', hM'⟩ := Sylow.exists_subgroup_card_pow_prime (G := Kb) l (n := b - 1)
    (by rw [hKbc]; exact pow_dvd_pow l (Nat.sub_le b 1))
  have hidx : M'.index = l := by
    have h1 := M'.card_mul_index
    rw [hM', hKbc] at h1
    have h2 : l ^ b = l ^ (b - 1) * l := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hb0)]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos _) h1
  have hmin : (Nat.card Kb).minFac = l := by rw [hKbc]; exact Nat.Prime.pow_minFac hl hb0
  have hM'n : M'.Normal := Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)
  have hQc : Nat.card (Kb ⧸ M') = l := by rw [← Subgroup.index_eq_card]; exact hidx
  have : IsCyclic (Kb ⧸ M') := isCyclic_of_prime_card hQc
  let e : (Kb ⧸ M') ≃* Multiplicative (ZMod l) :=
    mulEquivOfCyclicCardEq (by rw [hQc]; exact (Nat.card_zmod l).symm)
  let H : Subgroup G := Kb.comap (QuotientGroup.mk' N)
  have hKH : K ≤ H := fun k hk => ⟨k, hk, rfl⟩
  have hNH : N ≤ H := fun x hx => by
    show QuotientGroup.mk' N x ∈ Kb
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact Kb.one_mem
  have hHo : IsOpen (H : Set G) := Subgroup.isOpen_mono hNH hNo
  let φ : H →* Kb := ((QuotientGroup.mk' N).comp H.subtype).codRestrict Kb (fun x => x.2)
  let f : H →* Multiplicative (ZMod l) := e.toMonoidHom.comp ((QuotientGroup.mk' M').comp φ)
  have hfo : IsOpen (f.ker : Set H) := by
    refine Subgroup.isOpen_mono (H₁ := N.subgroupOf H) ?_ ?_
    · intro x hx
      rw [MonoidHom.mem_ker]
      have hφ : φ x = 1 := Subtype.ext (by
        show QuotientGroup.mk' N (x : G) = 1
        rw [QuotientGroup.mk'_apply]
        exact (QuotientGroup.eq_one_iff _).2 hx)
      simp [f, hφ]
    · exact hNo.preimage continuous_subtype_val
  have hM'top : M' ≠ ⊤ := by
    intro h; rw [h, Subgroup.index_top] at hidx; exact hl.one_lt.ne hidx
  obtain ⟨x, hx⟩ : ∃ x : Kb, x ∉ M' := by
    by_contra h; push Not at h; exact hM'top (eq_top_iff.2 fun y _ => h y)
  obtain ⟨k, hk, hkx⟩ := x.2
  have hfk := hK H hHo hKH f hfo k hk
  have hφ : φ ⟨k, hKH hk⟩ = x := Subtype.ext hkx
  have h1 : e (QuotientGroup.mk' M' x) = 1 := by
    have : f ⟨k, hKH hk⟩ = e (QuotientGroup.mk' M' (φ ⟨k, hKH hk⟩)) := rfl
    rw [this, hφ] at hfk; exact hfk
  apply hx
  have h2 : (QuotientGroup.mk' M' x : Kb ⧸ M') = 1 := e.injective (by rw [h1, map_one])
  rw [QuotientGroup.mk'_apply] at h2
  exact (QuotientGroup.eq_one_iff x).1 h2

end G
end PadicSections

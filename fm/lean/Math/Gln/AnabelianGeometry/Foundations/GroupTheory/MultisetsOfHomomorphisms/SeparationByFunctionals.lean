import Mathlib

namespace PadicSections.G.FreeT2Sep

open scoped BigOperators

theorem hom_eq_of_agree {r : ℕ} (hr : r.Prime) {P : Type*} [Group P] [Fintype P]
    (f g : P →* Multiplicative (ZMod r)) (Z : Finset P) (hZ : ∀ y ∈ Z, f y = g y)
    (hcard : Fintype.card P < Z.card * r) : f = g := by
  haveI : NeZero r := ⟨hr.ne_zero⟩
  set h := f / g with hh
  have hker : ∀ y ∈ Z, y ∈ h.ker := by
    intro y hy
    rw [MonoidHom.mem_ker, hh, MonoidHom.div_apply, hZ y hy, div_self']
  have hdvd : Nat.card h.range ∣ r := by
    have := Subgroup.card_subgroup_dvd_card h.range
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  rcases (Nat.dvd_prime hr).1 hdvd with h1 | h1
  · have h2 : h.range = ⊥ := Subgroup.card_eq_one.1 h1
    have h3 : h = 1 := MonoidHom.range_eq_bot_iff.1 h2
    exact div_eq_one.1 h3
  · exfalso
    have hm := Subgroup.card_mul_index h.ker
    rw [Subgroup.index_ker, h1, Nat.card_eq_fintype_card (α := P)] at hm
    have hle : Z.card ≤ Nat.card h.ker := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_mono (Set.toFinite _) (fun y hy => hker y hy)
    have := Nat.mul_le_mul_right r hle
    omega

theorem exists_avoid {r : ℕ} (hr : r.Prime) {A : Type*} [AddCommGroup A] [Module (ZMod r) A]
    [Finite A] (S : Finset A) (hS : S.card < r) (hne : ∀ c ∈ S, c ≠ 0) :
    ∃ be : A →ₗ[ZMod r] ZMod r, ∀ c ∈ S, be c ≠ 0 := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  rcases S.eq_empty_or_nonempty with hSe | ⟨c0, hc0⟩
  · exact ⟨0, by simp [hSe]⟩
  haveI : Finite (A →ₗ[ZMod r] ZMod r) :=
    Finite.of_injective (fun f : A →ₗ[ZMod r] ZMod r => (f : A → ZMod r)) DFunLike.coe_injective
  letI : Fintype (A →ₗ[ZMod r] ZMod r) := Fintype.ofFinite _
  have hk : ∀ c ∈ S, (Finset.univ.filter (fun φ : A →ₗ[ZMod r] ZMod r => φ c = 0)).card * r
      = Fintype.card (A →ₗ[ZMod r] ZMod r) := by
    intro c hc
    let ev : (A →ₗ[ZMod r] ZMod r) →+ ZMod r :=
      { toFun := fun φ => φ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
    obtain ⟨φ0, hφ0⟩ := Module.Projective.exists_dual_eq_one (ZMod r) (hne c hc)
    have hsurj : Function.Surjective ev := fun t => ⟨t • φ0, by simp [ev, hφ0]⟩
    have hm := AddSubgroup.card_mul_index ev.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top,
      Nat.card_zmod, Nat.card_eq_fintype_card (α := A →ₗ[ZMod r] ZMod r)] at hm
    rw [← hm]
    congr 1
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun φ => by simp [ev, AddMonoidHom.mem_ker])
  set k := (Finset.univ.filter (fun φ : A →ₗ[ZMod r] ZMod r => φ c0 = 0)).card with hkdef
  have hkc : ∀ c ∈ S, (Finset.univ.filter (fun φ : A →ₗ[ZMod r] ZMod r => φ c = 0)).card = k :=
    fun c hc => Nat.eq_of_mul_eq_mul_right hr.pos ((hk c hc).trans (hk c0 hc0).symm)
  have hkpos : 0 < k := Finset.card_pos.2 ⟨0, by simp⟩
  have hbad : (S.biUnion fun c => Finset.univ.filter
      (fun φ : A →ₗ[ZMod r] ZMod r => φ c = 0)).card < Fintype.card (A →ₗ[ZMod r] ZMod r) := by
    calc _ ≤ ∑ c ∈ S, (Finset.univ.filter (fun φ : A →ₗ[ZMod r] ZMod r => φ c = 0)).card :=
          Finset.card_biUnion_le
      _ = ∑ _c ∈ S, k := Finset.sum_congr rfl hkc
      _ = S.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ < r * k := Nat.mul_lt_mul_of_pos_right hS hkpos
      _ = _ := by rw [← hk c0 hc0, mul_comm]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ ∉ S.biUnion fun c => Finset.univ.filter
      (fun φ : A →ₗ[ZMod r] ZMod r => φ c = 0) := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (s := Finset.univ) (fun φ _ => hall φ)
    rw [Finset.card_univ] at this
    omega
  exact ⟨φ, fun c hc h0 => hφ (Finset.mem_biUnion.2 ⟨c, hc, by simp [h0]⟩)⟩

theorem sep {r : ℕ} (hr : r.Prime) {A : Type*} [AddCommGroup A] [Module (ZMod r) A] [Finite A]
    (M N : Multiset A) (hMN : Multiset.card M + Multiset.card N ≤ r)
    (h : ∀ be : A →ₗ[ZMod r] ZMod r, M.map be = N.map be) : M = N := by
  classical
  ext a
  by_cases ha : a ∈ M + N
  · set S := ((M + N).toFinset.erase a).image (fun b => b - a) with hSdef
    have hS : S.card < r := by
      calc S.card ≤ ((M + N).toFinset.erase a).card := Finset.card_image_le
        _ < (M + N).toFinset.card := Finset.card_erase_lt_of_mem (Multiset.mem_toFinset.2 ha)
        _ ≤ Multiset.card (M + N) := Multiset.toFinset_card_le _
        _ ≤ r := by rw [Multiset.card_add]; exact hMN
    have hne : ∀ c ∈ S, c ≠ 0 := by
      intro c hc
      simp only [hSdef, Finset.mem_image, Finset.mem_erase] at hc
      obtain ⟨b, ⟨hba, _⟩, rfl⟩ := hc
      exact sub_ne_zero.2 hba
    obtain ⟨be, hbe⟩ := exists_avoid hr S hS hne
    have key : ∀ x ∈ M + N, (be a = be x ↔ a = x) := by
      intro x hx
      constructor
      · intro hx'
        by_contra hax
        have hmem : x - a ∈ S := Finset.mem_image.2
          ⟨x, Finset.mem_erase.2 ⟨Ne.symm hax, Multiset.mem_toFinset.2 hx⟩, rfl⟩
        exact hbe _ hmem (by rw [map_sub, hx', sub_self])
      · rintro rfl
        rfl
    have hM : Multiset.count a M = Multiset.count (be a) (M.map be) := by
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      apply Multiset.filter_congr
      intro x hx
      exact (key x (Multiset.mem_add.2 (Or.inl hx))).symm
    have hN : Multiset.count a N = Multiset.count (be a) (N.map be) := by
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      apply Multiset.filter_congr
      intro x hx
      exact (key x (Multiset.mem_add.2 (Or.inr hx))).symm
    rw [hM, hN, h be]
  · rw [Multiset.count_eq_zero.2 (fun h' => ha (Multiset.mem_add.2 (Or.inl h'))),
      Multiset.count_eq_zero.2 (fun h' => ha (Multiset.mem_add.2 (Or.inr h')))]

end PadicSections.G.FreeT2Sep

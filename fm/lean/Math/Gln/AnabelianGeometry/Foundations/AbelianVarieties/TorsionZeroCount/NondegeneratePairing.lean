import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace NondegeneratePairingCardBound

theorem card_le {X G L : Type} [Finite X] [AddCommGroup G] [Finite G] [Field L]
    (Φ : X → (Multiplicative G →* L)) (hΦ : Function.Injective Φ) : Nat.card X ≤ Nat.card G := by
  have li := (linearIndependent_monoidHom (Multiplicative G) L).comp Φ hΦ
  haveI := Fintype.ofFinite X
  haveI := Fintype.ofFinite G
  have h := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa using h


theorem cnt {M L : Type} [AddCommGroup M] [Field L] (Λ Tm S : AddSubgroup M) (hΛS : Λ ≤ S)
    (hST : S ≤ Tm) [hfin : Finite (Tm ⧸ Λ.addSubgroupOf Tm)] (e : M → M → L)
    (hadd1 : ∀ a ∈ Tm, ∀ a' ∈ Tm, ∀ b ∈ Tm, e (a + a') b = e a b * e a' b)
    (hadd2 : ∀ a ∈ Tm, ∀ b ∈ Tm, ∀ b' ∈ Tm, e a (b + b') = e a b * e a b')
    (hΛ1 : ∀ y ∈ Λ, ∀ b ∈ Tm, e y b = 1)
    (hne : ∀ a ∈ Tm, ∀ b ∈ Tm, e a b ≠ 0)
    (hnd : ∀ a ∈ Tm, (∀ h ∈ S, e h a = 1) → a ∈ Λ) : Tm ≤ S := by
  have hΛT : Λ ≤ Tm := hΛS.trans hST
  set Λ' := Λ.addSubgroupOf Tm with hΛ'
  set Q := Tm ⧸ Λ'
  let mk : Tm →+ Q := QuotientAddGroup.mk' Λ'
  have hmk : ∀ u : Tm, mk u = 0 ↔ (u : M) ∈ Λ := fun u => by
    show (QuotientAddGroup.mk u : Q) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  let S' : AddSubgroup Q := (S.addSubgroupOf Tm).map mk
  let rep : Q → Tm := fun q => Quotient.out q
  have hrep : ∀ q, mk (rep q) = q := fun q => Quotient.out_eq q
  have hrepadd : ∀ q q', ((rep (q + q') : M) - rep q - rep q') ∈ Λ := by
    intro q q'
    have : mk (rep (q + q') - rep q - rep q') = 0 := by
      rw [map_sub, map_sub, hrep, hrep, hrep]; abel
    exact (hmk _).1 this
  have hrep0 : (rep 0 : M) ∈ Λ := (hmk _).1 (hrep 0)
  have hT : ∀ q, (rep q : M) ∈ Tm := fun q => (rep q).2
  have hshift : ∀ a ∈ Tm, ∀ y ∈ Λ, ∀ b ∈ Tm, e (a + y) b = e a b := by
    intro a ha y hy b hb
    rw [hadd1 a ha y (hΛT hy) b hb, hΛ1 y hy b hb, mul_one]
  let Φ : Q → (Multiplicative S' →* L) := fun q =>
    { toFun := fun s => e (rep (Multiplicative.toAdd s : S') : M) (rep q)
      map_one' := by
        show e (rep ((0 : S') : Q) : M) _ = 1
        exact hΛ1 _ hrep0 _ (hT q)
      map_mul' := by
        intro s s'
        show e (rep (((Multiplicative.toAdd s : S') : Q) + (Multiplicative.toAdd s' : S')) : M) _ = _
        set a := ((Multiplicative.toAdd s : S') : Q)
        set a' := ((Multiplicative.toAdd s' : S') : Q)
        have e1 : (rep (a + a') : M) = ((rep a : M) + rep a') + ((rep (a + a') : M) - rep a - rep a') := by
          abel
        rw [e1, hshift _ (Tm.add_mem (hT a) (hT a')) _ (hrepadd a a') _ (hT q),
          hadd1 _ (hT a) _ (hT a') _ (hT q)] }
  have hΦ : Function.Injective Φ := by
    intro q q' hqq
    have key : ∀ s : S', e (rep (s : Q) : M) (rep q) = e (rep (s : Q) : M) (rep q') := fun s =>
      DFunLike.congr_fun hqq (Multiplicative.ofAdd s)
    have hamem : (rep q : M) - rep q' ∈ Tm := Tm.sub_mem (hT q) (hT q')
    have hΛa : (rep q : M) - rep q' ∈ Λ := by
      apply hnd _ hamem
      intro h hh
      have hhT : h ∈ Tm := hST hh
      let s : S' := ⟨mk ⟨h, hhT⟩, ⟨⟨h, hhT⟩, (AddSubgroup.mem_addSubgroupOf).2 hh, rfl⟩⟩
      have hrs : (rep (s : Q) : M) - h ∈ Λ := by
        have : mk (rep (s : Q) - ⟨h, hhT⟩) = 0 := by rw [map_sub, hrep]; exact sub_self _
        exact (hmk _).1 this
      have e2 : (rep (s : Q) : M) = h + ((rep (s : Q) : M) - h) := by abel
      have k1 := key s
      rw [e2, hshift h hhT _ hrs _ (hT q), hshift h hhT _ hrs _ (hT q')] at k1
      have e3 : (rep q : M) = ((rep q : M) - rep q') + rep q' := by abel
      rw [e3, hadd2 h hhT _ hamem _ (hT q')] at k1
      have hn := hne h hhT _ (hT q')
      calc e h ((rep q : M) - rep q') = e h ((rep q : M) - rep q') * e h (rep q') / e h (rep q') := by
            field_simp
        _ = 1 := by rw [k1, div_self hn]
    rw [← hrep q, ← hrep q']
    exact (QuotientAddGroup.eq).2 ((AddSubgroup.mem_addSubgroupOf).2 (by
      have := Λ.neg_mem hΛa
      simpa [neg_sub, sub_eq_neg_add] using this))
  have hc := card_le Φ hΦ
  have hc' : Nat.card S' = Nat.card Q := le_antisymm (Nat.card_mono (Set.toFinite _) (Set.subset_univ _) |>.trans_eq (Nat.card_univ)) hc
  have htop : S' = ⊤ := AddSubgroup.eq_top_of_card_eq S' hc'
  intro a ha
  have hq : mk ⟨a, ha⟩ ∈ S' := by rw [htop]; trivial
  obtain ⟨b, hb, hbe⟩ := hq
  have hab : (a : M) - b ∈ Λ := by
    have : mk (⟨a, ha⟩ - b) = 0 := by rw [map_sub, hbe, sub_self]
    exact (hmk _).1 this
  have e4 : a = (a - b) + b := by abel
  rw [e4]
  exact S.add_mem (hΛS hab) ((AddSubgroup.mem_addSubgroupOf).1 hb)

end NondegeneratePairingCardBound

end PadicSections.G.Mv

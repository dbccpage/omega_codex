import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part09
import Mathlib.GroupTheory.OrderOfElement
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem mem_and_eq_one_of_mem_cl_singleton {A : Type} [Group A] {Th : Subgroup G} (hT : IsClosed (Th : Set G)) {χ : G → A}
    (h : IsContinuousHomOn₂ Th χ) {m : G} (hm : m ∈ Th) (h1 : χ m = 1) : ∀ u ∈ cl ({m} : Set G), u ∈ Th ∧ χ u = 1 := by
  have one : χ 1 = 1 := by
    have := h.1 1 Th.one_mem 1 Th.one_mem
    rw [one_mul] at this
    exact left_eq_mul.1 this
  let K : Subgroup Th :=
    { carrier := {x : Th | χ x = 1}
      one_mem' := one
      mul_mem' := fun {a b} ha hb => by
        have ha : χ a = 1 := ha
        have hb : χ b = 1 := hb
        show χ ((a : G) * b) = 1
        rw [h.1 _ a.2 _ b.2, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        have ha : χ a = 1 := ha
        show χ ((a : G)⁻¹) = 1
        have := h.1 _ a.2 _ (Th.inv_mem a.2)
        rw [mul_inv_cancel, one, ha, one_mul] at this
        exact this.symm }
  have hK : IsClosed (K : Set Th) := K.isClosed_of_isOpen h.2
  have hK' : IsClosed ((K.map Th.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hT.isClosedEmbedding_subtypeVal.isClosedMap _ hK
  have hle : cl ({m} : Set G) ≤ K.map Th.subtype := by
    apply Subgroup.topologicalClosure_minimal _ _ hK'
    rw [Subgroup.closure_le, Set.singleton_subset_iff]
    exact ⟨⟨m, hm⟩, h1, rfl⟩
  intro u hu
  obtain ⟨x, hx, rfl⟩ := hle hu
  exact ⟨x.2, hx⟩
end

private theorem zn_eq_one_of_pow_eq_one_of_coprime {N l : ℕ} (hl : l.Coprime N) {x : MultiplicativeZMod N} (h : x ^ l = 1) : x = 1 := by
  have h1 : orderOf x ∣ l := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf x ∣ N := by
    apply orderOf_dvd_of_pow_eq_one
    apply Multiplicative.toAdd.injective
    simp
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hl h1 h2)

private theorem prod_ite_ofAdd_ne_one {D : Type} [Fintype D] {a : ℕ} (ha : a ≠ 0) (p : D → Prop) (i : D) (hi : p i) :
    (∏ d, (if p d then Multiplicative.ofAdd ((a : ℕ) : ZMod (a * Fintype.card D + 1)) else 1 :
      MultiplicativeZMod (a * Fintype.card D + 1))) ≠ 1 := by
  intro h
  rw [← Finset.prod_filter, Finset.prod_const] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2
  have k1 : 0 < (Finset.univ.filter p).card := Finset.card_pos.2 ⟨i, by simp [hi]⟩
  have k2 : (Finset.univ.filter p).card ≤ Fintype.card D := Finset.card_le_univ _
  have k3 := Nat.le_of_dvd (Nat.mul_pos k1 (Nat.pos_of_ne_zero ha)) h2
  have k4 := Nat.mul_le_mul_left a k2
  rw [mul_comm _ a] at k3
  omega

theorem count_step (hA1 : A1) (hA3 : A3) (G1 G Q : ProfiniteGrp.{0}) (A : Type) [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (J S D : Type) [Fintype J] [Fintype S] [Fintype D]
    (P Th Γ : Subgroup G) (y : J → G) (j0 : J) (m : G) (c : Option S → G) (r rs : D → G)
    (pr : G →ₜ* Q) (π : Subgroup Q) (v : G →ₜ* A) (ρ : A →ₜ* G)
    (T1 : Subgroup G1) (m1 : G1) (c1 : Option S → G1) (r1 : D → G1) (Z1 : Set G1) (e : G1 → G) (pw : G → G)
    (hB : Base P Th Γ y) (hS : Spl P Th m c pr π v ρ) (hR : Rel Th m c r {z | ∃ j ≠ j0, SubgroupGeneratorCondition P Th y j z})
    (hr : ∀ i, SubgroupGeneratorCondition P Th y j0 (r i))
    (hR1 : Rel T1 m1 c1 r1 Z1) (he : ContinuousOn e T1) (heT : ∀ a ∈ T1, e a ∈ Th)
    (hem : ∀ a ∈ T1, ∀ b ∈ T1, e (a * b) = e a * e b)
    (hpw : ∀ g ∈ Th, pw g ∈ Th)
    (hl : ∀ N : ℕ, 0 < N → ∃ l : ℕ, l.Coprime N ∧ ∀ χ : G → MultiplicativeZMod N, IsContinuousHomOn₂ Th χ → ∀ g ∈ Th, χ (pw g) = χ g ^ l)
    (hm : IsConjugateIn Th (e m1) (pw m)) (hc : ∀ x, ∃ u ∈ cl {m}, IsConjugateIn Th (e (c1 x)) (pw (c x) * u))
    (hZ : ∀ z ∈ Z1, ∃ j ≠ j0, ∃ z', SubgroupGeneratorCondition P Th y j z' ∧ e z = pw z')
    (hrs : ∀ i, SubgroupGeneratorCondition P Th y j0 (rs i) ∧ e (r1 i) = pw (rs i))
    (W : OpenNormalSubgroup G) (i : D) : ∃ i', IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) (r i') (rs i) := by
  by_contra hno
  rw [not_exists] at hno
  have ha : W.toSubgroup.relIndex (Th ⊓ P) ≠ 0 := by
    have : Finite (G ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen'
    have : W.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.FiniteIndex.index_ne_zero (H := W.toSubgroup.subgroupOf (Th ⊓ P))
  have hcnt := prod_ite_ofAdd_ne_one ha (fun d => IsConjugateIn (Th ⊔ (P ⊓ W.toSubgroup)) (rs d) (rs i)) i
    ⟨1, Subgroup.one_mem _, by simp⟩
  have hN : 0 < W.toSubgroup.relIndex (Th ⊓ P) * Fintype.card D + 1 := Nat.succ_pos _
  generalize W.toSubgroup.relIndex (Th ⊓ P) * Fintype.card D + 1 = N at hcnt hN
  obtain ⟨θ, t1, t2, t3⟩ := hA1 G J P Th Γ y j0 (rs i) W N hB (hrs i).1 hN
  obtain ⟨χ, c1h, c2, c3, -⟩ := hA3 G Q A S P Th m c pr π v ρ N θ hN hB.cT hR.1 hR.2.1 hS t1 t2
  obtain ⟨l, hlc, hlp⟩ := hl N hN
  have hlp := hlp χ c1h
  have kill := mem_and_eq_one_of_mem_cl_singleton hB.cT c1h hR.1 c3
  have cj : ∀ a b, b ∈ Th → IsConjugateIn Th a b → χ a = χ b := by
    rintro a b hb ⟨g, hg, rfl⟩
    exact isContinuousHomOn_map_conj c1h hg hb
  have kz : ∀ j ≠ j0, ∀ z, SubgroupGeneratorCondition P Th y j z → χ z = 1 := by
    intro j hj z hz
    rw [c2 z (hB.mem_inf_of_subgroupGeneratorCondition hz), t3 j z hz, if_neg]
    exact fun h => hj (hB.index_eq_of_cj_sup_inf _ (hrs i).1 hz h)
  have E1 := hR.2.2.2.2 N χ hN c1h c3 (by rintro z ⟨j, hj, hz⟩; exact kz j hj z hz)
  have r1' : ∀ d, χ (r d) = 1 := fun d => by
    rw [c2 _ (hB.mem_inf_of_subgroupGeneratorCondition (hr d)), t3 j0 _ (hr d), if_neg (hno d)]
  simp only [r1', Finset.prod_const_one, mul_one] at E1
  have H1 : IsContinuousHomOn₂ T1 (fun g => χ (e g)) := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · show χ (e (a * b)) = χ (e a) * χ (e b)
      rw [hem a ha b hb, c1h.1 _ (heT a ha) _ (heT b hb)]
    · have hcont : Continuous (fun x : T1 => (⟨e x, heT x x.2⟩ : Th)) :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 he) _
      exact c1h.2.preimage hcont
  have E2 := hR1.2.2.2.2 N (fun g => χ (e g)) hN H1
    (by
      show χ (e m1) = 1
      rw [cj _ _ (hpw m hR.1) hm, hlp m hR.1, c3, one_pow])
    (by
      intro z hz
      obtain ⟨j, hj, z', hz', hez⟩ := hZ z hz
      show χ (e z) = 1
      rw [hez, hlp z' hz'.1, kz j hj z' hz', one_pow])
  have e1 : ∀ x, χ (e (c1 x)) = χ (c x) ^ l := fun x => by
    obtain ⟨u, hu, hx⟩ := hc x
    obtain ⟨u1, u2⟩ := kill u hu
    have hp := hpw _ (hR.2.1 x)
    rw [cj _ _ (Th.mul_mem hp u1) hx, c1h.1 _ hp _ u1, u2, mul_one, hlp _ (hR.2.1 x)]
  have e2 : ∀ d, χ (e (r1 d)) = χ (rs d) ^ l := fun d => by
    rw [(hrs d).2, hlp _ (hrs d).1.1]
  simp only [e1, e2, Finset.prod_pow, E1, one_pow, one_mul] at E2
  apply hcnt
  refine Eq.trans (Finset.prod_congr rfl fun d _ => ?_) (zn_eq_one_of_pow_eq_one_of_coprime hlc E2)
  rw [c2 _ (hB.mem_inf_of_subgroupGeneratorCondition (hrs d).1), t3 j0 _ (hrs d).1]
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

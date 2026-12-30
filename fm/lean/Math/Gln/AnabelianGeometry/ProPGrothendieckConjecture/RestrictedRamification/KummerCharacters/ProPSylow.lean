import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Subgroup
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]
variable (p) in
def isProPSubgroup (P : Subgroup G) : Prop := ∀ g ∈ P, ∀ V : OpenNormalSubgroup G, ∃ n, g ^ p ^ n ∈ V
variable {P W : Subgroup G} {x y z : G}

theorem exists_character_separating_of_notMem_closure_zpowers (hP : isProPSubgroup p P) (hx : x ∈ P) (hy : y ∈ P) (h : y ∉ (zpowers x).topologicalClosure) :
    ∃ U : OpenSubgroup G, ∃ l ∈ ContinuousCharactersModN p U, ∃ (a : x ∈ U) (b : y ∈ U), l ⟨x, a⟩ = 1 ∧ l ⟨y, b⟩ ≠ 1 := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((zpowers x).isClosed_topologicalClosure.isOpen_compl.preimage (continuous_const_mul y)) (by rw [Set.mem_preimage, mul_one]; exact h)
  let q := QuotientGroup.mk' V.toSubgroup
  let D := Subgroup.closure {q x, q y}
  have a : q x ∈ D := Subgroup.subset_closure (by simp)
  have b : q y ∈ D := Subgroup.subset_closure (by simp)
  have hD : IsPGroup p D := IsPGroup.to_le (H := D) (K := P.map q) (by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨n, hn⟩ := hP g hg V
    exact ⟨n, Subtype.ext ((map_pow q g _).symm.trans ((QuotientGroup.eq_one_iff _).2 hn))⟩)
    ((closure_le _).2 (by rintro _ (rfl | rfl); exacts [⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩]))
  have : ¬ ∀ l : D →* Multiplicative (ZMod p), (∀ t ∈ zpowers (⟨_, a⟩ : D), l t = 1) → l = 1 := fun H => by
    obtain ⟨n, hn⟩ := (CuspidalExtension.subgroup_eq_top_of_characters_zmod_trivial hD _ H).ge (mem_top ⟨_, b⟩)
    have e : q (x ^ n) = q y := by rw [map_zpow]; exact congrArg Subtype.val hn
    refine hV (QuotientGroup.eq.1 e.symm) ?_
    simp only [mul_inv_cancel_left]; exact le_topologicalClosure _ (zpow_mem_zpowers x n)
  push Not at this
  obtain ⟨l, l1, l2⟩ := this
  have v : V.toSubgroup ≤ D.comap q := fun t k => by
    rw [mem_comap, show q t = 1 from (QuotientGroup.eq_one_iff t).2 k]; exact one_mem _
  refine ⟨⟨_, isOpen_mono v V.isOpen⟩, l.comp (q.subgroupComap D), isOpen_mono (H₁ := V.toSubgroup.subgroupOf _) (fun t k => ?_)
    (V.isOpen.preimage continuous_subtype_val), a, b, l1 _ (mem_zpowers _), fun e => l2 (MonoidHom.eq_of_eqOn_dense closure_closure_coe_preimage ?_)⟩
  · exact (congrArg l (Subtype.ext ((QuotientGroup.eq_one_iff (N := V.toSubgroup) t.1).2 k))).trans l.map_one
  · rintro ⟨_, _⟩ (rfl | rfl)
    exacts [l1 _ (mem_zpowers _), e]

omit [Fact p.Prime] [Pf G] in
theorem comp_mem_continuousCharactersModN {H : Type} [Group H] [TopologicalSpace H] (i : H →* G) (hi : Continuous i) {l} (h : l ∈ ContinuousCharactersModN p G) : l.comp i ∈ ContinuousCharactersModN p H :=
  IsOpen.preimage hi h

theorem mul_mem_continuousCharactersModN {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {l l'} (h : l ∈ ContinuousCharactersModN p H) (h' : l' ∈ ContinuousCharactersModN p H) : l * l' ∈ ContinuousCharactersModN p H :=
  isOpen_mono (H₁ := l.ker ⊓ l'.ker) (fun t k => by rw [MonoidHom.mem_ker, MonoidHom.mul_apply, k.1, k.2, mul_one]) (IsOpen.inter h h')

theorem mem_closure_zpowers_or_mem_closure_zpowers (T : Tr p W) (hP : isProPSubgroup p P) (hW : P ≤ W) (hx : x ∈ P) (hy : y ∈ P) (h : Commute x y ∨ x ^ p = y ^ p) :
    y ∈ (zpowers x).topologicalClosure ∨ x ∈ (zpowers y).topologicalClosure := by
  by_contra H
  push Not at H
  obtain ⟨U, l, hl, a, b, l1, l2⟩ := exists_character_separating_of_notMem_closure_zpowers hP hx hy H.1
  obtain ⟨U', l', hl', b', a', l3, l4⟩ := exists_character_separating_of_notMem_closure_zpowers hP hy hx H.2
  let i : ↥(U ⊓ U') →* U := inclusion (H := (U ⊓ U').toSubgroup) inf_le_left
  let i' : ↥(U ⊓ U') →* U' := inclusion (H := (U ⊓ U').toSubgroup) inf_le_right
  have m : l.comp i ∈ ContinuousCharactersModN p _ := comp_mem_continuousCharactersModN i (continuous_subtype_val.subtype_mk _) hl
  have m' : l'.comp i' ∈ ContinuousCharactersModN p _ := comp_mem_continuousCharactersModN i' (continuous_subtype_val.subtype_mk _) hl'
  rcases h with h | h
  · exact l2 ((T _ _ m' _ m ⟨x, a, a'⟩ ⟨y, b, b'⟩ (hW hx) (hW hy) l4).2 (Subtype.ext h) l3)
  · refine l2 (((T _ _ (mul_mem_continuousCharactersModN (H := (U ⊓ U').toSubgroup) m m') _ m ⟨x, a, a'⟩ ⟨y, b, b'⟩ (hW hx) (hW hy) ?_).1 (.inr ?_) (Subtype.ext h)).symm.trans l1)
    · exact fun e => l4 ((one_mul _).symm.trans ((congrArg (· * l' ⟨x, a'⟩) l1).symm.trans e))
    · exact fun e => l2 ((mul_one _).symm.trans ((congrArg (l ⟨y, b⟩ * ·) l3).symm.trans e))

theorem eq_one_of_pow_eq_one_of_isProPSubgroup (T : Tr p W) (hP : isProPSubgroup p P) (hW : P ≤ W) (hx : x ∈ P) (h : x ^ p = 1) : x = 1 := by
  by_contra H
  obtain ⟨U, l, hl, a, b, l1, l2⟩ := exists_character_separating_of_notMem_closure_zpowers hP (one_mem P) hx fun k => H (by
    have := topologicalClosure_minimal (zpowers (1 : G)) (t := ⊥) (by simp) (by simp) k
    simpa using this)
  exact l2 (((T U l hl l hl ⟨x, b⟩ 1 (hW hx) (one_mem W) l2).1 (.inl rfl) (Subtype.ext (by simpa using h))).trans l.map_one)

omit [Fact p.Prime] in
theorem commute_of_mem_closure_zpowers (h : Commute x z) (k : y ∈ (zpowers x).topologicalClosure) : Commute y z :=
  (mem_centralizer_singleton_iff.1 (topologicalClosure_minimal _ (t := centralizer {z})
    (zpowers_le.2 (mem_centralizer_singleton_iff.2 h)) (Set.isClosed_centralizer _) k) :)

theorem eq_of_pow_prime_pow_eq_of_isProPSubgroup (T : Tr p W) (hP : isProPSubgroup p P) (hW : P ≤ W) (n : ℕ) (hx : x ∈ P) (hy : y ∈ P) (h : x ^ p ^ n = y ^ p ^ n) : x = y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine ih ?_
    rw [pow_succ, pow_mul, pow_mul] at h
    have a := pow_mem hx (p ^ n)
    have b := pow_mem hy (p ^ n)
    have c : Commute (x ^ p ^ n) (y ^ p ^ n) := (mem_closure_zpowers_or_mem_closure_zpowers T hP hW a b (.inr h)).elim (fun k => (commute_of_mem_closure_zpowers (.refl _) k).symm) (commute_of_mem_closure_zpowers (.refl _))
    exact mul_inv_eq_one.1 (eq_one_of_pow_eq_one_of_isProPSubgroup T hP hW (mul_mem a (inv_mem b)) (by rw [c.inv_right.mul_pow, inv_pow, h, mul_inv_cancel]))

theorem commute_trans_of_isProPSubgroup (T : Tr p W) (hP : isProPSubgroup p P) (hW : P ≤ W) (hz : z ∈ P) (z1 : z ≠ 1) (hx : x ∈ P) (hy : y ∈ P) (h : Commute z x) (h' : Commute z y) : Commute x y := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := z)) z1.symm
  obtain ⟨n, hn⟩ := hP x hx V
  rcases mem_closure_zpowers_or_mem_closure_zpowers T hP hW hz (pow_mem hx (p ^ n)) (.inl (h.pow_right _)) with k | k
  · have := eq_of_pow_prime_pow_eq_of_isProPSubgroup T hP hW n (mul_mem (mul_mem hy hx) (inv_mem hy)) hx (by rw [conj_pow, ← (commute_of_mem_closure_zpowers h' k).eq, mul_inv_cancel_right])
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  · exact (hV (topologicalClosure_minimal _ (t := V.toSubgroup) (zpowers_le.2 hn) V.toOpenSubgroup.isClosed k) rfl).elim

theorem sylow_exists_proP_subgroup_le_with_same_image {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (ρ : G →* Q) (hρ : IsOpen (ρ.ker : Set G)) (C : Subgroup G) (hC : IsClosed (C : Set G))
    (hz : z ∈ C) (zp : isProPSubgroup p (zpowers z)) : ∃ P ≤ C, z ∈ P ∧ isProPSubgroup p P ∧ ∀ g ∈ C, ∃ h ∈ P, ρ h = ρ g := by
  let S : Set (Subgroup G) := {P | P ≤ C ∧ IsClosed (P : Set G) ∧ z ∈ P ∧ ∀ g ∈ C, ∃ h ∈ P, ρ h = ρ g}
  obtain ⟨P, -, ⟨a, b, c, d⟩, hm⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ) S (fun s hs ch y hy => ⟨sInf (α := Subgroup G) s,
    ⟨(sInf_le (α := Subgroup G) hy).trans (hs hy).1, (coe_sInf (G := G) s).symm ▸ isClosed_biInter fun i k => (hs k).2.1, mem_sInf.2 fun i k => (hs k).2.2.1, fun g hg => by
      have : Nonempty s := ⟨⟨y, hy⟩⟩
      have cl : ∀ i : s, IsClosed (((OrderDual.ofDual i.1 : Subgroup G) : Set G) ∩ (g⁻¹ * ·) ⁻¹' ρ.ker) := fun i =>
        (hs i.2).2.1.inter ((ρ.ker.isClosed_of_isOpen hρ).preimage (continuous_const_mul _))
      obtain ⟨h, k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun i j => (ch.total i.2 j.2).elim
        (fun e => ⟨j, Set.inter_subset_inter_left _ e, le_rfl⟩) fun e => ⟨i, le_rfl, Set.inter_subset_inter_left _ e⟩)
        (fun i => ((hs i.2).2.2.2 g hg).imp fun h k => ⟨k.1, by simp [k.2]⟩) (fun i => (cl i).isCompact) cl
      rw [Set.mem_iInter] at k
      exact ⟨h, mem_sInf.2 fun i m => (k ⟨i, m⟩).1, (inv_mul_eq_one.1 (by simpa using (k ⟨y, hy⟩).2)).symm⟩⟩,
    fun i k => sInf_le (α := Subgroup G) k⟩) C ⟨le_rfl, hC, hz, fun g k => ⟨g, k, rfl⟩⟩
  change Subgroup G at P
  refine ⟨P, a, c, fun g hg V => ?_, d⟩
  let q := QuotientGroup.mk' (V.toSubgroup.subgroupOf P)
  have : V.toSubgroup.FiniteIndex := V.toOpenSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨R, hR⟩ := IsPGroup.exists_le_sylow (p := p) (P := zpowers (q ⟨z, c⟩)) (by
    rintro ⟨_, k, rfl⟩
    obtain ⟨n, hn⟩ := zp _ (zpow_mem_zpowers z k) V
    refine ⟨n, Subtype.ext ?_⟩
    change (q _ ^ k) ^ p ^ n = 1
    rw [← map_zpow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hn)
  have o : IsOpen (R.comap q : Set P) := isOpen_mono (H₁ := V.toSubgroup.subgroupOf P) (fun t k => by
    rw [mem_comap, show q t = 1 from (QuotientGroup.eq_one_iff t).2 k]; exact one_mem _) (V.isOpen.preimage continuous_subtype_val)
  have t : R.comap q ⊔ (ρ.comp P.subtype).ker = ⊤ := by
    obtain ⟨n, hn⟩ := (hQ.to_subgroup (ρ.comp P.subtype).range).exists_card_eq
    refine index_eq_one.1 (Nat.eq_one_of_dvd_coprimes ((Fact.out : p.Prime).coprime_pow_of_not_dvd (m := n) R.not_dvd_index) ?_ ?_)
    · rw [← index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]; exact index_dvd_of_le le_sup_left
    · rw [← hn, ← index_ker]; exact index_dvd_of_le le_sup_right
  obtain ⟨h, k, rfl⟩ := hm (y := (R.comap q).map P.subtype) ⟨(map_subtype_le _).trans a, b.isClosedMap_subtype_val _ (isClosed_of_isOpen (G := P) _ o), ⟨⟨z, c⟩, hR (mem_zpowers _), rfl⟩,
    fun g hg => by
      obtain ⟨h, k, e⟩ := d g hg
      obtain ⟨u, hu, v, hv, r⟩ := mem_sup_of_normal_right.1 (t.ge (mem_top ⟨h, k⟩))
      exact ⟨u, ⟨u, hu, rfl⟩, by rw [← e, show h = u * v from (congrArg Subtype.val r).symm, map_mul, show ρ v = 1 from hv, mul_one]⟩⟩ (map_subtype_le _) hg
  obtain ⟨n, hn⟩ := R.isPGroup' ⟨_, k⟩
  exact ⟨n, (QuotientGroup.eq_one_iff (N := V.toSubgroup.subgroupOf P) (h ^ p ^ n)).1 ((map_pow q _ _).trans (congrArg Subtype.val hn))⟩
end ProPGrothendieck.RestrictedRamification

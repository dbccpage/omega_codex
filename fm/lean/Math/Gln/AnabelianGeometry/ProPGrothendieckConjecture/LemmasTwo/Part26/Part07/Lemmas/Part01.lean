import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G

theorem mulAut_pow_apply_mem_of_mapsTo {A : Type} [Group A] {B : Subgroup A} {φ : MulAut A} (h : ∀ b ∈ B, φ b ∈ B) (n : ℕ) : ∀ b ∈ B, (φ ^ n) b ∈ B := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih => intro b hb; rw [pow_succ, MulAut.mul_apply]; exact ih _ (h b hb)

theorem cm_a {A : Type} [Group A] (p : ℕ) [hp : Fact p.Prime] (B : Subgroup A) [hn : B.Normal] (φ : MulAut A) (m e : ℕ) (hm : ¬ p ∣ m)
    (h1 : φ ^ m = 1) (h : ∀ b ∈ B, φ b ∈ B) (hc : Nat.card B = p ^ e) (hi : ¬ p ∣ B.index) :
    ∃ K : Subgroup A, ∃ b ∈ B, (∀ k ∈ K, k ∈ B → k = 1) ∧ (∀ a, ∃ k ∈ K, a * k⁻¹ ∈ B) ∧ ∀ k ∈ K, b * φ k * b⁻¹ ∈ K := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ dvd_zero p)
  have hf : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm0, h1⟩
  let C := Subgroup.zpowers φ
  have hC : ∀ x : C, ∀ b ∈ B, x.1 b ∈ B := by
    rintro ⟨x, hx⟩ b hb
    obtain ⟨n, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 hx
    exact mulAut_pow_apply_mem_of_mapsTo h n b hb
  let i : A →* A ⋊[C.subtype] C := SemidirectProduct.inl
  have hj : Function.Injective i := SemidirectProduct.inl_injective
  have hN : (B.map i).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨b, hb, rfl⟩ g
    refine ⟨g.left * g.right.1 b * g.left⁻¹, hn.conj_mem _ (hC _ b hb) _, ?_⟩
    ext <;> simp [i]
  have hco : Nat.Coprime (Nat.card (B.map i)) (B.map i).index := by
    rw [Subgroup.card_map_of_injective hj, hc, Subgroup.index_map, (MonoidHom.ker_eq_bot_iff i).2 hj, sup_bot_eq,
      SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_ker, MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective,
      Subgroup.card_top, Nat.card_zpowers]
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun hd => ?_)
    rcases (Nat.Prime.dvd_mul hp.out).1 hd with hd | hd
    · exact hi hd
    · exact hm (hd.trans (orderOf_dvd_of_pow_eq_one h1))
  obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hco
  have hs : ∀ g, ∃ b ∈ B, i b * g ∈ H := fun g => by
    obtain ⟨⟨⟨_, b, hb, rfl⟩, k⟩, rfl⟩ := hH.2 g
    exact ⟨b⁻¹, B.inv_mem hb, by simp⟩
  obtain ⟨b, hb, hg⟩ := hs (SemidirectProduct.inr ⟨φ, Subgroup.mem_zpowers φ⟩)
  refine ⟨H.comap i, b, hb, fun k hk hkB => hj ?_, fun a => ?_, fun k hk => ?_⟩
  · rw [map_one]
    exact Subgroup.disjoint_def.1 hH.disjoint ⟨k, hkB, rfl⟩ hk
  · obtain ⟨b, hb, hg⟩ := hs (i a)
    exact ⟨b * a, by simpa using hg, by simpa using hb⟩
  · have := H.mul_mem (H.mul_mem hg hk) (H.inv_mem hg)
    rw [Subgroup.mem_comap]
    convert this using 1
    ext <;> simp [i]

theorem cm_b {A : Type} [Group A] (p : ℕ) [hp : Fact p.Prime] (D B : Subgroup A) [D.Normal] [hn : B.Normal] (le : D ≤ B) (φ : MulAut A) (m e : ℕ) (hm : ¬ p ∣ m)
    (h1 : ∀ y, (φ ^ m) y * y⁻¹ ∈ D) (hD : ∀ b, φ b ∈ D ↔ b ∈ D) (h : ∀ b ∈ B, φ b ∈ B) (hc : D.relIndex B = p ^ e) (hi : ¬ p ∣ B.index) :
    ∃ K : Subgroup A, ∃ b ∈ B, K ⊓ B = D ∧ K ⊔ B = ⊤ ∧ ∀ k ∈ K, b * φ k * b⁻¹ ∈ K := by
  have he : D.map (φ : A →* A) = D := by
    ext x
    refine ⟨?_, fun hx => ⟨φ.symm x, (hD _).1 (by simpa using hx), by simp⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hD _).2 hy
  let π := QuotientGroup.mk' D
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hk : π.ker = D := QuotientGroup.ker_mk' D
  let ψ : MulAut (A ⧸ D) := QuotientGroup.congr D D φ he
  have hψ : ∀ a, ψ (π a) = π (φ a) := fun a => rfl
  have hψn : ∀ (n : ℕ) a, (ψ ^ n) (π a) = π ((φ ^ n) a) := fun n => by
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, hψ, ih]
  have hB : ∀ a, π a ∈ B.map π → a ∈ B := fun a ha => by
    have : a ∈ (B.map π).comap π := ha
    rwa [Subgroup.comap_map_eq_self (hk.le.trans le)] at this
  have := hn.map π hπ
  have a1 : ψ ^ m = 1 := by
    ext a
    obtain ⟨a, rfl⟩ := hπ a
    have : π ((φ ^ m) a * a⁻¹) = 1 := hk.ge (h1 a)
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    rw [hψn, this]; rfl
  have a2 : ∀ b ∈ B.map π, ψ b ∈ B.map π := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨_, h b hb, rfl⟩
  have a3 : Nat.card (B.map π) = p ^ e := by rw [← hc, ← Subgroup.relIndex_ker, hk]
  obtain ⟨K, _, ⟨b, hb, rfl⟩, k1, k2, k3⟩ := cm_a p (B.map π) ψ m e hm a1 a2 a3 (by rwa [Subgroup.index_map_eq _ hπ (hk.le.trans le)])
  · refine ⟨K.comap π, b, hb, le_antisymm (fun a ha => ?_) fun a ha => ⟨?_, le ha⟩, eq_top_iff.2 fun a _ => ?_, fun k hk => ?_⟩
    · exact hk.le (k1 _ ha.1 ⟨a, ha.2, rfl⟩)
    · replace ha : π a = 1 := hk.ge ha
      show π a ∈ K
      rw [ha]; exact K.one_mem
    · obtain ⟨k, hk, ha⟩ := k2 (π a)
      obtain ⟨k, rfl⟩ := hπ k
      have := Subgroup.mul_mem _ (Subgroup.mem_sup_right (S := K.comap π) (hB (a * k⁻¹) (by simpa using ha))) (Subgroup.mem_sup_left hk)
      simpa using this
    · have := k3 _ hk
      rwa [hψ, ← map_inv, ← map_mul, ← map_mul] at this

theorem cm_iff {p : ℕ} {P : Type} [Group P] [TopologicalSpace P] {c : MulAut P} (hc : HasOrderPrimeToP p c) (U : OpenSubgroup P) (h : ∀ d ∈ U.toSubgroup, c d ∈ U.toSubgroup) (y : P) :
    c y ∈ U.toSubgroup ↔ y ∈ U.toSubgroup := by
  refine ⟨fun hy => ?_, h y⟩
  obtain ⟨m, hm, h1⟩ := hc.2 U
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 => hm (h0 ▸ dvd_zero p)
  have h2 := mulAut_pow_apply_mem_of_mapsTo h n _ hy
  have h3 : (c ^ n) (c y) * y⁻¹ ∈ U.toSubgroup := by
    have := h1 y
    rwa [pow_succ, MulAut.mul_apply] at this
  simpa using U.toSubgroup.mul_mem (U.toSubgroup.inv_mem h3) h2

theorem cm_of (hPG : TamePartOfMap) : ComplementsStatement₂ := by
  intro p _ X c S O ⟨hq, kS, kO, le, hi⟩ O' le' ⟨_, _, e, he⟩ kO'
  have le1 : O'.toSubgroup ≤ O.toSubgroup := le'
  have iS := cm_iff hq S fun d hd => (kS d hd).1
  have iO := cm_iff hq O' fun d hd => (kO' d hd).1
  let φ : MulAut S.toSubgroup :=
    { toFun := fun s => ⟨c s, (iS _).2 s.2⟩
      invFun := fun s => ⟨c.symm s, (iS _).1 (by simp)⟩
      left_inv := fun s => by simp
      right_inv := fun s => by simp
      map_mul' := fun s t => by simp }
  have hφ : ∀ (n : ℕ) s, ((φ ^ n) s).1 = (c ^ n) s.1 := fun n => by
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih]; rfl
  have : (O.toSubgroup.subgroupOf S.toSubgroup).Normal := ⟨fun d hd s => (kO d hd).2 s s.2⟩
  have : (O'.toSubgroup.subgroupOf S.toSubgroup).Normal := ⟨fun d hd s => (kO' d hd).2 s s.2⟩
  obtain ⟨m, hm, h1⟩ := hq.2 O'
  obtain ⟨K, b, hb, k1, k2, k3⟩ := cm_b p (O'.toSubgroup.subgroupOf S.toSubgroup) (O.toSubgroup.subgroupOf S.toSubgroup)
    (fun _ h => le1 h) φ m e hm (fun y => by rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, hφ]; exact h1 y) (fun b => iO b.1)
    (fun b hb => (kO b hb).1) (by rw [Subgroup.relIndex_subgroupOf le]; exact he) hi
  have hj := S.toSubgroup.subtype_injective
  have m1 := Subgroup.map_subgroupOf_eq_of_le le
  have m2 := Subgroup.map_subgroupOf_eq_of_le (le1.trans le)
  have e1 : K.map S.toSubgroup.subtype ⊓ O.toSubgroup = O'.toSubgroup := by
    rw [← m2, ← k1, Subgroup.map_inf _ _ _ hj, m1]
  have l1 : O'.toSubgroup ≤ K.map S.toSubgroup.subtype := e1 ▸ inf_le_left
  let S' : OpenSubgroup X.P := ⟨K.map S.toSubgroup.subtype, Subgroup.isOpen_mono l1 O'.isOpen⟩
  have l2 : S'.toSubgroup ≤ S.toSubgroup := Subgroup.map_subtype_le K
  have bt : ∀ {f : MulAut X.P} {H : Subgroup X.P}, (∀ d ∈ H, f d ∈ H) → StabilisesSubgroupJointly f ⊥ H := fun h d hd => ⟨h d hd, fun s hs => by
    rw [Subgroup.mem_bot.1 hs]; simpa using hd⟩
  obtain ⟨g, g1, g2, -⟩ := hPG p X c b.1 hq
  refine ⟨S', l2, g, (g2 _ O.isClosed).2 (bt fun d hd => (kO d hd).1) hb, OpenSubgroup.toSubgroup_injective e1, ?_, g1,
    (g2 _ S'.isClosed).1 (bt ?_), fun d hd => ⟨((g2 _ O'.isClosed).1 (bt fun d hd => (kO' _ (kO' d hd).1).2 _ b.2) d hd).1, fun s hs => (kO' d hd).2 s (l2 hs)⟩, l1, ?_⟩
  · show K.map S.toSubgroup.subtype ⊔ O.toSubgroup = S.toSubgroup
    rw [← m1, ← Subgroup.map_sup, k2, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, k3 k hk, rfl⟩
  · show ¬ p ∣ O'.toSubgroup.relIndex (K.map S.toSubgroup.subtype)
    rw [← m2, Subgroup.relIndex_map_map_of_injective _ _ hj, ← k1, Subgroup.inf_relIndex_left, ← Subgroup.relIndex_sup_right, k2,
      Subgroup.relIndex_top_right]
    exact hi

end ProPGrothendieck.MotivicMarkedExtensions.T1.G

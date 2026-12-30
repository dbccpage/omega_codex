import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative
variable {Q : Type} [Group Q] [TopologicalSpace Q] {h : ℕ}
def LyB (Q : Type) [Group Q] [TopologicalSpace Q] (h n : ℕ) : Prop := ∃ φ : Fin h ⊕ Fin h → Q →* Multiplicative (ZMod n), (∀ i, IsLocallyConstant (φ i)) ∧ (∀ v : _ → ZMod n, ∃ x, ∀ i, φ i x = ofAdd (v i)) ∧
  ∀ f : Q →* Multiplicative (ZMod n), IsLocallyConstant f → ∀ x, (∀ i, φ i x = 1) → f x = 1
theorem rel_eq_one_of_commGroup {A : Type} [CommGroup A] (α β : Fin h → A) : rel α β = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  rw [mul_inv_cancel_comm, mul_inv_cancel]
theorem LyB_prime_pow_of_Sf {l e : ℕ} (hl : l.Prime) {a b : Fin h → Q} (s : IsProPSurfaceGroup l a b) : LyB Q h (l ^ e) := by
  classical
  have : NeZero (l ^ e) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hM : IsPGroup l (Multiplicative (ZMod (l ^ e))) := IsPGroup.of_card (n := e) (by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (l ^ e))), Nat.card_zmod])
  have ex := fun α β => s.2.2 _ hM α β (rel_eq_one_of_commGroup α β)
  choose φ c ea eb using fun i : Fin h ⊕ Fin h => (ex (fun j => if i = .inl j then ofAdd 1 else 1) fun j => if i = .inr j then ofAdd 1 else 1).exists
  have e1 : ∀ i j, φ i (Sum.elim a b j) = if i = j then ofAdd 1 else 1 := fun i j => j.rec (congrFun (ea i)) (congrFun (eb i))
  have pw : ∀ v : ZMod (l ^ e), ofAdd (1 : ZMod (l ^ e)) ^ v.val = ofAdd v := fun v => by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  refine ⟨φ, c, fun v => ⟨(Finset.univ.toList.map fun j => Sum.elim a b j ^ (v j).val).prod, fun i => ?_⟩, fun f cf x hx => ?_⟩
  · rw [map_list_prod, List.map_map, Finset.prod_map_toList]
    simp [e1, pw]
  · let t : Q →* Multiplicative (ZMod (l ^ e)) := ∏ i, φ i ^ (f (Sum.elim a b i)).toAdd.val
    have ta : ∀ y, t y = ∏ i, φ i y ^ (f (Sum.elim a b i)).toAdd.val := fun y => MonoidHom.finsetProd_apply ..
    have tj : ∀ j, t (Sum.elim a b j) = f (Sum.elim a b j) := fun j => by simp [ta, e1, pw]
    have ct : IsLocallyConstant t := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      filter_upwards [Filter.eventually_all.2 fun i => (c i).eventually_eq y] with z hz
      simp only [ta, hz]
    rw [(ex _ _).unique ⟨cf, rfl, rfl⟩ ⟨ct, funext fun j => tj (.inl j), funext fun j => tj (.inr j)⟩, ta]
    simp [hx]
theorem LyB_mul_of_coprime {a b : ℕ} (co : a.Coprime b) (ha : LyB Q h a) (hb : LyB Q h b) : LyB Q h (a * b) := by
  obtain ⟨φ, c, s, u⟩ := ha
  obtain ⟨φ', c', s', u'⟩ := hb
  let E : Multiplicative (ZMod (a * b)) ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b) := (AddEquiv.toMultiplicative (ZMod.chineseRemainder co).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)
  have pw : ∀ (n k : ℕ) (z : Multiplicative (ZMod n)), z ^ k = ofAdd ((k : ZMod n) * z.toAdd) := fun n k z => by rw [← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd]
  refine ⟨fun i => E.symm.toMonoidHom.comp ((φ i).prod (φ' i)), fun i => ((c i).prodMk (c' i)).comp E.symm, fun v => ?_, fun f cf x hx => E.injective ?_⟩
  · obtain ⟨x, hx⟩ := s fun i => (E (ofAdd (v i))).1.toAdd
    obtain ⟨y, hy⟩ := s' fun i => (E (ofAdd (v i))).2.toAdd
    obtain ⟨k, k1, k2⟩ := Nat.chineseRemainder co 1 0
    obtain ⟨m, m1, m2⟩ := Nat.chineseRemainder co 0 1
    rw [← ZMod.natCast_eq_natCast_iff] at k1 k2 m1 m2
    refine ⟨x ^ k * y ^ m, fun i => E.symm_apply_eq.2 (Prod.ext ?_ ?_)⟩
    · show φ i _ = _
      rw [map_mul, map_pow, map_pow, pw, pw, k1, m1, hx]; simp
    · show φ' i _ = _
      rw [map_mul, map_pow, map_pow, pw, pw, k2, m2, hy]; simp
  · have e : ∀ i, (φ i x, φ' i x) = 1 := fun i => E.symm.injective ((hx i).trans (map_one _).symm)
    rw [map_one]
    exact Prod.ext (u ((MonoidHom.fst _ _).comp (E.toMonoidHom.comp f)) (cf.comp fun z => (E z).1) x fun i => congrArg Prod.fst (e i))
      (u' ((MonoidHom.snd _ _).comp (E.toMonoidHom.comp f)) (cf.comp fun z => (E z).2) x fun i => congrArg Prod.snd (e i))
theorem layer_property_of_primes (s : ∀ l, l.Prime → ∃ a b : Fin h → Q, IsProPSurfaceGroup l a b) (n : ℕ) : n ≠ 0 → LyB Q h n :=
  n.recOnPrimeCoprime (fun z => (z rfl).elim) (fun l _ hl _ => let ⟨_, _, t⟩ := s l hl; LyB_prime_pow_of_Sf hl t) fun _ _ a b co u v _ => LyB_mul_of_coprime co (u a.ne_bot) (v b.ne_bot)
theorem mem_Lw_iff_locallyConstant {V : Subgroup Q} {n : ℕ} {d : V} : d.1 ∈ Lw V n ↔ ∀ f : V →* Multiplicative (ZMod n), IsLocallyConstant f → f d = 1 := by
  unfold Lw
  rw [show d.1 = V.subtype d from rfl, Subgroup.mem_map_iff_mem V.subtype_injective]
  simp [Subgroup.mem_iInf]
theorem Lw_le_self {V : Subgroup Q} {n : ℕ} : Lw V n ≤ V := Subgroup.map_subtype_le _
theorem relIndex_Lw_eq_pow_and_exists_order (O : OpenSubgroup Q) {n : ℕ} (n0 : n ≠ 0) (B : LyB O.toSubgroup (h + 1) n) : IsOpen (Lw O.toSubgroup n : Set Q) ∧ (Lw O.toSubgroup n).relIndex O = n ^ (2 * (h + 1)) ∧
    ∃ d ∈ O, ∀ i : ℕ, d ^ i ∈ Lw O.toSubgroup n ↔ n ∣ i := by
  obtain ⟨φ, c, s, u⟩ := B
  have : NeZero n := ⟨n0⟩
  have m : ∀ d : O.toSubgroup, d.1 ∈ Lw O.toSubgroup n ↔ ∀ i, φ i d = 1 := fun d => mem_Lw_iff_locallyConstant.trans ⟨fun t i => t _ (c i), fun t f cf => u f cf d t⟩
  refine ⟨?_, ?_, ?_⟩
  · have := O.isOpen.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun i => (c i).isOpen_fiber 1)
    convert this using 1
    ext d
    refine ⟨fun t => ⟨⟨d, Lw_le_self t⟩, Set.mem_iInter.2 ((m ⟨d, Lw_le_self t⟩).1 t), rfl⟩, ?_⟩
    rintro ⟨d, t, rfl⟩
    exact (m d).2 fun i => Set.mem_iInter.1 t i
  · have e : (Lw O.toSubgroup n).subgroupOf O.toSubgroup = (MonoidHom.pi φ).ker := Subgroup.ext fun d => (m d).trans funext_iff.symm
    have r : (MonoidHom.pi φ).range = ⊤ := MonoidHom.range_eq_top.2 fun v => (s fun i => (v i).toAdd).imp fun _ t => funext t
    show ((Lw O.toSubgroup n).subgroupOf O.toSubgroup).index = _
    rw [e, Subgroup.index_ker, r, Subgroup.card_top, Nat.card_pi, ← Nat.card_congr (Multiplicative.ofAdd (α := ZMod n)), Nat.card_zmod]
    simp [two_mul]
  · obtain ⟨d, t⟩ := s 1
    refine ⟨d.1, d.2, fun i => (m (d ^ i)).trans ?_⟩
    simp only [map_pow, t, Pi.one_apply, ← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, ZMod.natCast_eq_zero_iff, forall_const]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames

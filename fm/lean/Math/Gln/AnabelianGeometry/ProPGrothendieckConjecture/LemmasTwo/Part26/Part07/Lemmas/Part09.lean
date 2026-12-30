import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.ProperSubgroupCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology ProPGrothendieck.CurveTowers Multiplicative Subgroup
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition relIndex_ne_zero_of_isOpen₂)
open ProPGrothendieck.MotivicMarkedExtensions.T1.M (mk_lq proPKernel_mono)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] {c : MulAut P} {S N H T U : Subgroup P}
theorem normal_subgroupOf_of_kp (h : StabilisesSubgroupJointly c S N) : (N.subgroupOf S).Normal := ⟨fun d m s => (h d m).2 s s.2⟩
theorem pow_relIndex_mem_of_kp (h : StabilisesSubgroupJointly c S N) {u : P} (m : u ∈ S) : u ^ N.relIndex S ∈ N := have := normal_subgroupOf_of_kp h; pow_index_mem (N.subgroupOf S) ⟨u, m⟩
theorem exists_eq_pow_zpow_mul_pow_zpow_of_not_dvd {r : ℕ} (h : ¬ p ∣ r) (e : ℕ) (d : P) : ∃ x y : ℤ, d = (d ^ p ^ e) ^ x * (d ^ r) ^ y := by
  obtain ⟨x, y, o⟩ := Nat.isCoprime_iff_coprime.2 ((hp.out.coprime_iff_not_dvd.2 h).pow_left e)
  exact ⟨x, y, by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ x, mul_comm _ y, o, zpow_one]⟩
theorem index_eq_prime_pow_of_pow_mem [N.Normal] (f : N.index ≠ 0) (h : ∀ u, ∃ e, u ^ p ^ e ∈ N) : ∃ e, N.index = p ^ e := have := Nat.finite_of_card_ne_zero f
  IsPGroup.iff_card.1 fun q => QuotientGroup.induction_on q fun u => (h u).imp fun _ => (QuotientGroup.eq_one_iff (u ^ p ^ _)).2
theorem not_dvd_relIndex_of_pow_mem (k : StabilisesSubgroupJointly c S N) (f : N.relIndex S ≠ 0) (h : ∀ u ∈ S, ∃ m, ¬ p ∣ m ∧ u ^ m ∈ N) : ¬ p ∣ N.relIndex S := fun o => by
  have := normal_subgroupOf_of_kp k
  have : Finite (S ⧸ N.subgroupOf S) := Nat.finite_of_card_ne_zero f
  obtain ⟨q, e⟩ := exists_prime_orderOf_dvd_card' (G := S ⧸ N.subgroupOf S) p o
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨m, a, b⟩ := h u u.2
  exact a (e ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (u ^ m)).2 b))
omit hp in
theorem coe_sup_eq_mul_of_conj_mem (h : ∀ d ∈ N, ∀ s ∈ S, s * d * s⁻¹ ∈ N) : (↑(N ⊔ S) : Set P) = N * S := coe_mul_of_right_le_normalizer_left _ _ (le_normalizer_iff.2 fun s a d b => h d b s a)
omit hp in
theorem exists_common_correction_mul_inv_mem {A : Type} [Finite A] {H N : A → Subgroup P} (l : ∀ i, T ≤ H i) (h : ∀ i, ∀ u ∈ H i, ∃ d ∈ T, (∀ j ≠ i, d ∈ N j) ∧ u * d⁻¹ ∈ N i) {u : P} (m : ∀ i, u ∈ H i) : ∃ d ∈ T, ∀ i, u * d⁻¹ ∈ N i := by
  classical
  have := Fintype.ofFinite A
  suffices ∀ s : Finset A, ∃ d ∈ T, ∀ i ∈ s, u * d⁻¹ ∈ N i from let ⟨d, a, b⟩ := this .univ; ⟨d, a, fun i => b i (Finset.mem_univ _)⟩
  refine Finset.induction ⟨1, one_mem _, by simp⟩ fun i s n ⟨d, a, b⟩ => ?_
  obtain ⟨d', a', b', e⟩ := h i _ (mul_mem (m i) (inv_mem (l i a)))
  refine ⟨d' * d, mul_mem a' a, fun j o => ?_⟩
  rw [mul_inv_rev, ← mul_assoc]
  rcases Finset.mem_insert.1 o with rfl | o
  · exact e
  · exact mul_mem (b j o) (inv_mem (b' j fun e => n (e ▸ o)))
variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
omit hp in
theorem isOpen_normalCore_of_isOpen₂ (o : IsOpen (H : Set P)) : IsOpen (H.normalCore : Set P) :=
  have := H.quotient_finite_of_isOpen o; have : H.FiniteIndex := finiteIndex_of_finite_quotient
  isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen o))
theorem exists_layer_disjoint_of_isClosed (u : IsClosed (U : Set P)) {C : Set P} (k : IsClosed C) (h : ∀ d ∈ ProPQuotientKernel p U, d ∉ C) : ∃ Q : Subgroup U, IsOpenNormalOfPrimePowerIndex p Q ∧ ∀ d ∈ Q, d.1 ∉ C := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 u.isCompact
  have : Nonempty {Q : Subgroup U // IsOpenNormalOfPrimePowerIndex p Q} := ⟨⊤, isOpen_univ, inferInstance, 0, by simp⟩
  obtain ⟨Q, e⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((k.preimage (continuous_subtype_val (p := (· ∈ U)))).isCompact) (fun Q : {Q : Subgroup U // IsOpenNormalOfPrimePowerIndex p Q} => (Q.1 : Set U)) (fun Q => Q.1.isClosed_of_isOpen Q.2.1)
    (Set.eq_empty_of_forall_notMem fun d m => h d ⟨d, mem_sInf.2 fun Q o => Set.mem_iInter.1 m.2 ⟨Q, o⟩, rfl⟩ m.1) fun ⟨A, a, a1, e, a2⟩ ⟨B, b, b1, f, b2⟩ =>
      ⟨⟨A ⊓ B, a.inter b, inferInstance, index_eq_prime_pow_of_pow_mem (index_inf_ne_zero (a2 ▸ pow_ne_zero _ hp.out.ne_zero) (b2 ▸ pow_ne_zero _ hp.out.ne_zero)) fun u => ⟨e + f,
        by rw [pow_add, pow_mul, ← a2]; exact pow_mem (A.pow_index_mem u) _, by rw [pow_add, pow_mul, ← b2]; exact B.pow_index_mem _⟩⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  exact ⟨Q.1, Q.2, fun d a b => e.le ⟨b, a⟩⟩
theorem isOpenNormalOfPrimePowerIndex_subgroupOf₂ (u : IsClosed (U : Set P)) (o : IsOpen (H : Set P)) (k : StabilisesSubgroupJointly c U H) (l : ProPQuotientKernel p U ≤ H) : IsOpenNormalOfPrimePowerIndex p (H.subgroupOf U) := by
  obtain ⟨Q, ⟨-, _, e, b⟩, h⟩ := exists_layer_disjoint_of_isClosed u o.isClosed_compl fun d m n => n (l m)
  have := normal_subgroupOf_of_kp k
  exact ⟨o.preimage continuous_subtype_val, this, index_eq_prime_pow_of_pow_mem (relIndex_ne_zero_of_isOpen₂ o U) fun d => ⟨e, not_not.1 fun n => h (d ^ p ^ e) (b ▸ Q.pow_index_mem d) n⟩⟩
theorem exists_zmod_character_trivial_on_proper_closed (u : IsClosed (U : Set P)) (t : IsClosed (T : Set P)) (l : ProPQuotientKernel p U ≤ T) (l' : H ≤ U) {h : P} (m : h ∈ H) (n : h ∉ T) : ∃ f : H →* Multiplicative (ZMod p), Continuous f ∧ (∀ d, d.1 ∈ T → f d = 1) ∧ ∃ d, f d ≠ 1 := by
  obtain ⟨Q, q, k⟩ := exists_layer_disjoint_of_isClosed u (t.preimage (continuous_const.mul continuous_inv : Continuous fun x => h * x⁻¹)) fun d a b => n (by simpa using mul_mem (show h * d⁻¹ ∈ T from b) (l a))
  obtain ⟨o, _, e, b⟩ := mk_lq (inclusion l') (continuous_inclusion l') q
  have : Finite (H ⧸ Q.comap (inclusion l')) := Nat.finite_of_card_ne_zero (b.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  have := QuotientGroup.discreteTopology o
  obtain ⟨f, a, z⟩ := ForallProSigmaSurfaceQuotients.exists_hom_zmod_le_ker_of_ne_top p _ (.of_card b) ((T.subgroupOf H).map (QuotientGroup.mk' _)) fun z => by
    obtain ⟨x, a, y⟩ := z.ge (mem_top (QuotientGroup.mk ⟨h, m⟩))
    exact k _ (mem_comap.1 (QuotientGroup.eq.1 y)) (show h * (x.1⁻¹ * h)⁻¹ ∈ T by simpa using mem_subgroupOf.1 a)
  refine ⟨f.comp (QuotientGroup.mk' _), (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk, fun d o => a ⟨d, o, rfl⟩, by_contra fun o => z (top_unique fun x _ => ?_)⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact not_not.1 fun y => o ⟨x, y⟩
theorem proP_inf_le_of_isTameStep {I : Subgroup P} (i : ∀ U : OpenSubgroup I, ∃ e, U.toSubgroup.index = p ^ e) (o : IsOpen (H : Set P)) (t : IsTameStep p c S H) : I ⊓ S ≤ H := fun d m => by
  obtain ⟨e, b⟩ := i ⟨H.normalCore.subgroupOf I, (isOpen_normalCore_of_isOpen₂ o).preimage continuous_subtype_val⟩
  obtain ⟨x, y, k⟩ := exists_eq_pow_zpow_mul_pow_zpow_of_not_dvd t.2.2.2.2 e d
  rw [k]
  exact mul_mem (zpow_mem (H.normalCore_le (b ▸ (H.normalCore.subgroupOf I).pow_index_mem ⟨d, m.1⟩ :)) _) (zpow_mem (pow_relIndex_mem_of_kp t.2.2.1 m.2) _)
omit hp in
theorem exists_open_stable_subgroup_between (q : HasOrderPrimeToP p c) (o : IsOpen (H : Set P)) (l : N ≤ H) (k : StabilisesSubgroupJointly c ⊤ N) : ∃ W ≤ H, IsOpen (W : Set P) ∧ N ≤ W ∧ StabilisesSubgroupJointly c ⊤ W := by
  obtain ⟨m, a, b⟩ := q.2 ⟨_, isOpen_normalCore_of_isOpen₂ o⟩
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at a)
  have cp (n : ℕ) : Continuous (c ^ n :) := n.rec continuous_id fun _ o => o.comp q.1
  have : N.Normal := ⟨fun d a s => (k d a).2 s trivial⟩
  refine ⟨⨅ i : Fin m, H.normalCore.comap (c ^ i.1).toMonoidHom, fun d a => H.normalCore_le (mem_iInf.1 a ⟨0, m0⟩), ?_, le_iInf fun i d a => normal_le_normalCore.2 l ?_,
    fun d a => ⟨mem_iInf.2 fun i => ?_, fun s _ => mem_iInf.2 fun i => Normal.conj_mem inferInstance _ (mem_iInf.1 a i) s⟩⟩
  · rw [coe_iInf]; exact isOpen_iInter_of_finite fun i => (isOpen_normalCore_of_isOpen₂ o).preimage (cp i)
  · exact i.1.rec (motive := fun i => (c ^ i) d ∈ N) a fun j o => by rw [pow_succ']; exact (k _ o).1
  · show (c ^ (i.1 + 1)) d ∈ H.normalCore
    rcases (Nat.succ_le_of_lt i.2).eq_or_lt with e | e
    · rw [show i.1 + 1 = m from e]; simpa using H.normalCore.mul_mem (b d) (mem_iInf.1 a ⟨0, m0⟩)
    · exact mem_iInf.1 a ⟨_, e⟩
theorem exists_mul_inv_mem_of_commutator_mem [T2Space P] {τ : P →* Multiplicative ℤ_[p]} {I : Set P} {z n k} (h : IsCellAtLevel c τ I z n k U N) (u : IsClosed (U : Set P)) (t : IsClosed (T : Set P)) (l : T ≤ U ⊓ τ.ker) (y : ∀ d ∈ I, z * d * z⁻¹ * d⁻¹ ∈ T) :
    ∀ a ∈ U ⊓ τ.ker, ∃ d ∈ T, a * d⁻¹ ∈ N := fun a m => by
  classical
  obtain ⟨ts, kn, fq, -, ⟨nl, on⟩, tz, h, -⟩ := h
  have e := coe_sup_eq_mul_of_conj_mem (N := N) (S := T) fun d m s o => (fq.2.2.2.1 d m).2 s (l o).1
  have zl : z ∈ LevelSubgroupAt τ k := mem_level_iff_pow_dvd.2 (by simp [tz])
  by_contra! w
  obtain ⟨f, cf, f1, d, f2⟩ := exists_zmod_character_trivial_on_proper_closed u (T := N ⊔ T) (e ▸ (fq.1.isCompact.mul t.isCompact).isClosed) (fq.2.1.trans le_sup_left) inf_le_left m fun o => by
    obtain ⟨x, x1, d, d1, rfl⟩ := e.le o
    exact w d d1 (by simpa using x1)
  have := h (fun x => if o : x ∈ U ⊓ τ.ker then (f ⟨x, o⟩).toAdd else 0) (continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp cf).congr fun x => by symm; exact dif_pos x.2)) (fun x o => ⟨fun b => by
    rw [dif_pos o, f1 _ (mem_sup_left b)]; rfl, ?_, fun b o' => by rw [dif_pos o, dif_pos o', dif_pos (mul_mem o o'), ← toAdd_mul, ← map_mul]; rfl⟩) d d.2
  · rw [dif_pos d.2] at this; exact f2 this
  obtain ⟨b, b1, b2⟩ := on x o
  have k : z * x * z⁻¹ * x⁻¹ ∈ N ⊔ T := by
    convert mul_mem (mul_mem (mem_sup_left ((kn _ b2).2 z zl)) (mem_sup_right (y b b1))) (mem_sup_left (inv_mem b2)) using 1; group
  have k' := sup_le nl l k
  have o' : z * x * z⁻¹ ∈ U ⊓ τ.ker := by simpa only [inv_mul_cancel_right] using mul_mem k' o
  rw [dif_pos o, dif_pos o', show (⟨_, o'⟩ : ↥(U ⊓ τ.ker)) = ⟨_, k'⟩ * ⟨x, o⟩ from Subtype.ext (inv_mul_cancel_right _ _).symm, map_mul, f1 _ k, one_mul]
omit [IsTopologicalGroup P] [CompactSpace P] in
variable (p) in
def classesVanishingOn (N H : Subgroup P) : Submodule ℤ_[p] (H → ℤ_[p]) where
  carrier := {E | Continuous E ∧ (∀ a b, E (a * b) = E a + E b) ∧ ∀ d : H, d.1 ∈ N → E d = 0}
  add_mem' a b := ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2.1, b.2.1]; ring, fun d m => by simp [a.2.2 d m, b.2.2 d m]⟩
  zero_mem' := ⟨continuous_const, by simp, by simp⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun x y => by simp only [Pi.smul_apply, a.2.1, smul_add], fun d m => by simp [a.2.2 d m]⟩
omit [CompactSpace P] in
theorem la_classesVanishingOn (cc : Continuous c) (k : StabilisesSubgroupJointly c S N) : IsStableClassLattice c S (classesVanishingOn p N H) := fun E a => ⟨a.1, a.2.1, fun f o => by
  obtain ⟨g, cg, g1, o⟩ : ∃ g : MulAut P, Continuous g ∧ (∀ d ∈ N, g d ∈ N) ∧ ∀ y, (f y).1 = g y :=
    o.elim (fun o => ⟨c, cc, fun d m => (k d m).1, o⟩) fun ⟨s, m, o⟩ => ⟨MulAut.conj s, (continuous_const.mul continuous_id).mul continuous_const, fun d b => (k d b).2 s m, o⟩
  exact ⟨a.1.comp (continuous_induced_rng.2 ((cg.comp continuous_subtype_val).congr fun y => (o y).symm)), fun x y => (congrArg E (Subtype.ext (by simp [o]))).trans (a.2.1 (f x) (f y)),
    fun d m => a.2.2 _ (o d ▸ g1 _ m)⟩⟩
omit [IsTopologicalGroup P] [CompactSpace P] in
theorem ij_classesVanishingOn {J : Set P} (h : SetSubgroupPairCondition J N H) : IsInjectiveModPOn J (classesVanishingOn p N H) := fun E a b => by
  have : ∀ u, (p : ℤ_[p]) ∣ E u := fun u => by
    obtain ⟨d, m, o⟩ := h.2 u u.2
    have k : d ∈ H := by simpa using mul_mem (inv_mem (h.1 o)) u.2
    rw [show u = ⟨_, h.1 o⟩ * ⟨d, k⟩ from Subtype.ext (inv_mul_cancel_right _ _).symm, a.2.1, a.2.2 _ o, zero_add]
    exact b _ m
  choose D f using this
  have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
  exact ⟨D, ⟨((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ p0)).isInducing.continuous_iff.2 (a.1.congr f), fun x y => mul_left_cancel₀ p0 (by rw [mul_add, ← f, ← f, ← f, a.2.1]),
    fun d m => (mul_eq_zero.1 ((f d).symm.trans (a.2.2 d m))).resolve_left p0⟩, funext fun d => by simp [f]⟩
end
theorem commonLatticeForCells_of (pg : TamePartOfMap) (cm : ComplementsStatement₂) : CommonLatticeForCells := fun p _ X c I D K N₀ V W₀ A _ τ z n k O S N a ci pi di cK kK nK ⟨tV, n0, fq, _, _, on⟩ l0 l1 h => by
  choose ct n1 tc ka zm zn ce sd using h
  have cl (U : OpenSubgroup X.P) : IsClosed (U.toSubgroup : Set X.P) := U.isClosed
  have op {H : A → Subgroup X.P} (o : ∀ i, IsOpen (H i : Set X.P)) : IsOpen ((⨅ i, H i : Subgroup X.P) : Set X.P) := by rw [coe_iInf]; exact isOpen_iInter_of_finite o
  have kl (i b) : (τ i).ker ≤ LevelSubgroupAt (τ i) b := fun d m => mem_level_iff_pow_dvd.2 (by simp [show τ i d = 1 from m])
  have kv (i b) : StabilisesSubgroupJointly c ⊤ (LevelSubgroupAt (τ i) b) := fun d m => ⟨mem_level_iff_pow_dvd.2 (tc i d ▸ mem_level_iff_pow_dvd.1 m), fun s _ => Normal.conj_mem inferInstance _ m s⟩
  let S₀ : OpenSubgroup X.P := ⟨⨅ i, LevelSubgroupAt (τ i) (k i), op fun i => isOpen_level_of_continuous (ct i)⟩
  have ms {d} : d ∈ S₀.toSubgroup ↔ ∀ i, d ∈ LevelSubgroupAt (τ i) (k i) := mem_iInf
  have kp {B : Subgroup X.P} {H : A → Subgroup X.P} (b : StabilisesSubgroupJointly c ⊤ B) (o : ∀ i, StabilisesSubgroupJointly c (LevelSubgroupAt (τ i) (k i)) (H i)) : StabilisesSubgroupJointly c S₀.toSubgroup (B ⊓ ⨅ i, H i) := fun d m =>
    ⟨⟨(b d m.1).1, mem_iInf.2 fun i => (o i d (mem_iInf.1 m.2 i)).1⟩, fun s y => ⟨(b d m.1).2 s trivial, mem_iInf.2 fun i => (o i d (mem_iInf.1 m.2 i)).2 s (ms.1 y i)⟩⟩
  have kS : StabilisesSubgroupJointly c ⊥ S₀.toSubgroup := fun d m => ⟨ms.2 fun i => (kv i _ d (ms.1 m i)).1, fun s _ => ms.2 fun i => (kv i _ d (ms.1 m i)).2 s trivial⟩
  let U : OpenSubgroup X.P := ⟨V.toSubgroup ⊓ ⨅ i, (O i).toSubgroup, V.isOpen.inter (op fun i => (O i).isOpen)⟩
  have kU : StabilisesSubgroupJointly c S₀.toSubgroup U.toSubgroup := kp tV.2.2.1 fun i => (ce i).1.2.2.1
  have US : U.toSubgroup ≤ S₀.toSubgroup := fun d m => ms.2 fun i => (ce i).1.2.2.2.1 (mem_iInf.1 m.2 i)
  have tU : IsTameStep p c S₀.toSubgroup U.toSubgroup := ⟨tV.1, kS, kU, US, not_dvd_relIndex_of_pow_mem kU (relIndex_ne_zero_of_isOpen₂ U.isOpen _) fun u m => by
    have := Fintype.ofFinite A
    refine ⟨V.toSubgroup.relIndex ⊤ * ∏ i, (O i).toSubgroup.relIndex (LevelSubgroupAt (τ i) (k i)), fun o => ((Nat.Prime.dvd_mul Fact.out).1 o).elim tV.2.2.2.2 fun o => ?_, by rw [pow_mul]; exact pow_mem (pow_relIndex_mem_of_kp tV.2.2.1 trivial) _, mem_iInf.2 fun i => ?_⟩
    · obtain ⟨i, -, o⟩ := ((Fact.out : p.Prime).prime.dvd_finsetProd_iff _).1 o
      exact (ce i).1.2.2.2.2 o
    · obtain ⟨r, e⟩ := (Finset.dvd_prod_of_mem (fun i => (O i).toSubgroup.relIndex (LevelSubgroupAt (τ i) (k i))) (Finset.mem_univ i)).mul_left (V.toSubgroup.relIndex ⊤)
      rw [e, pow_mul]; exact pow_mem (pow_relIndex_mem_of_kp (ce i).1.2.2.1 (ms.1 m i)) _⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_open_stable_subgroup_between tV.1 W₀.isOpen l0 n0
  let O' : OpenSubgroup X.P := ⟨W ⊓ ⨅ i, (S i ⊓ O i).toSubgroup ⊓ LevelSubgroupAt (τ i) a, w2.inter (op fun i => (S i ⊓ O i).isOpen.inter (isOpen_level_of_continuous (ct i)))⟩
  have kO : StabilisesSubgroupJointly c S₀.toSubgroup O'.toSubgroup := kp w4 fun i d m => ⟨⟨((sd i).2.1 d m.1).1, (kv i a d m.2).1⟩, fun s y => ⟨((sd i).2.1 d m.1).2 s y, (kv i a d m.2).2 s trivial⟩⟩
  have OU : O' ≤ U := fun d m => ⟨l1 (w1 m.1), mem_iInf.2 fun i => (mem_iInf.1 m.2 i).1.2⟩
  have kM : StabilisesSubgroupJointly c S₀.toSubgroup (N₀ ⊓ ⨅ i, N i) := kp n0 fun i => (ce i).2.1
  have MO : N₀ ⊓ ⨅ i, N i ≤ O'.toSubgroup := inf_le_inf w3 (iInf_mono fun i => le_inf (le_inf (sd i).1 (ce i).2.2.1.2.2.1) ((ce i).2.2.2.1.trans (kl i a)))
  have KO : ProPQuotientKernel p U.toSubgroup ≤ O'.toSubgroup := (le_inf ((proPKernel_mono inf_le_left).trans fq.2.1) (le_iInf fun i => (proPKernel_mono (inf_le_right.trans (iInf_le _ i))).trans (ce i).2.2.1.2.1)).trans MO
  have key (u) (m : u ∈ U.toSubgroup) : ∃ d ∈ I ⊓ K, u * d⁻¹ ∈ N₀ ⊓ ⨅ i, N i := by
    have io (i) := proP_inf_le_of_isTameStep pi (O i).isOpen (ce i).1
    have tl (i) : I ⊓ K ⊓ N₀ ≤ (O i).toSubgroup ⊓ (τ i).ker := fun d m => ⟨io i ⟨m.1.1, kl i _ (n1 i m.2)⟩, n1 i m.2⟩
    obtain ⟨j, j1, j2⟩ := on u m.1
    obtain ⟨d, d1, d2⟩ := exists_common_correction_mul_inv_mem (N := N) tl (fun i x y => by
      obtain ⟨d, d1, d2⟩ := exists_mul_inv_mem_of_commutator_mem (T := I ⊓ K ⊓ N₀ ⊓ ⨅ j : {j // j ≠ i}, N j) (ce i) (cl _) (((ci.inter cK).inter fq.1).inter (by erw [coe_iInf]; exact isClosed_iInter fun j => (ce j.1).2.2.1.1)) (inf_le_left.trans (tl i)) (fun d m => by
        have e : z i * d * (z i)⁻¹ * d⁻¹ = z i * (d * z i * d⁻¹)⁻¹ := by group
        have t {B : Subgroup X.P} (b : ∀ u, u * z i * u⁻¹ ∈ B) : z i * d * (z i)⁻¹ * d⁻¹ ∈ B := e ▸ mul_mem (by simpa using b 1) (inv_mem (b d))
        exact ⟨⟨⟨mul_mem ((di d m).2 _ (zm i).1) (I.inv_mem m), t fun u => (nK _ (kK (proPKernel_mono le_top (zm i).2))).2 u trivial⟩, t fun u => (n0 _ (fq.2.1 (zm i).2)).2 u trivial⟩, mem_iInf.2 fun j => t (zn i j j.2)⟩) x y
      exact ⟨d, d1.1, fun j o => mem_iInf.1 d1.2 ⟨j, o⟩, d2⟩) (u := u * j⁻¹) fun i =>
        ⟨mul_mem (mem_iInf.1 m.2 i) ((O i).toSubgroup.inv_mem (io i ⟨j1.1, by simpa using mul_mem (inv_mem (kl i (k i) (n1 i j2))) (ms.1 (US m) i)⟩)), n1 i j2⟩
    exact ⟨d * j, mul_mem d1.1 j1, by rw [mul_inv_rev, ← mul_assoc]; exact ⟨mul_mem j2 (N₀.inv_mem d1.2), mem_iInf.2 d2⟩⟩
  obtain ⟨S', s1, g, g1, -, s3, -, t1, t2, t3, t4⟩ := cm p X c S₀ U tU O' OU (isOpenNormalOfPrimePowerIndex_subgroupOf₂ (cl U) O'.isOpen (fun d m => ⟨(kO d m).1, fun s y => (kO d m).2 s (US y)⟩) KO) kO
  obtain ⟨d, d1, d2⟩ := key g g1
  obtain ⟨g', q, r, -⟩ := pg p X c d tV.1
  have tr (H : OpenSubgroup X.P) (l : O'.toSubgroup ≤ H.toSubgroup) (b : ∀ x ∈ H.toSubgroup, (MulAut.conj g * c) x ∈ H.toSubgroup) := (r _ (cl H)).1 fun x m => ⟨by
    convert mul_mem (mul_mem (inv_mem (l (MO d2))) (b x m)) (l (MO d2)) using 1
    simp [mul_assoc], by rintro _ rfl; simpa using m⟩
  have gS := (r _ (cl S₀)).2 kS (by simpa using mul_mem (inv_mem (US (OU (MO d2)))) (US g1))
  refine ⟨S', O', g', classesVanishingOn p (N₀ ⊓ ⨅ i, N i) O'.toSubgroup, ⟨q, tr S' t3 fun x m => (t1 x m).1, fun x m => ⟨(tr O' le_rfl (fun x m => (t2 x m).1) x m).1, (t2 x m).2⟩, t3, t4⟩, ⟨le_top, fun u _ => ?_⟩,
    la_classesVanishingOn q.1 fun x m => ⟨(kM _ (kM x m).1).2 _ gS, fun s y => (kM x m).2 s (s1 y)⟩, ij_classesVanishingOn ⟨MO, fun u m => key u (OU m)⟩, (r I ci).2 (fun x m => ⟨(di x m).1, by rintro _ rfl; simpa using m⟩) d1.1, KO, fun B e o => ?_⟩
  · obtain ⟨x, y, e⟩ := exists_eq_pow_zpow_mul_pow_zpow_of_not_dvd tV.2.2.2.2 a u
    obtain ⟨j, j1, j2⟩ := on _ (zpow_mem (pow_relIndex_mem_of_kp tV.2.2.1 (mem_top u)) y)
    have : u * j⁻¹ ∈ S₀.toSubgroup := ms.2 fun i => by
      rw [e, mul_assoc]
      exact mul_mem (zpow_mem (mem_level_iff_pow_dvd.2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact (pow_dvd_pow _ (ka i)).mul_right _)) _) (kl i _ (n1 i j2))
    obtain ⟨s, b, v, v1, e⟩ := (coe_mul_of_left_le_normalizer_right S'.toSubgroup U.toSubgroup (le_normalizer_iff.2 fun s b x m => (kU x m).2 s (s1 b))).le (s3.ge this)
    obtain ⟨w, w1, w2⟩ := key v v1
    exact ⟨w * j, mul_mem w1 j1, by rw [mul_inv_rev, ← mul_assoc, ← e, mul_assoc]; exact mul_mem b (t3 (MO w2))⟩
  obtain ⟨M, le, l, -, b, f⟩ : ∃ M, O'.toSubgroup ≤ B ∧ N₀ ⊓ ⨅ i, N i ≤ M ∧ ClassKillsSubgroup M e := o.elim (fun o => ⟨_, o.1 ▸ inf_le_left.trans w1, inf_le_left, o.2⟩) fun ⟨i, o⟩ =>
    ⟨_, o.1 ▸ inf_le_right.trans (iInf_le _ i), inf_le_right.trans (iInf_le _ i), o.2⟩
  exact ⟨le, continuous_toAdd.comp (b.comp (continuous_inclusion le)), fun x y => by simp only [map_mul, toAdd_mul], fun x m => congrArg toAdd (f _ (l m))⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.G

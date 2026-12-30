import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
theorem index_ne_zero_of_sup_index_of_relIndex {E : Type} [Group E] {H K : Subgroup E} [K.Normal] (a : (K ⊔ H).index ≠ 0) (b : H.relIndex K ≠ 0) : H.index ≠ 0 := by
  have := Subgroup.fintypeOfIndexNeZero a
  have := Subgroup.fintypeOfIndexNeZero b
  have : Finite (E ⧸ H) := .of_surjective (fun z : (E ⧸ (K ⊔ H)) × (K ⧸ H.subgroupOf K) => (z.1.out * z.2.out : E)) (QuotientGroup.mk_surjective.forall.2 fun g => by
    obtain ⟨k, m, h, n, e⟩ := (Subgroup.normal_mul K H).le (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : E ⧸ (K ⊔ H))))
    refine ⟨(g, (⟨k, m⟩ : K)), QuotientGroup.eq.2 ?_⟩
    rw [mul_inv_rev, mul_assoc, ← e, ← mul_assoc]
    exact mul_mem ((QuotientGroup.eq (s := H.subgroupOf K) (b := ⟨k, m⟩)).1 (QuotientGroup.out_eq' _)) n)
  exact Subgroup.index_ne_zero_of_finite
theorem ker_sup_index_ne_zero_of_pow_mem {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {k : ℕ} {π : E →* GL (Fin k) ℤ_[p]} (c : Continuous π) {H : Subgroup E}
    (cH : IsClosed (H : Set E)) {t : ℕ} (hH : ∀ g, g ^ p ^ t ∈ H) : (π.ker ⊔ H).index ≠ 0 := by
  classical
  let K : ℕ → Set E := fun n => {g | ∃ C, (π g).1 = 1 + (p : ℤ_[p]) ^ n • C}
  let Q : ℕ → E → Matrix (Fin k) (Fin k) (ZMod p) → Prop := fun n g A => ∃ C, (π g).1 = 1 + (p : ℤ_[p]) ^ n • C ∧ C.map PadicInt.toZMod = A
  have kk : ∀ n g, g ∈ K n ↔ ∀ i j, ‖((π g).1 - 1) i j‖ ≤ (p : ℝ) ^ (-n : ℤ) := fun n g => by
    simp only [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨C, e⟩ i j => ⟨C i j, by simp [e]⟩, fun h => by choose C h using h; exact ⟨.of C, eq_add_of_sub_eq' (Matrix.ext h)⟩⟩
  have q1 : ∀ n g g' A, Q n g A → Q n g' A → g'⁻¹ * g ∈ K (n + 1) := by
    rintro n g g' A ⟨C, e, a⟩ ⟨C', e', a'⟩
    have : ∀ i j, (p : ℤ_[p]) ∣ (C - C') i j := fun i j => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
      exact congrFun₂ (a.trans a'.symm) i j
    choose D h using this
    refine ⟨(π g'⁻¹).1 * .of D, ?_⟩
    rw [map_mul, Units.val_mul, show (π g).1 = (π g').1 + (p : ℤ_[p]) ^ (n + 1) • .of D by
      rw [e, e', pow_succ, mul_smul, add_assoc, ← smul_add, show C = C' + (p : ℤ_[p]) • .of D from eq_add_of_sub_eq' (Matrix.ext h)], mul_add, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_smul_comm]
  have q2 : ∀ n g A, Q (n + 1) g A → Q (n + 2) (g ^ p) A := by
    rintro n g A ⟨C, e, rfl⟩
    obtain ⟨r, h⟩ := exists_one_add_pow_eq_cubic_remainder ((p : ℤ_[p]) ^ (n + 1) • C) p
    obtain ⟨d, hd⟩ := hp.out.dvd_choose_self two_ne_zero (hp.out.two_le.lt_of_ne' p2)
    refine ⟨C + (p : ℤ_[p]) • (((d : ℤ_[p]) * p ^ n) • C ^ 2 + (p : ℤ_[p]) ^ (2 * n) • (C ^ 3 * r)), ?_, Matrix.ext fun i j => by simp⟩
    rw [map_pow, Units.val_pow_eq_pow_val, e, h, hd, smul_pow, smul_pow, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    match_scalars <;> ring
  have cc := fun i j => (((Units.continuous_val.comp c).sub (continuous_const (y := 1))).matrix_elem i j).norm
  have cK : ∀ n, IsClosed (K n) := fun n => by
    rw [show K n = ⋂ i, ⋂ j, {g | ‖((π g).1 - 1) i j‖ ≤ (p : ℝ) ^ (-n : ℤ)} from Set.ext fun g => by simp only [kk, Set.mem_iInter]; rfl]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (cc i j) continuous_const
  have an : Antitone K := antitone_nat_of_succ_le fun n g ⟨C, e⟩ => ⟨(p : ℤ_[p]) • C, by rw [e, pow_succ, mul_smul]⟩
  have q3 : ∀ n y A j, Q (n + 1) y A → Q (n + j + 1) (y ^ p ^ j) A := fun n y A j u => by
    induction j with
    | zero => simpa using u
    | succ j ih => rw [pow_succ, pow_mul]; exact q2 _ _ _ ih
  choose! N y hy using fun A (h : ∃ n g, Q (n + 1) g A) => h
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  have st : ∀ g ∈ K (M + t + 1), ∀ n, ∃ u ∈ H, u⁻¹ * g ∈ K (M + t + n + 1) := fun g m n => by
    induction n with
    | zero => exact ⟨1, one_mem _, by simpa using m⟩
    | succ n ih =>
      obtain ⟨u, s, C, e⟩ := ih
      obtain ⟨j, r⟩ := Nat.exists_eq_add_of_le (hM ⟨C.map PadicInt.toZMod, rfl⟩)
      have := q3 _ _ _ (j + n + t) (hy _ ⟨_, _, C, e, rfl⟩)
      rw [show N (C.map PadicInt.toZMod) + (j + n + t) = M + t + n by omega, pow_add, pow_mul] at this
      exact ⟨_, mul_mem s (hH _), by rw [mul_inv_rev, mul_assoc]; exact q1 _ _ _ _ ⟨C, e, rfl⟩ this⟩
  have := (π.ker ⊔ H).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (g := 1) ((eventually_all.2 fun i => eventually_all.2 fun j =>
    (isOpen_lt (cc i j) (continuous_const (y := (p : ℝ) ^ (-(M + t + 1 : ℕ) : ℤ)))).mem_nhds (by simpa using zpow_pos (Nat.cast_pos.2 hp.out.pos) _)).mono fun g m => by
      have cl := fun n => cH.inter ((cK n).preimage (continuous_inv.mul_const g))
      obtain ⟨u, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (H : Set E) ∩ (fun u => u⁻¹ * g) ⁻¹' K n) (fun n u a => ⟨a.1, an n.le_succ a.2⟩)
        (fun n => (st g ((kk _ g).2 fun i j => (m i j).le) n).imp fun u a => ⟨a.1, an (by omega) a.2⟩) (cl 0).isCompact cl
      rw [Set.mem_iInter] at h
      exact (mul_mem_cancel_left (Subgroup.mem_sup_right (inv_mem (h 0).1))).1 (Subgroup.mem_sup_left (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => norm_le_zero_iff.1
        (le_of_forall_pos_le_add fun ε e => (PadicInt.exists_pow_neg_lt p e).elim fun n q => (((kk n _).1 (h n).2 i j).trans q.le).trans_eq (zero_add _).symm)))))))
  exact Subgroup.index_ne_zero_of_finite
theorem powersFillOpenSubgroup_holds : LieTypeGroupsAndPowers := fun p _ p2 => by
  obtain ⟨m1, -, -, m4⟩ := smallGroupProperties_holds p p2
  refine ⟨⟨⟨fun σ m u => (wildInertiaAndTameGroup_holds p p2 _).2.1.2 fun a n => ?_⟩, padicInertiaSubgroup_closed p, fun B s q => ?_⟩, fun K K' a b => ⟨⟨fun x m g => ⟨a.1.conj_mem x m.1 g, b.1.conj_mem x m.2 g⟩⟩, closedSubgroupSmCondition_inf a.2 b.2⟩,
    fun U k π c => ⟨⟨inferInstance, closedSubgroupSmCondition_normalCore ⟨U.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage c), fun B s q => ?_⟩ U fun v a σ ⟨τ, r, e⟩ => ⟨_, π.normal_ker.conj_mem' τ r ⟨v, a⟩, e ▸ rfl⟩⟩, fun B H t b h i o => ?_⟩⟩
  · simpa [← isom_bar u.symm (u _ - _)] using (wildInertiaAndTameGroup_holds p p2 σ).2.1.1 m (u.symm a) ((isom_bar u.symm a).trans_le n)
  · have : CompactSpace B := isCompact_iff_compactSpace.1 q.isCompact
    have y := (m4 B B.subtype B.subtype 0 1 continuous_subtype_val continuous_subtype_val continuous_const (by rwa [Subgroup.range_subtype])).2
    rwa [Subgroup.map_comap_eq, Subgroup.range_subtype] at y
  · have : CompactSpace (B ⊓ U.toSubgroup : Subgroup _) := isCompact_iff_compactSpace.1 (q.inter U.isClosed).isCompact
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    refine Sm_mono₂ ?_ (m4 (B ⊓ U.toSubgroup : Subgroup _) (Subgroup.subtype _) (Subgroup.subtype _) k (π.comp (Subgroup.inclusion inf_le_right)) continuous_subtype_val continuous_subtype_val
      (c.comp (continuous_subtype_val.subtype_mk _)) (by
        rw [Subgroup.range_subtype]
        exact m1 B _ s fun o => U.toSubgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero ((Subgroup.inf_relIndex_left _ _).symm.trans o)))).1
    rintro _ ⟨τ, b, rfl⟩
    exact ⟨τ.2.1, ⟨τ, τ.2.2⟩, b, rfl⟩
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  have : CompactSpace U := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 b.isCompact
  refine index_ne_zero_of_sup_index_of_relIndex (ker_sup_index_ne_zero_of_pow_mem p2 (π := π.comp B.subtype) (c.comp continuous_subtype_val) (H := H.subgroupOf B) (h.preimage continuous_subtype_val) fun g => o g g.2) ?_
  rwa [← Subgroup.relIndex_subgroupOf (inf_le_right (a := π.ker)), Subgroup.inf_subgroupOf_right] at i
end ProPGrothendieck.CurvesOverTowers

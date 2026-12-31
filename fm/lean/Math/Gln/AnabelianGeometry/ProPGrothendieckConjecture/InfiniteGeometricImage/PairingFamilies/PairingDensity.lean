import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Classical
set_option maxHeartbeats 800000 in
theorem v1_of (pa : IntersectionNumbers) (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (ke : ExponentFiniteWithMultiplier) : V1 := by
  intro p _ Y G ⟨iG, E, _, _, _, _, κ, cκ, eG⟩ _ fo U a b o na nb np
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  rw [pairing_zero_iff h o] at np
  have aU : a ∈ U := by_contra fun m => np (u_off h o m b)
  have bU : b ∈ U := by_contra fun w => np ((u_ho h o aU).2.1 b w)
  have cG : ∀ k ∈ G, Continuous k := by rintro _ m; obtain ⟨e, rfl⟩ := eG.le m; exact cκ.comp (continuous_const.prodMk continuous_id)
  have hm := fun k m c => hasMultiplier_one_of_isOfFinOrder h (k := k) c (fo k m)
  obtain ⟨L, l0, l1, l2⟩ := v1_sq o
  have cr := fun n => (l1 n).1
  have nm := fun n => normal_of_Cr (cr n)
  have an : Antitone L := antitone_nat_of_succ_le fun n => (l1 n).2
  let Γ : Subgroup (Y.Q ⋊[.id _] MulAut Y.Q) := ⟨⟨⟨{γ | γ.2 ∈ G ∧ IsFrattiniTrivial p γ.2 ∧ γ.2 b = b ∧ γ.1 * γ.2 a * γ.1⁻¹ = a}, fun {s t} u v => ⟨mul_mem u.1 v.1, ⟨u.2.1.1.comp v.2.1.1, fun f w => (congrArg (· ∘ t.2) (u.2.1.2 f w)).trans (v.2.1.2 f w)⟩,
    (congrArg s.2 v.2.2.1).trans u.2.2.1, by simpa [mul_assoc] using (congrArg (s.1 * s.2 · * s.1⁻¹) v.2.2.2).trans u.2.2.2⟩⟩, one_mem _, ⟨continuous_id, fun _ _ => rfl⟩, rfl, by simp⟩,
    fun {s} u => ⟨inv_mem u.1, ⟨continuous_inv_mulAut_of_t2 u.2.1.1, fun f w => funext fun y => (congrFun (u.2.1.2 f w) _).symm.trans (congrArg f (s.2.apply_symm_apply y))⟩, s.2.symm_apply_eq.2 u.2.2.1.symm,
      s.2.injective (by simpa [mul_assoc] using congrArg (s.1⁻¹ * · * s.1) u.2.2.2.symm)⟩⟩
  have := fun n => @Fintype.ofFinite _ ((L n).quotient_finite_of_isOpen (cr n).1)
  obtain ⟨act, sm⟩ : ∃ _ : ∀ n, MulAction Γ (Y.Q ⧸ L n), ∀ n (γ : Γ) (y : Y.Q), γ • (y : Y.Q ⧸ L n) = ↑(γ.1.1 * γ.1.2 y) := ⟨fun n =>
    { smul := fun γ => Quotient.map' (fun y => γ.1.1 * γ.1.2 y) fun y z w => QuotientGroup.leftRel_apply.2 (by simpa [mul_assoc] using (cr n).2 _ γ.2.2.1.1 _ (QuotientGroup.leftRel_apply.1 w))
      one_smul := by rintro ⟨y⟩; exact congrArg QuotientGroup.mk (one_mul y)
      mul_smul := by rintro s t ⟨y⟩; exact congrArg QuotientGroup.mk (show s.1.1 * s.1.2 t.1.1 * s.1.2 (t.1.2 y) = s.1.1 * s.1.2 (_ * _) by rw [map_mul, mul_assoc]) }, fun _ _ _ => rfl⟩
  have sj := fun n => QuotientGroup.mk_surjective (s := L n)
  obtain ⟨φ, ph⟩ : ∃ φ : ∀ n, Y.Q ⧸ L n → ℚ_[p], ∀ n (g : Y.Q), φ n g = conjugateDensity I (L n) a b g := ⟨fun n x => conjugateDensity I (L n) a b x.out, fun n g => by
    obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul (L n) g
    simpa [e, mul_assoc] using conjugateDensity_invariant_of_hasMultiplier_one h (cr n) a b g (q := 1) (k := 1) (by simpa using hasMultiplier_conj_one (1 : Y.Q)) (by simp) rfl ((nm n).conj_mem _ w.2 g)⟩
  have ft : ∀ n (V : Subgroup Y.Q), Fintype (V ⧸ (L n).subgroupOf V) := fun n V => have := (L n).finiteIndex_of_finite_quotient; .ofFinite _
  obtain ⟨q₀, -, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ((pairing_pow_eq_mul_sum_conjugateDensity h (cr 0) a b 1 o l0 (m := 1) (n := 1) (by simpa) (by simpa)).symm.trans_ne (by simpa using np)))
  have ix : ∀ n (x : Y.Q ⧸ L n), (stabilizer Γ x).index ≠ 0 := fun n x => (index_stabilizer _ _).trans_ne (Set.ncard_ne_zero_of_mem (mem_orbit_self x))
  obtain ⟨c, hc⟩ : ∃ c, c = ‖(stabilizer Γ (↑(q₀.out.1⁻¹ * 1) : Y.Q ⧸ L 0)).index * φ 0 ↑(q₀.out.1⁻¹ * 1)‖ := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 (ix _ _)) (ph 0 _ ▸ n0))
  choose! s s1 s2 using fun n (g : Y.Q) (w : c ≤ ‖(stabilizer Γ (g : Y.Q ⧸ L n)).index * φ n g‖) => show ∃ y : Y.Q, (y : Y.Q ⧸ L n) = g ∧ c ≤ ‖(stabilizer Γ (y : Y.Q ⧸ L (n + 1))).index * φ (n + 1) y‖ by
    refine (sj _).exists.1 (exists_fiber_le_norm_index_stabilizer_mul (Subgroup.quotientMapOfLE (l1 n).2) (fun γ => (sj _).forall.2 fun y => by simp only [sm, Subgroup.quotientMapOfLE_apply_mk]) _
      (fun γ => (sj _).forall.2 fun y => by rw [sm, ph, ph, ← conjugateDensity_invariant_of_hasMultiplier_one h (cr _) a b y (hm _ γ.2.1 γ.2.2.1) γ.2.2.2.2 γ.2.2.2.1 (one_mem _), one_mul]) _ c0 (w.trans_eq ?_))
    obtain ⟨i0, i1⟩ := index_ne_zero_and_pow_index_mem (cr n)
    rw [ph, conjugateDensity, pairing_pow_eq_mul_sum_conjugateDensity h (cr _) a b g (cr n).1 (l1 n).2 (i1 _) (i1 _), ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 i0))]
    refine congrArg (‖_ * ·‖) (Finset.sum_bij (fun q _ => ↑(q.out.1⁻¹ * g)) (fun q _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, QuotientGroup.eq.2 (by simpa using (nm n).conj_mem' _ q.out.2 g)⟩) (fun q _ r _ e => ?_)
      ((sj _).forall.2 fun y m => ?_) fun _ _ => (ph _ _).symm)
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_left_inj, QuotientGroup.mk_inv, QuotientGroup.mk_inv, inv_inj] at e
      exact q.out_eq'.symm.trans (.trans (QuotientGroup.eq.2 (by exact (QuotientGroup.eq (s := L (n + 1))).1 e)) r.out_eq')
    · let z : L n := ⟨g * y⁻¹, (nm n).mem_comm (QuotientGroup.eq.1 (Finset.mem_filter.1 m).2)⟩
      obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul ((L (n + 1)).subgroupOf (L n)) z
      exact ⟨z, Finset.mem_univ _, by simp [e, z, (QuotientGroup.eq_one_iff w.1.1).2 w.2]⟩
  obtain ⟨t, t0, ts⟩ : ∃ t : ℕ → Y.Q, t 0 = q₀.out.1⁻¹ * 1 ∧ ∀ n, t (n + 1) = s n (t n) := ⟨Nat.rec _ s, rfl, fun _ => rfl⟩
  have t1 : ∀ n, c ≤ ‖(stabilizer Γ (t n : Y.Q ⧸ L n)).index * φ n (t n)‖ := fun n => by
    induction n with
    | zero => rw [t0, hc]
    | succ n i => rw [ts]; exact s2 n _ i
  have cl : ∀ {X : Type} [TopologicalSpace X] n {f f' : X → Y.Q}, Continuous f → Continuous f' → IsClosed {x | (f x : Y.Q ⧸ L n) = f' x} := fun n _ _ u v =>
    have := QuotientGroup.discreteTopology (cr n).1; isClosed_eq (QuotientGroup.continuous_mk.comp u) (QuotientGroup.continuous_mk.comp v)
  have dn : ∀ {m n}, m ≤ n → ∀ {y z : Y.Q}, (y : Y.Q ⧸ L n) = z → (y : Y.Q ⧸ L m) = z := fun w _ _ e => QuotientGroup.eq.2 (an w (QuotientGroup.eq.1 e))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {y : Y.Q | (y : Y.Q ⧸ L n) = t n}) (fun n y w => (dn n.le_succ w).trans (by rw [ts, s1 n _ (t1 n)])) (fun n => ⟨_, rfl⟩)
    (cl 0 continuous_id continuous_const).isCompact fun n => cl n continuous_id continuous_const
  replace hg : ∀ n, (g : Y.Q ⧸ L n) = t n := Set.mem_iInter.1 hg
  simp only [← hg, ph] at t1
  have nz : ∀ n, I (L n) (a ^ (L n).index) (g * b ^ (L n).index * g⁻¹) ≠ 0 := fun n z => by simpa [conjugateDensity, z, c0.not_ge] using t1 n
  let α : Γ := ⟨.inl a, one_mem G, ⟨continuous_id, fun _ _ => rfl⟩, rfl, by simp⟩
  let β : Γ := ⟨⟨b, conj b⁻¹⟩, iG ⟨_, rfl⟩, Pp_conj_mul (k := 1) _ ⟨continuous_id, fun _ _ => rfl⟩, by simp, by simp [mul_assoc]⟩
  have zα : α ∈ Subgroup.center Γ := Subgroup.mem_center_iff.2 fun γ => Subtype.ext (SemidirectProduct.ext (eq_mul_of_mul_inv_eq γ.2.2.2.2) (by simp [α]))
  have zβ : β ∈ Subgroup.center Γ := Subgroup.mem_center_iff.2 fun γ => Subtype.ext (SemidirectProduct.ext (by simp [β, γ.2.2.2.1, mul_assoc]) (MulEquiv.ext fun y => by simp [β, γ.2.2.2.1]))
  have pα : ∀ n (i : ℤ) (y : Y.Q), α ^ i • (y : Y.Q ⧸ L n) = ↑(a ^ i * y) := fun n i y => by simp [sm, α, ← map_zpow]
  have pβ : ∀ n (i : ℤ) (y : Y.Q), β ^ i • (y : Y.Q ⧸ L n) = ↑(y * b ^ i) := fun n i => by
    have : ∀ y : Y.Q, β • (y : Y.Q ⧸ L n) = ↑(y * b) := fun y => by simp [sm, β, mul_assoc]
    induction i using Int.induction_on with
    | zero => simp
    | succ i w => exact fun y => by rw [zpow_add_one, mul_smul, this, w, mul_assoc, ← zpow_one_add, add_comm]
    | pred i w => exact fun y => by rw [sub_eq_neg_add, zpow_add, mul_smul, w, zpow_neg_one, inv_smul_eq_iff, this, mul_assoc, ← zpow_add_one, neg_add_cancel_comm]
  let T := fun n => .zpowers α ⊔ stabilizer Γ (g : Y.Q ⧸ L n)
  let H := fun n => .zpowers β ⊔ T n
  have mT : ∀ n, ∀ γ ∈ T n, ∃ i : ℤ, γ • (g : Y.Q ⧸ L n) = ↑(a ^ i * g) := fun n γ m => let ⟨i, _, u, e⟩ := (pow_relIndex_mem_and_eq_zpow_mul_of_central _ zα).2 γ m; ⟨i, by rw [e, mul_smul, u, pα]⟩
  have bd : ∀ n, (H n).index ≠ 0 ∧ (H n).index ≤ c⁻¹ := fun n => by
    have kp : IsPGroup p (Γ ⧸ (toPermHom Γ (Y.Q ⧸ L n)).ker) := QuotientGroup.mk_surjective.forall.2 fun γ => by
      obtain ⟨_, -, w, j'⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr (cr n) γ.2.2.1.1)
      obtain ⟨j, rfl⟩ := j' (proP_surfaceGroup Y) γ.2.2.1
      obtain ⟨e, he⟩ := proP_surfaceGroup Y _ (cr n).1 (nm n)
      refine ⟨j + e, (QuotientGroup.eq_one_iff (γ ^ p ^ (j + e))).2 ?_⟩
      rw [MonoidHom.mem_ker, pow_add, pow_mul, map_pow, show toPermHom Γ _ (γ ^ p ^ j) = toPermHom Y.Q (Y.Q ⧸ L n) (γ ^ p ^ j).1.1 from Equiv.ext ((sj n).forall.2 fun y => (sm n _ y).trans (QuotientGroup.eq.2 (by
        simpa [mul_assoc, show (γ.1 ^ p ^ j).2 = _ from map_pow SemidirectProduct.rightHom _ _] using inv_mem (w y)))), ← map_pow, ← he, ← MonoidHom.mem_ker, ← Subgroup.normalCore_eq_ker, Subgroup.normalCore_eq_self]
      exact Subgroup.pow_index_mem _ _
    have := Finite.of_injective _ (QuotientGroup.kerLift_injective (toPermHom Γ (Y.Q ⧸ L n)))
    obtain ⟨e, he⟩ := kp.exists_card_eq
    obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow Fact.out).1 ((Subgroup.index_dvd_of_le (K := H n) fun γ m => Subgroup.mem_sup_right (Subgroup.mem_sup_right (show γ • _ = _ from DFunLike.congr_fun (MonoidHom.mem_ker.1 m) _))).trans he.dvd)
    obtain ⟨i, e2⟩ := mT n _ (pow_relIndex_mem_and_eq_zpow_mul_of_central _ zβ).1
    have e1 := (pow_relIndex_mem_and_eq_zpow_mul_of_central (stabilizer Γ (g : Y.Q ⧸ L n)) zα).1
    rw [← zpow_natCast, pβ, zpow_natCast] at e2
    rw [mem_stabilizer_iff, ← zpow_natCast, pα, zpow_natCast, QuotientGroup.mk_mul, mul_eq_right, QuotientGroup.eq_one_iff] at e1
    have := t1 n
    rw [← Subgroup.relIndex_mul_index (K := T n) le_sup_right, ← Subgroup.relIndex_mul_index (K := H n) le_sup_right, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_right_comm, norm_mul] at this
    replace this := this.trans (mul_le_of_le_one_left (norm_nonneg _) (v1_in h (cr n) a b g e1 (by
      rw [conj_pow]; simpa [mul_assoc] using mul_mem (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers a i)) (Subgroup.mem_sup_right ((nm n).conj_mem _ (QuotientGroup.eq.1 e2.symm) g)))))
    rw [hd] at this ⊢
    have p0 := pow_pos (Fact.out : p.Prime).pos d
    exact ⟨p0.ne', (le_inv_comm₀ (Nat.cast_pos.2 p0) c0).2 (by simpa using this)⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty fun n => (H n).index) ⟨⌊c⁻¹⌋₊, Set.forall_mem_range.2 fun n => Nat.le_floor (bd n).2⟩
  have st : ∀ n, H N ≤ H (N + n) := fun n => by
    have le : H (N + n) ≤ H N := sup_le_sup_left (sup_le_sup_left (fun γ m => (sm _ γ g).trans (dn (Nat.le_add_right N n) ((sm _ γ g).symm.trans m))) _) _
    have e := Subgroup.relIndex_mul_index le
    rw [show (H (N + n)).index = (H N).index from (hN.ge.trans' (le_csSup ⟨⌊c⁻¹⌋₊, Set.forall_mem_range.2 fun n => Nat.le_floor (bd n).2⟩ ⟨N + n, rfl⟩)).antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (bd _).1) (Dvd.intro_left _ e))] at e
    exact Subgroup.relIndex_eq_one.1 ((mul_eq_right₀ (bd N).1).1 e)
  let S := G ⊓ (stabilizer _ a ⊓ stabilizer _ (g * b * g⁻¹))
  let ρ := SemidirectProduct.rightHom.comp Γ.subtype
  have hS : (H N).map ρ ≤ S ⊔ In Y := by
    rintro _ ⟨γ, m, rfl⟩
    have cz : ∀ y : Y.Q, IsClosed {z | Commute z y} := fun y => isClosed_eq (continuous_mul_const y) (continuous_const_mul y)
    have cz' := fun n => (((cz a).preimage continuous_fst).inter ((cz b).preimage continuous_snd)).inter (cl (N + n) (continuous_const (y := γ.1.1 * γ.1.2 g)) ((continuous_fst.mul (continuous_const (y := g))).mul continuous_snd))
    obtain ⟨⟨u, v⟩, w⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n y w => by exact ⟨w.1, dn (Nat.le_succ _) w.2⟩) (fun n => by
      obtain ⟨j, δ, d, e⟩ := (pow_relIndex_mem_and_eq_zpow_mul_of_central _ zβ).2 γ (st n m)
      obtain ⟨i, d⟩ := mT _ δ d
      exact ⟨(a ^ i, b ^ j), ⟨(Commute.refl a).zpow_left i, (Commute.refl b).zpow_left j⟩, (sm _ γ g).symm.trans (by rw [e, mul_smul, d, pβ]; rfl)⟩) (cz' 0).isCompact cz'
    replace w := Set.mem_iInter.1 w
    have e : γ.1.1 * γ.1.2 g = u * g * v := inv_mul_eq_one.1 (by_contra fun z => let ⟨n, d⟩ := l2 _ isOpen_compl_singleton (Ne.symm z); d (an (Nat.le_add_left n N) (QuotientGroup.eq.1 (w n).2)) rfl)
    rw [← inv_mul_cancel_left (conj (u⁻¹ * γ.1.1)) (ρ γ)]
    refine mul_mem (Subgroup.mem_sup_right (inv_mem ⟨_, rfl⟩)) (Subgroup.mem_sup_left ⟨mul_mem (iG ⟨_, rfl⟩) γ.2.1, ?_, ?_⟩)
    · exact .trans (b := u⁻¹ * (γ.1.1 * γ.1.2 a * γ.1.1⁻¹) * u) (by simp [ρ, mul_assoc]) (by rw [γ.2.2.2.2, mul_assoc, ← (w 0).1.1.eq, inv_mul_cancel_left])
    · exact .trans (b := u⁻¹ * (γ.1.1 * γ.1.2 g) * γ.1.2 b * (u⁻¹ * (γ.1.1 * γ.1.2 g))⁻¹) (by simp [ρ, mul_assoc]) (by
        rw [e, γ.2.2.2.1, mul_assoc u, inv_mul_cancel_left, mul_assoc g, (w 0).1.2.eq]; simp [mul_assoc])
  obtain ⟨Na, ha⟩ := u_as' fn Y G iG cG a na
  obtain ⟨Nb, hb⟩ := u_as' fn Y G iG cG b nb
  obtain ⟨M, m1, m2, m3⟩ := exists_lefschetz_ne_zero_near_one (U := (Na ⊓ Nb).toSubgroup) (Na ⊓ Nb).isOpen
  have nI : (In Y).Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  let F : Subgroup Y.Q := ⟨⟨⟨{y | (orbit S y).Finite}, fun u v => (u.mul v).subset (by rintro _ ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, _, ⟨k, rfl⟩, (map_mul k.1 _ _).symm⟩)⟩,
    (Set.finite_singleton 1).subset (by rintro _ ⟨k, rfl⟩; exact map_one k.1)⟩, fun u => u.inv.subset (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp⟩)⟩
  have f1 : a ∈ F := (Set.finite_singleton a).subset (by rintro _ ⟨k, rfl⟩; exact k.2.2.1)
  have f2 : g * b * g⁻¹ ∈ F := (Set.finite_singleton _).subset (by rintro _ ⟨k, rfl⟩; exact k.2.2.2)
  refine ⟨g, by simpa [t0] using mul_mem (inv_mem q₀.out.2) (inv_mem (l0 (QuotientGroup.eq.1 (hg 0)))), F, ⟨S, inf_le_left, Subgroup.relIndex_ne_zero_trans (K := ρ.range ⊔ In Y) ?_ ?_, fun _ => .rfl, a, f1, _, f2,
    fun z => nz 0 (conj_pow (a := g) (b := b) ▸ u_cm h (cr 0).1 (z.pow_pow _ _))⟩, f1, f2, fun O w => let ⟨n, d⟩ := l2 O w.1 O.one_mem; ⟨_, d, _, cr n, mt (pairing_zero_iff h (cr n).1).1 (nz n)⟩⟩
  · rw [← QuotientGroup.ker_mk' (In Y), ← Subgroup.relIndex_map_map, ← MonoidHom.range_comp, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine fun z => (bd N).1 (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun γ m => ?_))
    rw [← Subgroup.comap_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact hS ⟨γ, m, rfl⟩
  rw [eG, MonoidHom.range_eq_map κ, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
  have := Subgroup.quotient_finite_of_isOpen ((ρ.range ⊔ In Y).comap κ) (Subgroup.isOpen_of_mem_nhds (g := 1) _ ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * κ e y ∈ M) fun y _ =>
    (m2.1.preimage (continuous_snd.inv.mul cκ)).mem_nhds (by simp)).mono fun e w => by
      have kG := eG.ge ⟨e, rfl⟩
      have pp := (m3 _ (cG _ kG) fun y => w y trivial).1
      have sm : ∀ y, (κ e y)⁻¹ * y ∈ Na ⊓ Nb := fun y => m1 (by simpa using inv_mem (w y trivial))
      obtain ⟨q, u⟩ := ha _ kG fun y => (sm y).1
      obtain ⟨r, v⟩ := hb _ kG fun y => (sm y).2
      show κ e ∈ ρ.range ⊔ In Y
      rw [← inv_mul_cancel_left (conj r⁻¹) (κ e)]
      exact mul_mem (Subgroup.mem_sup_right (inv_mem ⟨_, rfl⟩)) (Subgroup.mem_sup_left ⟨⟨⟨q⁻¹ * r, conj r⁻¹ * κ e⟩, mul_mem (iG ⟨_, rfl⟩) kG, Pp_conj_mul _ pp, conj_apply_eq_of_mem_closure_zpowers ke pp (hm _ kG pp) nb.1 v,
        by simpa [mul_assoc] using conj_apply_eq_of_mem_closure_zpowers ke pp (hm _ kG pp) na.1 u⟩, rfl⟩)))
  exact Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.SO.U

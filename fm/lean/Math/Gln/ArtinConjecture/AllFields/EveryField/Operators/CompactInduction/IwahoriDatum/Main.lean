import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.IwahoriDatum.BlockDecomposition
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Th.BlockIwahoriDecomposition
open _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.EF.Sh.Par _root_.ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory Topology Filter
open ArtinSoluble.Z.K.Ad (val val_eq)
variable {p N M m : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {B : Blk N M K} {Q : Subgroup (GA K N)}

theorem exists_prod {G : Type} [Group G] (H C : Subgroup G) (n : ∀ i ∈ H, ∀ k ∈ C, i⁻¹ * k * i ∈ C) :
    ∃ I : Subgroup G, ∀ x, x ∈ I ↔ ∃ q ∈ H, ∃ k ∈ C, x = q * k := by
  refine ⟨⟨⟨⟨{x | ∃ q ∈ H, ∃ k ∈ C, x = q * k}, ?_⟩, 1, one_mem _, 1, one_mem _, by simp⟩, ?_⟩, fun _ => .rfl⟩
  · rintro _ _ ⟨q, a, k, b, rfl⟩ ⟨q', a', k', b', rfl⟩
    exact ⟨_, mul_mem a a', _, mul_mem (n _ a' _ b) b', by group⟩
  · rintro _ ⟨q, a, k, b, rfl⟩
    exact ⟨_, inv_mem a, _, n _ (inv_mem a) _ (inv_mem b), by group⟩

theorem off_mem (g : GA K N) : part Tᶜ g ∈ (cong m K N).comap (part T) := by rw [Subgroup.mem_comap, part_compl]; exact one_mem _

theorem exists_co [NeZero m] {I : Subgroup (GA K N)} (lo : (cong m K N).comap (part T) ≤ I) (hi : I ≤ (cong 1 K N).comap (part T)) :
    ∃ I₀, IsCompactOpenSubgroupAt T I₀ ∧ I = I₀.comap (part T) := by
  have o : IsOpen (I : Set (GA K N)) := Subgroup.isOpen_mono lo (isOpen_cong.preimage (continuous_part T))
  have e : I = (I ⊓ (part T).eqLocus (.id _)).comap (part T) := Subgroup.ext fun g => by
    refine Iff.trans ?_ (and_iff_left part_idem).symm
    conv_lhs => rw [← part_mul_compl T g]
    exact I.mul_mem_cancel_right (lo (off_mem g))
  refine ⟨I ⊓ (part T).eqLocus (.id _), ⟨?_, by rw [← Subgroup.coe_comap, ← e]; exact o, fun _ h => h.2⟩, e⟩
  refine (isCompact_cong (p := 1)).of_isClosed_subset ((I.isClosed_of_isOpen o).inter (isClosed_eq (continuous_part T) continuous_id)) fun g h => ?_
  have e : part T g = g := h.2
  rw [← e]; exact hi h.1

theorem exists_height (pr : ∀ q ∈ Q, part T q ∈ blockParabolicSubgroup₃ B) (x : T × Fin N) :
    ∃ h : Q →* Multiplicative ℤ, ∀ q, WithZero.exp (h q).toAdd = if B.Has x.1 x.2 then 1 else val x.1.1 (q.1.val x.2 x.2) := by
  obtain ⟨⟨v, k⟩, i⟩ := x
  obtain ⟨f, e⟩ : ∃ f : Q →* WithZero (Multiplicative ℤ), ∀ q, f q = Valued.v (dl B v (evG v q.1).val i) :=
    ⟨⟨⟨fun q => Valued.v (dl B v (evG v q.1).val i), by simp⟩, fun a b => by
      simp [diagonalEntry_mul₂ (part_mem_parabolic_iff.1 (pr _ a.2) v k) (part_mem_parabolic_iff.1 (pr _ b.2) v k)]⟩, fun _ => rfl⟩
  have z (q) : f q ≠ 0 := ((Group.isUnit q).map f).ne_zero
  refine ⟨.mk' (fun q => .ofAdd (f q).log) fun a b => by rw [map_mul, WithZero.log_mul (z a) (z b)]; rfl, fun q => (WithZero.exp_log (z q)).trans ?_⟩
  rw [e, dl, apply_ite Valued.v, map_one]; rfl

theorem exists_heights (fin : T.Finite) (pr : ∀ q ∈ Q, part T q ∈ blockParabolicSubgroup₃ B)
    (int : ∀ q ∈ Q, ∀ v (i j : Fin N), B.Has v i → B.Has v j → val v (q.val i j) ≤ 1) {t} (ht : IsTau T B t) {τ : Q} (hτ : τ.1 = Cx.diag t)
    {I : Subgroup (GA K N)} (hI : ∀ q : Q, q.1 ∈ I ↔ part T q.1 ∈ cong 1 K N) :
    ∃ h : T × Fin N → Q →* Multiplicative ℤ, (∀ x, ∀ q : Q, q.1 ∈ I → h x q = 1) ∧
      (∀ q, (∀ x, h x q = 1) → ∃ n : ℕ, (τ ^ n * q * (τ ^ n)⁻¹).1 ∈ I) ∧ (τ.1 ∈ I ∨ ∃ x, IsUnit (h x τ).toAdd) := by
  choose h e using exists_height pr
  have le (x) (q : Q) (m : q.1 ∈ I) : (h x q).toAdd ≤ 0 := by
    rw [← WithZero.exp_le_exp, e, WithZero.exp_zero]; split_ifs
    exacts [le_rfl, intOn_of ((hI q).1 m) _ x.1.2 _ _]
  have ev (q : Q) (o : ∀ x, h x q = 1) : ∀ᶠ n : ℕ in atTop, IntOn T (τ ^ n * q * (τ ^ n)⁻¹).1 := by
    filter_upwards [fin.eventually_all.2 fun v _ => eventually_all.2 fun i => eventually_all.2 fun j => far (val v (q.1.val i j)) one_ne_zero] with n u
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, hτ]
    refine ht.up (pr _ q.2) n (fun v k i j c => ?_) u
    by_cases b : B.Has v j ∧ B.Has v i
    · exact int _ q.2 v i j b.2 b.1
    obtain rfl := (blockIndex_eq_iff.1 c).resolve_right b
    have := e (⟨v, k⟩, i) q
    rw [o, if_neg fun x => b ⟨x, x⟩] at this
    exact this.ge
  have key (q : Q) (o : ∀ x, h x q = 1) : ∃ n : ℕ, (τ ^ n * q * (τ ^ n)⁻¹).1 ∈ I :=
    ((ev q o).and (ev q⁻¹ fun x => by rw [map_inv, o, inv_one])).exists.imp fun n k => by rwa [hI, mem_max, ← Subgroup.coe_inv, conj_inv]
  have at_ (x) : (h x τ).toAdd = ex B x.1 x.2 := WithZero.exp_injective (by
    rw [e]; split_ifs with b
    · rw [ex_has b, WithZero.exp_zero]
    · rw [hτ, val_diag, Matrix.diagonal_apply_eq, ht.size _ x.1.2])
  refine ⟨h, fun x q m => ?_, key, ?_⟩
  · have := le x q⁻¹ (I.inv_mem m)
    rw [map_inv, toAdd_inv, neg_nonpos] at this
    exact toAdd_eq_zero.1 ((le x q m).antisymm this)
  by_cases! b : ∀ x : T × Fin N, B.Has x.1 x.2
  · obtain ⟨n, k⟩ := key τ fun x => toAdd_eq_zero.1 ((at_ x).trans (ex_has (b x)))
    rw [← pow_succ, pow_succ', mul_inv_cancel_right] at k
    exact .inl k
  · obtain ⟨x, b⟩ := b
    obtain ⟨j, u⟩ := ex_unit b
    exact .inr ⟨(x.1, j), by rwa [at_]⟩

theorem exists_datum [NeZero m] (fin : T.Finite) (lt : ∀ v ∈ T, v.valuation K m < 1) (pr : ∀ q ∈ Q, part T q ∈ blockParabolicSubgroup₃ B)
    (int : ∀ q ∈ Q, ∀ v (i j : Fin N), B.Has v i → B.Has v j → val v (q.val i j) ≤ 1)
    (op : ∀ q, part T q ∈ blockParabolicSubgroup₃ B → part T q ∈ cong m K N → q ∈ Q) {t} (ht : IsTau T B t) (hτ : Cx.diag t ∈ Q) :
    ∃ I, IwahoriDatum T Q I ((cong m K N).comap (part T)) {l | Opp m T B l} ⟨_, hτ⟩ := by
  have nor (i) (a : i ∈ (cong 1 K N).comap (part T)) (k) (b : k ∈ (cong m K N).comap (part T)) : i⁻¹ * k * i ∈ (cong m K N).comap (part T) := by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact conj_cong a b
  obtain ⟨I, e⟩ := exists_prod (Q ⊓ (cong 1 K N).comap (part T)) _ fun i a => nor i a.2
  have lo : (cong m K N).comap (part T) ≤ I := fun k b => (e k).2 ⟨1, one_mem _, k, b, (one_mul k).symm⟩
  have hi : I ≤ (cong 1 K N).comap (part T) := fun x hx => by
    obtain ⟨q, a, k, b, rfl⟩ := (e x).1 hx
    exact mul_mem a.2 (cong_anti (one_dvd m) b)
  have hI (q : Q) : q.1 ∈ I ↔ part T q.1 ∈ cong 1 K N := ⟨(hi ·), fun a => (e _).2 ⟨q, ⟨q.2, a⟩, 1, one_mem _, (mul_one _).symm⟩⟩
  have := fin.to_subtype
  refine ⟨I, exists_co lo hi, isOpen_cong.preimage (continuous_part T), lo, off_mem, fun i a => nor i (hi a), fun _ o => o.mem, fun x hx => ?_,
    fun q a => (hI _).2 (ht.up_max (pr _ q.2) (hi a)),
    fun _ => ht.down_opp lt, fun V hV => (ht.small fin lt hV).imp fun n h l o i a => h l o i (hi a), T × Fin N, inferInstance,
    exists_heights fin pr int ht rfl hI⟩
  obtain ⟨q, a, k, b, rfl⟩ := (e x).1 hx
  have b' := Subgroup.mem_comap.1 (inv_mem b)
  obtain ⟨l, o, c⟩ := exists_opp B fin lt b'
  exact ⟨_, Q.mul_mem a.1 (inv_mem (op _ c (by rw [map_mul]; exact mul_mem o.mem b'))), l, o, by group⟩

theorem main (X : Side p K) (fin : T.Finite) (le : B.V ⊆ T) {J : Subgroup (GA K M)} (co : IsCompactOpenSubgroupAt B.V J) (int : J ≤ cong 1 K M)
    (hQ : ∀ b, b ∈ Q ↔ ∃ g ∈ J, ∃ t, B.IsTri X (part T b) g t) {V} (hV : V ∈ 𝓝 (1 : GA K N)) :
    ∃ I C L τ, IwahoriDatum T Q I C L τ ∧ ∀ k ∈ C, part T k ∈ V := by
  obtain ⟨π, s, c, -, tri⟩ := exists_proj X (fin.subset le)
  obtain ⟨W, hW, sub⟩ := (mem_nhds_induced Subtype.val (1 : blockParabolicSubgroup₃ B) _).1 ((co.isOpen.preimage c).mem_nhds (by simp))
  obtain ⟨m, z, lt, deep⟩ := exists_deep fin (inter_mem hV hW)
  have : NeZero m := ⟨z⟩
  obtain ⟨t, ht⟩ := exists_tau B fin
  have hτ := (hQ _).2 ⟨1, one_mem _, ht.tri X fin le⟩
  refine (exists_datum (Q := Q) fin lt (fun q a => ?_) (fun q a v i j x y => ?_) (fun q a b => ?_) ht hτ).imp
    fun I h => ⟨(cong m K N).comap (part T), {l | Opp m T B l}, ⟨_, hτ⟩, h, fun k a => (deep _ a).1⟩
  · obtain ⟨g, -, s, h⟩ := (hQ q).1 a
    exact tri_mem h
  · obtain ⟨g, a, s, h⟩ := (hQ q).1 a
    obtain ⟨i, rfl⟩ := exists_idx x
    obtain ⟨j, rfl⟩ := exists_idx y
    have := h.block v x.1 i j
    rw [ev_part_apply, if_pos (le x.1)] at this
    rw [val_eq, this]; exact entry_mem_integers_of_mem_cong (int a) i j v
  · refine (hQ q).2 ⟨_, ?_, _, tri ⟨_, a⟩⟩
    rw [← (tri ⟨_, a⟩).at_]; exact @sub ⟨_, a⟩ (deep _ b).2

end ArtinAllFields.EF.Op.Th.BlockIwahoriDecomposition

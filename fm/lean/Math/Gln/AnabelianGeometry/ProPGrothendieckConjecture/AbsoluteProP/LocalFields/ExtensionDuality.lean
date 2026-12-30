import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.LiftingTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E]
theorem f2_ext {A : Type} [Group A] {X : Type} [Group X] {T V : Subgroup X} (f : T →* A) (h : ∀ t : T, t.1 ∈ V → f t = 1) : ∃ F : X → A, ∀ t : T, ∀ v ∈ V, F (t * v) = f t := by
  classical
  refine ⟨fun x => if u : ∃ t : T, t.1⁻¹ * x ∈ V then f u.choose else 1, fun t v m => ?_⟩
  have u : ∃ s : T, s.1⁻¹ * (t * v) ∈ V := ⟨t, by simpa using m⟩
  simp only [dif_pos u]
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact h _ (by simpa [mul_assoc] using mul_mem u.choose_spec (inv_mem m))
theorem exists_crossedMap_extension₂ (q : E →* G0 p) (H : Subgroup E) : Gd (q.comp H.subtype) ↔ ∀ f : (H ⊓ q.ker :) →* (Qb p)ˣ, IsLocallyConstant f → (∀ e ∈ H, ∀ t u : (H ⊓ q.ker :), u.1 = e * t * e⁻¹ → f u = q e • f t) →
    ∃ b, IsCrossedMap₂ (q.comp H.subtype) b ∧ ∀ t, b ⟨t.1, t.2.1⟩ = f t :=
  ⟨fun h f a b => (h (f.comp (.mk' (fun t => ⟨t.1.1, t.1.2, t.2⟩) fun _ _ => rfl)) (a.comp_continuous (by fun_prop : Continuous fun t : (q.comp H.subtype).ker => (⟨t.1.1, t.1.2, t.2⟩ : (H ⊓ q.ker :))))
    fun e _ _ v => b e e.2 _ _ (congrArg Subtype.val v)).imp fun _ u => ⟨u.1, fun t => u.2 ⟨⟨t.1, t.2.1⟩, t.2.2⟩⟩,
  fun h f a b => (h (f.comp (.mk' (fun t => ⟨⟨t.1, t.2.1⟩, t.2.2⟩) fun _ _ => rfl)) (a.comp_continuous (by fun_prop : Continuous fun t : (H ⊓ q.ker :) => (⟨⟨t.1, t.2.1⟩, t.2.2⟩ : (q.comp H.subtype).ker)))
    fun e m _ _ v => b ⟨e, m⟩ _ _ (Subtype.ext v)).imp fun _ u => ⟨u.1, fun t => u.2 ⟨t.1.1, t.1.2, t.2⟩⟩⟩
theorem f2_v [Pf E] {A : Type} [Group A] {T : Subgroup E} {f : T →* A} (h : IsLocallyConstant f) {W : Set E} (o : IsOpen W) (m : 1 ∈ W) :
    ∃ V : Subgroup E, V.Normal ∧ IsOpen (V : Set E) ∧ (V : Set E) ⊆ W ∧ ∀ t : T, t.1 ∈ V → f t = 1 := by
  obtain ⟨U, a, b⟩ := isOpen_induced_iff.1 (h.isOpen_fiber 1)
  obtain ⟨V, c⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter a) ⟨m, b.ge (map_one f)⟩
  exact ⟨V.toSubgroup, V.isNormal', V.isOpen, fun _ u => (c u).1, fun t u => b.le (c u).2⟩
theorem f2_holds : F2 := by
  intro p _ G _ c ⟨H₀, h₀⟩ ch h
  have : Nonempty c := ⟨⟨_, h₀⟩⟩
  have K : ∀ C : Set (G0 p × G0 p), IsClosed C → (∀ H ∈ c, ∃ x ∈ H, x ∈ C) → ∃ x ∈ sInf c, x ∈ C := fun C a b =>
    (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun H : c => (H.1 : Set (G0 p × G0 p)) ∩ C) (fun i j => (ch.total i.2 j.2).elim (fun l => ⟨i, subset_rfl, Set.inter_subset_inter_left _ l⟩)
      fun l => ⟨j, Set.inter_subset_inter_left _ l, subset_rfl⟩) (fun i => b i i.2) (fun i => ((h i i.2).1.1.inter a).isCompact) fun i => (h i i.2).1.1.inter a).imp fun x u =>
      ⟨mem_sInf.2 fun H v => (Set.mem_iInter.1 u ⟨H, v⟩).1, (Set.mem_iInter.1 u ⟨_, h₀⟩).2⟩
  have cl : IsClosed ((sInf c : Subgroup _) : Set (G0 p × G0 p)) := coe_sInf c ▸ isClosed_biInter fun H u => (h H u).1.1
  refine ⟨⟨cl, ((map_mono (sInf_le h₀)).trans (h _ h₀).1.2.1.le).antisymm fun g m => K {x | x.2 = g} (isClosed_eq continuous_snd continuous_const) fun H u => (h H u).1.2.1.ge m,
    fun x m => (h _ h₀).1.2.2 x (sInf_le h₀ m)⟩, (exists_crossedMap_extension₂ _ _).2 fun f a b => ?_⟩
  generalize hq : MonoidHom.snd (G0 p) (G0 p) = q at *
  have cq : Continuous q := hq ▸ continuous_snd
  have ck : IsClosed (q.ker : Set (G0 p × G0 p)) := isClosed_singleton.preimage cq
  have := profinite_of_isClosed₂ (H := sInf c ⊓ q.ker) (cl.inter ck)
  obtain ⟨V, _, o, v, w⟩ := f2_v a (a.range_finite.isOpen_biInter fun z _ => (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z.1).preimage cq) (by simp)
  obtain ⟨F, hF⟩ := f2_ext f w
  obtain ⟨H, u, k⟩ := not_forall₂.1 (mt (K _ ((isOpen_mono (le_sup_right (a := sInf c)) o).isClosed_compl.union (ck.inter (isOpen_mono (le_sup_right (a := sInf c ⊓ q.ker)) o).isClosed_compl)))
    fun ⟨x, m, n⟩ => n.elim (· (mem_sup_left m)) fun n => n.2 (mem_sup_left ⟨m, n.1⟩))
  have d : ∀ t : (H ⊓ q.ker :), ∃ s : (sInf c ⊓ q.ker :), ∃ y ∈ V, t.1 = s * y := fun t => (mem_sup_of_normal_right.1 (by_contra fun n => k ⟨t, t.2.1, .inr ⟨t.2.2, n⟩⟩)).elim fun s ⟨m, y, n, e⟩ => ⟨⟨s, m⟩, y, n, e.symm⟩
  obtain ⟨B, b1, b2⟩ := (exists_crossedMap_extension₂ q H).1 (hq ▸ (h H u).2) (.mk' (fun t => F t) fun s t => by
      obtain ⟨s', y, m, e⟩ := d s
      obtain ⟨t', z, n, e'⟩ := d t
      rw [coe_mul, e, e', hF _ _ m, hF _ _ n, ← map_mul, ← hF _ _ (mul_mem (‹V.Normal›.conj_mem' y m t') n)]; simp [mul_assoc])
    (isLocallyConstant_of_mul_mem_invariant (M := V.subgroupOf _) (o.preimage continuous_subtype_val) fun t z n => by
      obtain ⟨s, y, m, e⟩ := d t
      change F (t.1 * z) = F t
      rw [e, hF _ _ m, mul_assoc]; exact hF _ _ (mul_mem m n)) fun e m t t' r => by
      obtain ⟨s, y, n, l⟩ := d t
      obtain ⟨g, i, z, j, rfl⟩ := mem_sup_of_normal_right.1 (by_contra fun n => k ⟨e, m, .inl n⟩)
      change F t' = _ • F t
      rw [r, l, hF _ _ n, map_mul, mul_smul, show q z • f s = f s from Units.ext (Set.mem_iInter₂.1 (v j) _ ⟨s, rfl⟩), ← b g i s ⟨_, (sInf c).mul_mem (mul_mem i s.2.1) (inv_mem i), q.normal_ker.1 _ s.2.2 g⟩ rfl,
        ← hF _ _ (‹V.Normal›.1 _ (mul_mem (mul_mem (‹V.Normal›.conj_mem' z j s) n) (inv_mem j)) g)]; simp [mul_assoc]
  exact ⟨B ∘ inclusion (sInf_le u), ⟨b1.1.comp_continuous (continuous_inclusion (show sInf c ≤ H from sInf_le u)), fun x y => b1.2 (inclusion _ x) (inclusion _ y)⟩, fun t =>
    (b2 ⟨t, sInf_le u t.2.1, t.2.2⟩).trans ((congrArg F (mul_one _).symm).trans (hF t 1 (one_mem _)))⟩
theorem f2_of (_ : L1) (_ : L4) (_ : BU) (_ : F1) : F2 := f2_holds
theorem exists_normal_central_elementary_quotient {Γ : Type} [Group Γ] [Finite Γ] (P T : Subgroup Γ) [P.Normal] [T.Normal] (l : T ≤ P) (h : IsPGroup p P) (n : T ≠ ⊥) : ∃ M : Subgroup Γ, M.Normal ∧ ¬ T ≤ M ∧ ∀ a ∈ T, a ^ p ∈ M ∧ ∀ g ∈ P, ⁅g, a⁆ ∈ M := by
  obtain ⟨k, S, ⟨a, b⟩, c⟩ := (Subgroup.nilpotent_iff_finite_descending_central_series P).1 h.isNilpotent
  have s : ¬ T ≤ ⁅T, P⁆ := fun u => n (eq_bot_iff.2 (by
    rw [← Subgroup.map_bot P.subtype, ← c]
    clear c
    induction k with
    | zero => exact fun x m => ⟨⟨x, l m⟩, a.ge trivial, rfl⟩
    | succ k ih => exact u.trans (commutator_le.2 fun x m g v => (ih m).elim fun y w => ⟨_, b y k w.1 ⟨g, v⟩, w.2 ▸ rfl⟩)))
  let π := QuotientGroup.mk' ⁅T, P⁆
  have z : ∀ x ∈ T, ∀ y ∈ P, Commute (π x) (π y) := fun x u y v => commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 (commutator_mem_commutator u v))
  refine ⟨⟨⟨⟨{x | ∃ b ∈ T, π x = π b ^ p}, fun ⟨x, u, e⟩ ⟨y, v, f⟩ => ⟨_, mul_mem u v, by rw [map_mul, e, f, map_mul, (z x u y (l v)).mul_pow]⟩⟩, 1, one_mem _, by simp⟩,
    fun ⟨x, u, e⟩ => ⟨_, inv_mem u, by simp only [map_inv, e, inv_pow]⟩⟩, ⟨fun x ⟨y, u, e⟩ g => ⟨_, ‹T.Normal›.1 y u g, by simp only [map_mul, map_inv, e, conj_pow]⟩⟩, fun u => s fun x m => ?_,
    fun x u => ⟨⟨x, u, map_pow ..⟩, fun g v => ⟨1, one_mem _, by rw [map_commutatorElement, (z x u g v).symm.commutator_eq]; simp⟩⟩⟩
  obtain ⟨j, e⟩ := IsPGroup.iff_card.1 h
  have : ∀ i, ∃ b ∈ T, π x = π b ^ p ^ i := fun i => by
    induction i with
    | zero => exact ⟨x, m, by simp⟩
    | succ i ih => exact ih.elim fun y v => (u v.1).imp fun w t => ⟨t.1, by rw [v.2, t.2, ← pow_mul, pow_succ']⟩
  obtain ⟨y, v, w⟩ := this j
  exact (QuotientGroup.eq_one_iff x).1 (w.trans (by rw [← map_pow, ← e, show y ^ _ = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, l v⟩ : P))), map_one]))
theorem exists_closed_inf_ker_eq_sup_ker_eq_top [Pf E] (du : ComplementOfCharacterExtension) {q : E →* G0 p} (c : Continuous q) (o : IsOpen (q.range : Set (G0 p))) (gd : Gd q) {V : Subgroup E} [V.Normal] (oV : IsOpen (V : Set E))
    (h : ∀ a ∈ q.ker, (∃ n, a ^ p ^ n ∈ V) ∧ ∀ b ∈ q.ker, a * b * (b * a)⁻¹ ∈ V) : ∃ S : Subgroup E, IsClosed (S : Set E) ∧ S ⊓ q.ker = V ⊓ q.ker ∧ S ⊔ q.ker = ⊤ := by
  have : IsClosed ((V ⊓ q.ker : Subgroup E) : Set E) := (V.isClosed_of_isOpen oV).inter (isClosed_singleton.preimage c)
  have : ProPGrothendieck.MeasureValuedCocycles.Pf E := {}
  obtain ⟨Q, _, _, _, π, s, k⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq (V ⊓ q.ker) inferInstance ‹_›
  replace k : ∀ x, π x = 1 ↔ x ∈ V ⊓ q.ker := SetLike.ext_iff.1 k
  have qm := π.continuous.isClosedMap.isQuotientMap π.continuous s
  obtain ⟨r, e⟩ : ∃ r : Q →* G0 p, ∀ x, r (π x) = q x := ⟨_, π.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨q, fun x u => ((k x).1 u).2⟩⟩
  have m : ∀ x, π x ∈ r.ker ↔ x ∈ q.ker := fun x => by simp [e]
  have := V.quotient_finite_of_isOpen oV
  obtain ⟨S, a, b, d⟩ := du p Q r (qm.continuous_iff.2 (c.congr fun x => (e x).symm)) ⟨.of_injective (fun x => ((Function.surjInv s x.1 : E) : E ⧸ V)) fun x y u => Subtype.ext (inv_mul_eq_one.1 (by
      simpa [Function.surjInv_eq] using (k _).2 ⟨QuotientGroup.eq.1 u, (m _).1 (by simpa [Function.surjInv_eq] using mul_mem (inv_mem x.2) y.2)⟩)), Subtype.forall.2 (s.forall.2 fun x u => (h x ((m x).1 u)).1.imp fun n v =>
      Subtype.ext ((map_pow π _ _).symm.trans ((k _).2 ⟨v, pow_mem ((m x).1 u) _⟩))), inferInstance, s.forall.2 fun x u => s.forall.2 fun y v => mul_inv_eq_one.1 (by
      rw [m] at u v; simpa using (k _).2 ⟨(h x u).2 y v, q.ker.mul_mem (mul_mem u v) (inv_mem (mul_mem v u))⟩)⟩ (by
      rwa [MonoidHom.coe_range, ← s.range_comp, show r ∘ π = q from funext e]) fun f a b => by
    obtain ⟨B, b1, b2⟩ := gd (f.comp ((π.toMonoidHom.comp q.ker.subtype).codRestrict _ fun x => (m x).2 x.2)) (a.comp_continuous ((π.continuous.comp continuous_subtype_val).subtype_mk _))
      fun x t u v => e x ▸ b (π x) _ _ (by simp [v])
    have : ∀ x, B (Function.surjInv s (π x)) = B x := fun x => by
      have u := (k (x⁻¹ * Function.surjInv s (π x))).1 (by simp [Function.surjInv_eq])
      rw [← mul_inv_cancel_left x (Function.surjInv s _), b1.2, (b2 ⟨_, u.2⟩).trans ((congrArg f (Subtype.ext ((k _).2 u))).trans f.map_one)]; simp
    exact ⟨B ∘ Function.surjInv s, ⟨fun U => qm.isOpen_preimage.1 ((congrArg IsLocallyConstant (funext this)).mpr b1.1 U), s.forall₂.2 fun x y => by
      simp only [← map_mul, Function.comp, this, e, b1.2]⟩, Subtype.forall.2 (s.forall.2 fun x u => (this x).trans (b2 ⟨x, (m x).1 u⟩))⟩
  have n : q.ker = r.ker.comap π.toMonoidHom := Subgroup.ext fun x => (m x).symm
  exact ⟨S.comap π.toMonoidHom, a.preimage π.continuous, Subgroup.ext fun x => (and_congr_right' (m x).symm).trans ((SetLike.ext_iff.1 b (π x)).trans (k x)), by rw [n, comap_sup_eq _ _ _ s, d, comap_top]⟩
theorem f4_of (l1 : L1) (l4 : L4) (_ : BU) (du : ComplementOfCharacterExtension) (f0 : F0) (f1 : F1) (f3 : F3) : F4 := by
  intro p _ G o H t ⟨hy, gd⟩ m n
  have e1 := f1 p G o H hy
  obtain ⟨c, s, k⟩ := hy
  obtain ⟨-, -, -, wl, w⟩ := l1 p
  obtain ⟨_, w⟩ := w (WildInertia₂ p) (by simp)
  have := profinite_of_isClosed₂ c
  generalize hq : (MonoidHom.snd (G0 p) (G0 p)).comp H.subtype = q at gd
  replace hq : ∀ x, q x = x.1.2 := fun x => hq ▸ rfl
  have cq : Continuous q := continuous_subtype_val.snd.congr fun x => (hq x).symm
  have rq : q.range = G := s ▸ Subgroup.ext fun g => ⟨fun ⟨x, u⟩ => ⟨x, x.2, (hq x).symm.trans u⟩, fun ⟨x, u, v⟩ => ⟨⟨x, u⟩, (hq _).trans v⟩⟩
  let a := (MonoidHom.fst _ _).comp H.subtype
  have ca : Continuous a := continuous_subtype_val.fst
  have kk : ∀ x ∈ q.ker, a x ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ⊓ CyclotomicCharacterKernel p := fun x u => by simpa [a, ← hq, show q x = 1 from u] using k x x.2
  have ai : ∀ x ∈ q.ker, ∀ y ∈ q.ker, a x = a y → x = y := fun x u y v e => Subtype.ext (Prod.ext e (by rw [← hq, ← hq, u, v]))
  have kw : q.ker ≤ (WildInertia₂ p).comap a := fun x u => (map_subtype_le _ (kk x u).1).2
  have pp : ∀ V : Subgroup H, IsOpen (V : Set H) → ∃ n, ∀ x ∈ (WildInertia₂ p).comap a, x ^ p ^ n ∈ V := fun V u => by
    obtain ⟨U, u1, u2⟩ := isOpen_induced_iff.1 u
    obtain ⟨A, B, a1, b1, a2, b2, v⟩ := isOpen_prod_iff.1 u1 1 1 (u2.ge V.one_mem)
    refine (exists_pow_pow_mem_of_Op_eq_bot w (l4 p) (a1.inter b1) ⟨a2, b2⟩).imp fun n z x y => u2.le (v ⟨(z _ y).1, (z _ ?_).2⟩)
    simpa using mul_mem (inv_mem (show _ ∈ WildInertia₂ p from (map_subtype_le _ (k x x.2).1).2)) (show x.1.1 ∈ WildInertia₂ p from y)
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (⟨_, m⟩ : H))) fun h => n (congrArg a h).symm
  have := U.isNormal'
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let π := QuotientGroup.mk' U.toSubgroup
  obtain ⟨M, _, m2, m3⟩ := @exists_normal_central_elementary_quotient p _ _ _ _ (((WildInertia₂ p).comap a).map π) (q.ker.map π) (.map inferInstance _ (QuotientGroup.mk'_surjective _)) (.map inferInstance _ (QuotientGroup.mk'_surjective _)) (map_mono kw)
    (by rintro ⟨_, x, v, rfl⟩; exact (pp _ U.isOpen).imp fun n z => Subtype.ext ((QuotientGroup.eq_one_iff _).2 (z x v))) fun e => u ((QuotientGroup.eq_one_iff _).1 (e.le ⟨_, hq _, rfl⟩)) rfl
  have oM : IsOpen (M.comap π : Set H) := isOpen_mono ((QuotientGroup.ker_mk' _).ge.trans (ker_le_comap π M)) U.isOpen
  have m4 : ∀ x ∈ q.ker, x ^ p ∈ M.comap π ⊓ q.ker ∧ ∀ g ∈ (WildInertia₂ p).comap a, g * x * g⁻¹ * x⁻¹ ∈ M.comap π ⊓ q.ker := fun x v =>
    ⟨⟨(m3 _ ⟨x, v, rfl⟩).1, pow_mem v p⟩, fun g y => ⟨(m3 _ ⟨x, v, rfl⟩).2 _ ⟨g, y, rfl⟩, q.ker.mul_mem (q.normal_ker.1 x v g) (inv_mem v)⟩⟩
  replace m2 := mt map_le_iff_le_comap.2 m2
  have : (M.comap π).Normal := inferInstance
  generalize M.comap π = N at oM m2 m4 this
  have fi : ∀ V : Subgroup H, IsOpen (V : Set H) → (V ⊓ q.ker).relIndex q.ker ≠ 0 := fun V v => by
    have := V.quotient_finite_of_isOpen v
    have : V.FiniteIndex := finiteIndex_of_finite_quotient
    rw [inf_relIndex_right]; exact FiniteIndex.index_ne_zero
  have := (f0 p H q (N ⊓ q.ker) cq (rq ▸ o) inferInstance (fi N oM) fun x v => ⟨(m4 x v).1, fun y z => (m4 y z).2 x (kw v)⟩).to_subtype
  by_contra! bad
  choose f g1 f2 f4 using fun S : {S : Subgroup H | IsClosed (S : Set H) ∧ S ⊓ q.ker = N ⊓ q.ker ∧ S ⊔ q.ker = ⊤} => show ∃ f : (N ⊓ q.ker :) →* (Qb p)ˣ, IsLocallyConstant f ∧
      (∀ e (t u : (N ⊓ q.ker :)), u.1 = e * t.1 * e⁻¹ → f u = q e • f t) ∧ ∀ b : H → _, (IsLocallyConstant fun x : S.1 => b x) → (∀ x ∈ S.1, ∀ y ∈ S.1, b (x * y) = b x * q x • b y) → ∃ t : (N ⊓ q.ker :), b t ≠ f t by
    obtain ⟨S, s1, s2, s3⟩ := S
    have hy : IsCongruentPairSubgroup G (S.map H.subtype) := ⟨(s1.isCompact.image continuous_subtype_val).isClosed, by
      rw [map_map, show (MonoidHom.snd _ _).comp H.subtype = q from MonoidHom.ext fun x => (hq x).symm, ← rq, MonoidHom.range_eq_map, ← s3, Subgroup.map_sup, (map_eq_bot_iff q.ker).2 le_rfl, sup_bot_eq],
      fun x v => k x (map_subtype_le _ v)⟩
    by_contra! z
    refine bad _ ((map_subtype_le _).lt_of_ne fun e => m2 fun x v => (s2.le ⟨(mem_map_iff_mem H.subtype_injective).1 (e.ge x.2), v⟩).1) ⟨hy, (exists_crossedMap_extension₂ _ _).2 fun f a1 a2 => ?_⟩
    let j : (N ⊓ q.ker :) →* (S.map H.subtype ⊓ (MonoidHom.snd _ _).ker :) := .mk' (fun t => ⟨t.1.1, ⟨_, (s2.ge t.2).1, rfl⟩, (hq _).symm.trans t.2.2⟩) fun _ _ => rfl
    have lj : IsLocallyConstant (f.comp j) := a1.comp_continuous (continuous_subtype_val.subtype_val.subtype_mk _)
    obtain ⟨b, b1, b2, b3⟩ := z (f.comp j) lj fun e t u v => by
      obtain ⟨x, y, r⟩ := (f1 p G o _ hy).ge (e1.le ⟨e, e.2, rfl⟩)
      obtain ⟨V, -, v1, -, v2⟩ := f2_v lj isOpen_univ trivial
      obtain ⟨i, v3⟩ := pp V v1
      have kc : ∀ y ∈ H, y.1 • f (j t) = y.2 • f (j t) := fun y l => by
        rw [← inv_mul_cancel_right y.1 y.2, mul_smul]
        exact Units.ext (mem_iInf.1 (k y l).2 i ⟨_, show (y.2 • f (j t)).1 ^ _ = 1 by
          rw [← Units.val_pow_eq_pow_val, ← smul_pow', ← map_pow, ← map_pow, show f (j _) = 1 from v2 (t ^ p ^ i) (v3 _ (kw t.2.2))]; simp⟩)
      rw [hq, MonoidHom.comp_apply, MonoidHom.comp_apply, ← kc _ e.2, ← show x.1 = e.1.1 from r, kc x (map_subtype_le _ y)]
      exact a2 x y _ _ (Prod.ext ((congrArg a v).trans (by rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, show x.1 = _ from r]; rfl)) ((j u).2.2.trans (by simp [show (j t).1.2 = 1 from (j t).2.2])))
    have mS : ∀ x : S.map H.subtype, inclusion (map_subtype_le _) x ∈ S := fun x => (mem_map_iff_mem H.subtype_injective).1 x.2
    exact ⟨fun x => b (inclusion (map_subtype_le _) x), ⟨b1.comp_continuous ((continuous_inclusion (map_subtype_le S)).subtype_mk mS), fun x y => (b2 _ (mS x) _ (mS y)).trans (by rw [hq]; rfl)⟩,
      fun t => b3 ⟨_, s2.le ⟨mS ⟨t, t.2.1⟩, (hq _).trans t.2.2⟩⟩⟩
  choose V v0 v1 v2 v3 using fun S => f2_v (g1 S) oM N.one_mem
  let K := ((⨅ S, (f S).ker).map (N ⊓ q.ker).subtype) ⊔ (N ⊓ ⨅ S, V S)
  have nK : ((⨅ S, (f S).ker).map (N ⊓ q.ker).subtype).Normal := ⟨by
    rintro _ ⟨x, v, rfl⟩ g
    exact ⟨⟨_, Normal.conj_mem inferInstance _ x.2 g⟩, mem_iInf.2 fun S => (f2 S g x _ rfl).trans (by rw [show f S x = 1 from mem_iInf.1 v S, smul_one]), rfl⟩⟩
  have := normal_iInf_normal v0
  have oK : IsOpen (K : Set H) := isOpen_mono le_sup_right (oM.inter (coe_iInf (S := V) ▸ isOpen_iInter_of_finite v1 :))
  have kN : K ≤ N := sup_le ((map_subtype_le _).trans inf_le_left) inf_le_left
  have kf : ∀ S (x : (N ⊓ q.ker :)), x.1 ∈ K → f S x = 1 := fun S x v => by
    obtain ⟨_, ⟨y, v, rfl⟩, z, l, e⟩ := mem_sup_of_normal_right.1 v
    rw [← mul_inv_cancel_left y x, map_mul, show f S y = 1 from mem_iInf.1 v S, v3 S _ (by simpa [← e] using mem_iInf.1 l.2 S), mul_one]
  refine (exists_closed_inf_ker_eq_sup_ker_eq_top du cq (rq ▸ o) gd oK fun x v => ⟨(pp K oK).imp fun n z => z x (kw v), fun y z => mem_sup_left ⟨⟨_, (m4 y z).2 x (kw v)⟩, mem_iInf.2 fun S => ?_, by simp [mul_assoc]⟩⟩).elim fun S₁ ⟨s1, s2, s3⟩ => ?_
  swap
  · have o1 := isOpen_of_sup_eq_top_of_relIndex_ne_zero s1 (s2 ▸ fi K oK) s3
    let S : {S : Subgroup H | IsClosed (S : Set H) ∧ S ⊓ q.ker = N ⊓ q.ker ∧ S ⊔ q.ker = ⊤} := ⟨N ⊓ q.ker ⊔ S₁, isClosed_of_isOpen _ (isOpen_mono le_sup_right o1), le_antisymm (fun x v => by
      obtain ⟨y, l, z, r, rfl⟩ := mem_sup_of_normal_left.1 v.1
      exact mul_mem l (inf_le_inf_right _ kN (s2.le ⟨r, (q.ker.mul_mem_cancel_left l.2).1 v.2⟩))) (le_inf le_sup_left inf_le_right), by rw [sup_assoc, s3, sup_top_eq]⟩
    obtain ⟨F, hF⟩ := f2_ext (V := S₁) (f S) fun x v => kf S x (s2.le ⟨v, x.2.2⟩).1
    have d : ∀ x ∈ S.1, ∃ y : (N ⊓ q.ker :), ∃ z ∈ S₁, y * z = x := fun x v => (mem_sup_of_normal_left.1 v).elim fun y l => ⟨⟨y, l.1⟩, l.2⟩
    refine (f4 S F (isLocallyConstant_of_mul_mem_invariant (M := S₁.subgroupOf _) (o1.preimage continuous_subtype_val) fun x z l => ?_) fun x v x' v' => ?_).elim fun x v => v ((congrArg F (mul_one _).symm).trans (hF x 1 (one_mem _)))
    · obtain ⟨y, g, r, e⟩ := d x x.2
      rw [coe_mul, ← e, hF _ _ r, mul_assoc]; exact hF _ _ (mul_mem r l)
    obtain ⟨y, g, r, rfl⟩ := d x v
    obtain ⟨y', g', r', rfl⟩ := d x' v'
    rw [hF _ _ r, hF _ _ r', map_mul q, show q y = 1 from y.2.2, one_mul, ← f2 S g y' ⟨_, Normal.conj_mem inferInstance _ y'.2 g⟩ rfl, ← map_mul, ← hF _ _ (mul_mem r r')]; simp [mul_assoc]
  let ι := MulEquiv.ofBijective (a.subgroupMap (N ⊓ q.ker)) ⟨fun x y e => Subtype.ext (ai _ x.2.2 _ y.2.2 (congrArg Subtype.val e)), a.subgroupMap_surjective _⟩
  have := profinite_of_isClosed₂ (H := N ⊓ q.ker) ((N.isClosed_of_isOpen oM).inter (isClosed_singleton.preimage cq))
  have sa : ∀ g ∈ G ⊓ WildInertia₂ p, ∃ e ∈ (WildInertia₂ p).comap a, a e = g := fun g l => (e1.ge l.1).elim fun e r => ⟨⟨e, r.1⟩, show MonoidHom.fst _ _ e ∈ WildInertia₂ p from r.2 ▸ l.2, r.2⟩
  obtain ⟨i, r⟩ := pp _ (v1 S)
  have tor : ∀ x, f S x ^ p ^ i = 1 := fun x => (map_pow ..).symm.trans (v3 S _ (r _ (kw x.2.2)))
  refine (congrArg (f S) (ι.symm_apply_apply _).symm).trans (f3 p (G ⊓ WildInertia₂ p) _ ((f S).comp ι.symm.toMonoidHom) (a y) (a x) _ (inf_le_right.trans (wl.trans inf_le_right)) ((g1 S).comp_continuous
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ι.toEquiv) ((ca.comp continuous_subtype_val).subtype_mk _))) (fun x => ⟨i, tor _⟩) (fun g l => ι.surjective.forall.2 fun t => ?_)
    ⟨map_subtype_le _ (kk y z).1, (kk y z).2⟩ ⟨_, (m4 y z).1, rfl⟩ (fun g l => (sa g l).elim fun e r => ⟨_, (m4 y z).2 e r.1, r.2 ▸ rfl⟩) (kk x v) rfl)
  obtain ⟨e, -, rfl⟩ := sa g l
  refine ⟨ι ⟨_, Normal.conj_mem inferInstance _ t.2 e⟩, rfl, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ι.symm_apply_apply]
  rw [f2 S e t _ rfl, ← inv_mul_cancel_right (a e) (q e), mul_smul, hq]
  exact Units.ext (mem_iInf.1 (k e e.2).2 i ⟨_, show (e.1.2 • f S t).1 ^ _ = 1 by rw [← Units.val_pow_eq_pow_val, ← smul_pow', tor]; simp⟩).symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

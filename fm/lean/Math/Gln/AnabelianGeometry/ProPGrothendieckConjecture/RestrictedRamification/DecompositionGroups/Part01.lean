import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {G X Y : Type} [Group G] [TopologicalSpace G] [Pf G] [MulAction G X] [MulAction G Y] {χ ψ : G →* ℤ_[p]ˣ} {S T : Set X} {S' T' : Set Y} {U : OpenNormalSubgroup G}
omit [Pf G] in
theorem exists_openNormalSubgroup_pow_dvd_sub_one (c : Continuous χ) (r : ℕ) : ∃ V : OpenNormalSubgroup G, ∀ g, g ∈ V ↔ (p : ℤ_[p]) ^ r ∣ χ g - 1 := by
  let f := ((Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ r})).toMonoidHom.comp (Units.coeHom _)).comp χ
  have e : ∀ g, g ∈ f.ker ↔ (χ g : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ r} := fun g => Ideal.Quotient.eq (y := 1)
  refine ⟨⟨⟨f.ker, ?_⟩, inferInstance⟩, fun g => (e g).trans Ideal.mem_span_singleton⟩
  convert (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (zpow_ne_zero (-r : ℤ) (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℝ) ≠ 0))).preimage (Units.continuous_val.comp c) using 1
  exact Set.ext fun g => (e g).trans ((PadicInt.norm_le_pow_iff_mem_span_pow _ r).symm.trans mem_closedBall_iff_norm.symm)
theorem emultiplicity_unit_pow_sub_one_eq_add (p2 : p ≠ 2) {u : ℤ_[p]ˣ} (h : (p : ℤ_[p]) ∣ u - 1) {n : ℕ} (hn : ¬ p ∣ n) (a : ℕ) : emultiplicity (p : ℤ_[p]) ((u ^ (p ^ a * n) : ℤ_[p]ˣ) - 1) = emultiplicity (p : ℤ_[p]) (u - 1) + a := by
  have k : ∀ v : ℤ_[p]ˣ, ¬ (p : ℤ_[p]) ∣ v := fun v d => PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit d v.isUnit)
  have := emultiplicity_pow_sub_pow_of_prime PadicInt.prime_p (h.trans (sub_dvd_pow_sub_pow _ _ (p ^ a))) (k (u ^ p ^ a)) (n := n) fun d => hn (PadicInt.norm_natCast_lt_one_iff.1 ((PadicInt.norm_lt_one_iff_dvd _).2 d))
  rw [emultiplicity_pow_prime_pow_sub_pow_prime_pow PadicInt.prime_p (hp.out.odd_of_ne_two p2) h (k u)] at this
  simpa [pow_mul] using this
theorem unit_eq_one_of_emultiplicity_sub_one_eq_top {u : ℤ_[p]ˣ} (h : emultiplicity (p : ℤ_[p]) (u - 1) = ⊤) : u = 1 :=
  Units.ext (sub_eq_zero.1 (by_contra fun n => emultiplicity_eq_top.1 h (.of_prime_left PadicInt.prime_p n)))
theorem exists_open_subgroup_ge_subset_of_isClosed (H : Subgroup G) (h : IsClosed (H : Set G)) {O : Set G} (o : IsOpen O) (s : (H : Set G) ⊆ O) : ∃ V ≥ H, IsOpen (V : Set G) ∧ (V : Set G) ⊆ O := by
  obtain ⟨W, w, t⟩ := compact_open_separated_mul_right h.isCompact o s
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 w)
  exact ⟨H ⊔ N.toSubgroup, le_sup_left, Subgroup.isOpen_mono le_sup_right N.isOpen', (Subgroup.mul_normal H _).le.trans ((Set.mul_subset_mul_left (n.trans interior_subset)).trans t)⟩
omit hp in
theorem po_of_inf_le_of_isClosed {D H H' : Subgroup G} (a : HasBoundedPIndex p D H) (h : IsClosed (H : Set G)) (d : IsClosed (D : Set G)) (l : H ⊓ D ≤ H') : HasBoundedPIndex p D H' := a.imp fun k a V v o n => by
  obtain ⟨W, w, w1, w2⟩ := exists_open_subgroup_ge_subset_of_isClosed H h (d.isOpen_compl.union o) fun g m => (em (g ∈ D)).symm.imp id fun x => v (l ⟨m, x⟩)
  refine a W w w1 (n.trans ?_)
  rw [← W.inf_relIndex_right]
  exact Subgroup.relIndex_dvd_of_le_left _ fun g m => (w2 m.1).resolve_left fun x => x m.2
theorem po_openSubgroup_inf {D H : Subgroup G} (a : HasBoundedPIndex p D H) (h : IsClosed (H : Set G)) (W : OpenSubgroup G) : HasBoundedPIndex p D (W.toSubgroup ⊓ H) := by
  obtain ⟨k, a⟩ := a
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one W.isOpen W.one_mem
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  obtain ⟨t, i, i1, i2⟩ := Nat.exists_eq_pow_mul_and_not_dvd N.toSubgroup.index_ne_zero_of_finite p hp.out.ne_one
  refine ⟨t + k, fun V v o d => ?_⟩
  obtain ⟨V', w, w1, w2⟩ := exists_open_subgroup_ge_subset_of_isClosed H h (N.isClosed.isOpen_compl.union o) fun g m => (em (g ∈ N)).symm.imp id fun x => v ⟨n x, m⟩
  have := d.trans (Subgroup.relIndex_dvd_of_le_left D (show N.toSubgroup ⊓ (V' ⊓ D) ≤ V from fun g m => (w2 m.2.1).resolve_left fun x => x m.1))
  rw [← Subgroup.relIndex_mul_relIndex _ (V' ⊓ D) D inf_le_right inf_le_right, Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right] at this
  have := this.trans (mul_dvd_mul_right (Subgroup.relIndex_dvd_index_of_normal _ _) _)
  rw [i2, pow_add, mul_assoc] at this
  exact a V' w w1 ((Nat.Coprime.pow_left k (hp.out.coprime_iff_not_dvd.2 i1)).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos t) this))
theorem mul_mem_continuousCharactersModN_subgroup {H : Subgroup G} {α β : H →* Multiplicative (ZMod p)} (a : α ∈ ContinuousCharactersModN p H) (b : β ∈ ContinuousCharactersModN p H) : α * β ∈ ContinuousCharactersModN p H :=
  Subgroup.isOpen_mono (H₁ := α.ker ⊓ β.ker) (fun g m => show α g * β g = 1 by rw [m.1, m.2, mul_one]) (IsOpen.inter a b)
theorem pow_mem_continuousCharactersModN {H : Subgroup G} {α : H →* Multiplicative (ZMod p)} (a : α ∈ ContinuousCharactersModN p H) (i : ℕ) : α ^ i ∈ ContinuousCharactersModN p H := Subgroup.isOpen_mono (fun g m => show α g ^ i = 1 by rw [m, one_pow]) a
theorem exists_character_eq_one_iff_pow_dvd_sub_one (c : Continuous χ) (H : Subgroup G) (r : ℕ) (h : ∀ u ∈ H, (p : ℤ_[p]) ^ (r + 1) ∣ χ u - 1) : ∃ α ∈ ContinuousCharactersModN p H, ∀ u, α u = 1 ↔ (p : ℤ_[p]) ^ (r + 2) ∣ χ u - 1 := by
  choose! q hq using h
  have z : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := fun x => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have p0 := pow_ne_zero (r + 1) (PadicInt.prime_p (p := p)).ne_zero
  let α : H →* Multiplicative (ZMod p) := .mk' (fun u => ofAdd (PadicInt.toZMod (q u))) fun u v => congrArg ofAdd (by
    have := hq _ (u * v).2
    rw [Subgroup.coe_mul, map_mul, Units.val_mul] at this
    rw [show q (u * v).1 = q u + q v + p * (p ^ r * q u * q v) from mul_left_cancel₀ p0 (by linear_combination (χ v : ℤ_[p]) * hq _ u.2 + (1 + p ^ (r + 1) * q u) * hq _ v.2 - this)]
    simp)
  have k : ∀ u, α u = 1 ↔ (p : ℤ_[p]) ^ (r + 2) ∣ χ u - 1 := fun u => (z _).trans (by rw [hq _ u.2, pow_succ _ (r + 1), mul_dvd_mul_iff_left p0])
  obtain ⟨V, v⟩ := exists_openNormalSubgroup_pow_dvd_sub_one c (r + 2)
  exact ⟨α, Subgroup.isOpen_mono (H₁ := V.toSubgroup.subgroupOf H) (fun u m => (k u).2 ((v u).1 m)) (V.isOpen'.preimage continuous_subtype_val), k⟩
omit hp in
theorem op_cl {y : X} {H : Subgroup G} (o : IsOpenPartOfStabilizer S U y H) (c : IsClosed (stabilizer G y : Set G)) : IsClosed (H : Set G) ∧ H ≤ U.toSubgroup :=
  let ⟨_, V, v, e⟩ := o; e ▸ ⟨V.isClosed.inter c, inf_le_left.trans v⟩
theorem op_ker {y : X} {H : Subgroup G} (o : IsOpenPartOfStabilizer S U y H) (c : IsClosed (stabilizer G y : Set G)) {α} (a : α ∈ ContinuousCharactersModN p H) : IsOpenPartOfStabilizer S U y (α.ker.map H.subtype) := by
  have h := (op_cl o c).1.isClosedMap_subtype_val
  obtain ⟨W, w, w1, w2⟩ := exists_open_subgroup_ge_subset_of_isClosed (α.ker.map H.subtype) (h _ (α.ker.isClosed_of_isOpen a)) (h _ (IsOpen.isClosed_compl a)).isOpen_compl (by rintro _ ⟨u, m, rfl⟩ ⟨v, n, e⟩; exact n (Subtype.ext e ▸ m))
  obtain ⟨s, V, v, e⟩ := o
  exact ⟨s, V ⊓ ⟨W, w1⟩, inf_le_left.trans v, le_antisymm (fun g m => let k := e.le (Subgroup.map_subtype_le _ m); ⟨⟨k.1, w m⟩, k.2⟩) fun g m => ⟨⟨g, e.ge ⟨m.1.1, m.2⟩⟩, by_contra fun n => w2 m.1.2 ⟨_, n, rfl⟩, rfl⟩⟩
omit [Pf G] in
theorem co_eq {Z : Subgroup G} (h : ∀ u ∈ Z, χ u = ψ u) : TwistedTorsionCocycles χ Z = TwistedTorsionCocycles ψ Z := Set.ext fun _ => and_congr_right fun _ => forall₂_congr fun u _ => by rw [h u u.2]
theorem rh_div_of_eqOn_closed_subgroup {Z : Subgroup G} (z : IsClosed (Z : Set G)) (h : ∀ u ∈ Z, χ u = ψ u) {γ : G} (r : HasEigenFormOnClasses ψ Z γ 1) : HasEigenFormOnClasses χ Z γ ((χ / ψ) γ : ℤ_[p]ˣ) := by
  obtain ⟨ρ, a, b, c⟩ := r
  have := isCompact_iff_compactSpace.1 z.isCompact
  have sm : ∀ (l : ℤ_[p]), ∀ c ∈ TwistedTorsionCocycles ψ Z, l • c ∈ TwistedTorsionCocycles ψ Z := fun l c m => ⟨m.1.comp (l • ·), fun u v => by simp [m.2, smul_comm l]⟩
  have nt : ∀ (n : ℕ), ∀ f ∈ TwistedTorsionCocycles ψ Z, ρ ((n : ℤ_[p]) • f) = (n : ℤ_[p]) • ρ f := fun n f m => by
    induction n with
    | zero => simpa [Pi.zero_def] using b 0
    | succ n i => rw [Nat.cast_succ, add_smul, add_smul, one_smul, one_smul, (c _ (sm _ f m) f m).1, i]
  have tr : ∀ w : PadicQuotientModule p, ∀ᶠ n in Filter.atTop, (p : ℤ_[p]) ^ n • w = 0 := fun w => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x).norm.eventually_le_const (u := 1) (by simp)] with n o
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨_, o⟩, by simp [Algebra.smul_def]; rfl⟩)
  have ln : ∀ (l : ℤ_[p]), ∀ f ∈ TwistedTorsionCocycles ψ Z, ρ (l • f) = l • ρ f := fun l f m => by
    obtain ⟨n, o, o'⟩ := ((m.1.range_finite.eventually_all.2 fun w _ => tr w).and (tr (ρ f))).exists
    obtain ⟨t, e⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n l)
    have k : ∀ w : PadicQuotientModule p, (p : ℤ_[p]) ^ n • w = 0 → l • w = (l.appr n : ℤ_[p]) • w := fun w o => by rw [← sub_eq_zero, ← sub_smul, ← e, mul_smul, o, smul_zero]
    rw [k _ o', ← nt _ f m]
    exact congrArg ρ (funext fun u => k _ (o _ ⟨u, rfl⟩))
  rw [HasEigenFormOnClasses, co_eq h]
  refine ⟨ρ, a, fun w => (congrArg ρ (funext fun u => by rw [h u u.2])).trans (b w), fun f m f' m' => ⟨(c f m f' m').1, fun e => ?_⟩⟩
  rw [← ln _ f m, (c _ (sm _ f m) f' m').2 fun u u' o => ?_, one_smul]
  rw [e u u' o, Pi.smul_apply, ← mul_smul, ← Units.val_mul, MonoidHom.div_apply, mul_div_cancel]
omit [Pf G] in
theorem et_div (a : IsCharacterNearOne U χ) (b : IsCharacterNearOne U ψ) : IsCharacterNearOne U (χ / ψ) := ⟨a.1.div' b.1, fun u m => (PadicInt.norm_lt_one_iff_dvd _).2 ((ψ u).isUnit.dvd_mul_right.1 (by
  rw [sub_mul, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel, one_mul, ← sub_sub_sub_cancel_right _ _ 1]
  exact dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).1 (a.2 u m)) ((PadicInt.norm_lt_one_iff_dvd _).1 (b.2 u m))))⟩
omit [Pf G] in
theorem eq_of_stabilizer_le_stabilizer (A : DivisibleClassesConditions χ S T) (a : IsCharacterNearOne U χ) {x x' : X} (s : x ∈ S) (s' : x' ∈ S) (l : stabilizer G x ≤ stabilizer G x') : x' = x :=
  have c := ((A.2 U a).2.2.2.2.2.2.2.2.2.2.2.2 x s).2.2.2.2.2.2
  let ⟨g, k, f, _, v⟩ := (c x s).1 rfl; (c x' s').2 ⟨g, k, f, l f, v⟩
variable (p2 : p ≠ 2) (A : DivisibleClassesConditions χ S T) (B : DivisibleClassesConditions ψ S' T') (a : IsCharacterNearOne U χ) (b : IsCharacterNearOne U ψ)
include p2 A a
theorem eventually_exists_fixing_pow_dvd_sub_one_not_dvd {x : X} (s : x ∈ S) {H : Subgroup G} (h : IsClosed (H : Set G)) (l : H ≤ U.toSubgroup) (o : HasBoundedPIndex p (stabilizer G x) H) :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ u ∈ H, u • x = x ∧ (p : ℤ_[p]) ^ (r + 1) ∣ χ u - 1 ∧ ¬ (p : ℤ_[p]) ^ (r + 2) ∣ χ u - 1 := by
  have c := (A.2 U a).2.2.2.2.2.2.2.2.2.2.2.2 x s
  obtain ⟨u, m, n⟩ := SetLike.not_le_iff_exists.1 fun l => c.2.2.2.1 (po_of_inf_le_of_isClosed o h c.1 l)
  obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 (mt unit_eq_one_of_emultiplicity_sub_one_eq_top n)
  filter_upwards [Filter.eventually_ge_atTop k] with r o
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le o
  have := emultiplicity_unit_pow_sub_one_eq_add p2 ((PadicInt.norm_lt_one_iff_dvd _).1 (a.2 u (l m.1))) hp.out.not_dvd_one (r + 1)
  rw [← e, ← Nat.cast_add, ← map_pow] at this
  exact ⟨_, pow_mem m.1 _, pow_mem m.2 _, emultiplicity_eq_coe.1 this⟩
include B b
theorem characters_eq_on_subgroup : ∀ u ∈ U, χ u = ψ u := by
  obtain ⟨b1, -, ro, -, vs, -, -, -, -, -, -, ur, cx⟩ := B.2 U b
  obtain ⟨-, b0, -, sx, -⟩ := A.2 U a
  have e := et_div a b
  refine fun u m => div_eq_one.1 (ur _ e (fun y s γ g => by_contra fun n => ?_) m)
  have o : IsOpenPartOfStabilizer S' U y _ := ⟨s, U.toOpenSubgroup, le_rfl, rfl⟩
  have l : IsNontrivialPrincipalUnit ((χ / ψ) γ : ℤ_[p]ˣ).1 := ⟨fun x => n (Units.ext x), e.2 γ g.1⟩
  have c : IsClosed ((U.toSubgroup ⊓ stabilizer G y ⊓ (χ / ψ).ker : Subgroup G) : Set G) := (op_cl o (cx y s).1).1.inter (isClosed_singleton.preimage e.1)
  refine vs y _ _ o e (fun y' s' n g m => div_eq_one.2 ?_) γ g n _ l (sx _ (inf_le_left.trans inf_le_left) c γ
    (Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer g, Subgroup.normalizer_eq_top (χ / ψ).ker ▸ Subgroup.mem_top γ⟩) _ l (rh_div_of_eqOn_closed_subgroup c (fun u m => div_eq_one.1 m.2) (ro y _ _ o e γ g n)))
  by_cases z : ψ g = 1
  · refine (unit_eq_one_of_emultiplicity_sub_one_eq_top (ENat.eq_top_iff_forall_ge.2 fun r => ?_)).trans z.symm
    obtain ⟨V, v⟩ := exists_openNormalSubgroup_pow_dvd_sub_one a.1 r
    obtain ⟨k, k1, k2⟩ : ∃ k, g ^ k ∈ V ∧ ¬ p ∣ k := by simpa using fun h => n (((cx y s).2.2.2.2.2.2 y' s').2 ⟨g, z, m.1.2, m.2, V, h⟩)
    have := emultiplicity_unit_pow_sub_one_eq_add p2 ((PadicInt.norm_lt_one_iff_dvd _).1 (a.2 g m.1.1)) k2 0
    rw [pow_zero, one_mul, Nat.cast_zero, add_zero, ← map_pow] at this
    exact this ▸ le_emultiplicity_of_pow_dvd ((v _).1 k1)
  · exact Units.ext (b0 g m.1.1 _ ⟨fun x => z (Units.ext x), b.2 g m.1.1⟩ (b1 g m.1.1 y s y' s' n.symm m.1.2 m.2 z)).symm
theorem exists_mem_stabilizer_le_stabilizer : ∀ y ∈ S', ∃ x ∈ S, stabilizer G y ≤ stabilizer G x := fun y s => by
  have e := characters_eq_on_subgroup p2 A B a b
  obtain ⟨-, -, -, -, -, lf, lp, -, -, -, -, -, cy⟩ := B.2 U b
  obtain ⟨-, -, -, -, -, -, -, ox, ux, -, -, -, cx⟩ := A.2 U a
  have c := (cy y s).1
  have lf' : ∀ H, IsOpenPartOfStabilizer S' U y H → CocyclesDivisible χ H := fun H o => by rw [CocyclesDivisible, co_eq fun u m => e u ((op_cl o c).2 m)]; exact lf y H o
  have st : ∀ (V : OpenSubgroup G) (r : ℕ), ∃ W : OpenSubgroup G, IsOpenPartOfStabilizer S' U y (W.toSubgroup ⊓ stabilizer G y) ∧ W ≤ V ∧ ∃ α ∈ ContinuousCharactersModN p ↥(W.toSubgroup ⊓ stabilizer G y),
      ∀ u ∈ (V ⊓ U.toOpenSubgroup).toSubgroup ⊓ stabilizer G y, (p : ℤ_[p]) ^ (r + 1) ∣ χ u - 1 → ¬ (p : ℤ_[p]) ^ (r + 2) ∣ χ u - 1 → ∃ m, α ⟨u, m⟩ ≠ 1 := fun V r => by
    obtain ⟨N, n⟩ := exists_openNormalSubgroup_pow_dvd_sub_one a.1 (r + 1)
    obtain ⟨α, x, k⟩ := exists_character_eq_one_iff_pow_dvd_sub_one a.1 ((V ⊓ U.toOpenSubgroup ⊓ N.toOpenSubgroup).toSubgroup ⊓ stabilizer G y) r fun u m => (n u).1 m.1.2
    exact ⟨V ⊓ U.toOpenSubgroup ⊓ N.toOpenSubgroup, ⟨s, V ⊓ U.toOpenSubgroup ⊓ N.toOpenSubgroup, fun _ m => m.1.2, rfl⟩, fun _ m => m.1.1, α, x, fun u m i j => ⟨⟨⟨m.1, (n u).2 i⟩, m.2⟩, mt (k _).1 j⟩⟩
  have oc := fun V : OpenSubgroup G => op_cl (U := U) ⟨s, V ⊓ U.toOpenSubgroup, fun _ m => m.2, rfl⟩ c
  obtain ⟨x, t, o⟩ : ∃ x ∈ S, HasBoundedPIndex p (stabilizer G x) (stabilizer G y) := by_contra fun n => by
    obtain ⟨r, u, m, -, i, j⟩ := (eventually_exists_fixing_pow_dvd_sub_one_not_dvd p2 B b s (oc ⊤).1 (oc ⊤).2 (po_openSubgroup_inf ⟨1, fun V v _ => by rw [Subgroup.relIndex_eq_one.2 v, pow_one]; exact hp.out.not_dvd_one⟩ c _)).exists
    rw [← e u m.1.2] at i j
    obtain ⟨W, o, -, α, x, k⟩ := st ⊤ r
    obtain ⟨_, k⟩ := k u m i j
    obtain ⟨F, f⟩ := lp y _ o
    obtain ⟨β, β1, β2⟩ := (f α x).1 fun z => k (z ▸ rfl)
    exact β2 (((f α x).2 β β1).1.2 (ox _ (op_cl o c).2 (op_cl o c).1 α x (lf' _ o) (lf' _ (op_ker o c x)) (fun x t h => n ⟨x, t, h.imp fun _ h V v => h V (inf_le_right.trans v)⟩) β β1))
  refine ⟨x, t, fun d m => (cx x t).2.2.2.2.2.1 _ ((cx x t).2.1 d) fun V => ?_⟩
  have o' : HasBoundedPIndex p (stabilizer G (d • x)) (stabilizer G y) := o.imp fun k h V v w => by
    rw [stabilizer_smul_eq_stabilizer_map_conj, ← Subgroup.relIndex_comap]
    exact h _ (fun g n => v (mul_mem (mul_mem m n) (inv_mem m))) (w.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  obtain ⟨r, ⟨u, m, f, i, j⟩, u', m', f', i', j'⟩ := ((eventually_exists_fixing_pow_dvd_sub_one_not_dvd p2 A a t (oc V).1 (oc V).2 (po_openSubgroup_inf o c _)).and (eventually_exists_fixing_pow_dvd_sub_one_not_dvd p2 A a ((cx x t).2.1 d) (oc V).1 (oc V).2 (po_openSubgroup_inf o' c _))).exists
  obtain ⟨W, w, l, α, z, k⟩ := st V r
  obtain ⟨_, k'⟩ := k u' m' i' j'
  obtain ⟨_, k⟩ := k u m i j
  obtain ⟨F, q⟩ := lp y _ w
  obtain ⟨β, β1, β2⟩ := (q α z).1 fun z => k (z ▸ rfl)
  have ad := fun β b β' b' => (((q β b).2 α z).2 β' b').2.1
  have pw : ∀ i : ℕ, F α (β ^ (i + 1)) = (i + 1) * F α β := fun i => by
    induction i with
    | zero => simp
    | succ i h => rw [pow_succ, ad _ (pow_mem_continuousCharactersModN β1 _) _ β1, h]; push_cast; ring
  obtain ⟨g, h⟩ := ux _ (op_cl w c).2 (op_cl w c).1 α z (lf' _ (op_ker w c z)) (fun h => (cy y s).2.2.1 (h.imp fun _ h V v => h V (inf_le_right.trans v)))
    ⟨β, β1, fun β' b' => ⟨(-F α β' / F α β - 1).val + 1, ((q α z).2 _ (mul_mem_continuousCharactersModN_subgroup b' (pow_mem_continuousCharactersModN β1 _))).1.1 (by rw [ad _ b' _ (pow_mem_continuousCharactersModN β1 _), pw, ZMod.natCast_zmod_val, sub_add_cancel, div_mul_cancel₀ _ β2, add_neg_cancel])⟩⟩
    (fun i => cond i (d • x) x) fun i => by
      cases i
      exacts [⟨t, po_openSubgroup_inf o c W, _, f, k⟩, ⟨(cx x t).2.1 d, po_openSubgroup_inf o' c W, _, f', k'⟩]
  exact ⟨⟨g, l g.2.1⟩, h⟩
theorem exists_mem_stabilizer_eq_stabilizer : ∀ y ∈ S', ∃ x ∈ S, stabilizer G x = stabilizer G y := fun y s => by
  obtain ⟨x, t, l⟩ := exists_mem_stabilizer_le_stabilizer p2 A B a b y s
  obtain ⟨y', s', l'⟩ := exists_mem_stabilizer_le_stabilizer p2 B A b a x t
  exact ⟨x, t, le_antisymm (eq_of_stabilizer_le_stabilizer B b s s' (l.trans l') ▸ l') l⟩
theorem characters_eq_of_smul_eq_self {y : Y} (s : y ∈ S') {d : G} (m : d • y = y) : χ d = ψ d := by
  obtain ⟨x, t, e⟩ := exists_mem_stabilizer_eq_stabilizer p2 A B a b y s
  have o : IsOpenPartOfStabilizer S' U y _ := ⟨s, U.toOpenSubgroup, le_rfl, rfl⟩
  obtain ⟨F, f⟩ := (B.2 U b).2.2.2.2.2.2.1 y _ o
  obtain ⟨F', f'⟩ := (A.2 U a).2.2.2.2.2.2.1 x (U.toSubgroup ⊓ stabilizer G y) ⟨t, U.toOpenSubgroup, le_rfl, e ▸ rfl⟩
  have n : d ∈ Subgroup.normalizer ((U.toSubgroup ⊓ stabilizer G y : Subgroup G) : Set G) := Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.normalizer_eq_top U.toSubgroup ▸ Subgroup.mem_top d, Subgroup.le_normalizer m⟩
  obtain ⟨α, z, α1⟩ : ∃ α ∈ ContinuousCharactersModN p ↥(U.toSubgroup ⊓ stabilizer G y), α ≠ 1 := by
    obtain ⟨r, u, k, -, -, j⟩ := (eventually_exists_fixing_pow_dvd_sub_one_not_dvd p2 B b s (op_cl o ((B.2 U b).2.2.2.2.2.2.2.2.2.2.2.2 y s).1).1 inf_le_left (po_openSubgroup_inf ⟨1, fun V v _ => by rw [Subgroup.relIndex_eq_one.2 v, pow_one]; exact hp.out.not_dvd_one⟩
      ((B.2 U b).2.2.2.2.2.2.2.2.2.2.2.2 y s).1 _)).exists
    by_contra h
    have : ∀ r, ∀ u ∈ U.toSubgroup ⊓ stabilizer G y, (p : ℤ_[p]) ^ (r + 1) ∣ ψ u - 1 := fun r => by
      induction r with
      | zero => exact fun u m => by simpa using (PadicInt.norm_lt_one_iff_dvd _).1 (b.2 u m.1)
      | succ r i => exact fun u m => let ⟨α, z, k⟩ := exists_character_eq_one_iff_pow_dvd_sub_one b.1 _ r i; (k ⟨u, m⟩).1 (by rw [not_not.1 fun n => h ⟨α, z, n⟩]; rfl)
    exact j (this _ u k)
  generalize U.toSubgroup ⊓ stabilizer G y = H at *
  have zz : ∀ α ∈ ContinuousCharactersModN p H, ∀ β ∈ ContinuousCharactersModN p H, F' α β = 0 ↔ F α β = 0 := fun α z β w => ((f' α z).2 β w).1.trans ((f α z).2 β w).1.symm
  have pr : ∀ l l' : (H →* Multiplicative (ZMod p)) → ZMod p, (∀ β ∈ ContinuousCharactersModN p H, (l' β = 0 ↔ l β = 0) ∧ ∀ β' ∈ ContinuousCharactersModN p H, l (β * β') = l β + l β' ∧ l' (β * β') = l' β + l' β') → ∀ β ∈ ContinuousCharactersModN p H, ∀ β' ∈ ContinuousCharactersModN p H, l' β * l β' = l β * l' β' := fun l l' h β w β' w' => by
    by_cases c : l β = 0
    · rw [c, (h β w).1.2 c, zero_mul, zero_mul]
    have pw : ∀ i : ℕ, l (β ^ (i + 1)) = (i + 1) * l β ∧ l' (β ^ (i + 1)) = (i + 1) * l' β := fun i => by
      induction i with
      | zero => simp
      | succ i k => rw [pow_succ, ((h _ (pow_mem_continuousCharactersModN w _)).2 β w).1, ((h _ (pow_mem_continuousCharactersModN w _)).2 β w).2, k.1, k.2]; push_cast; constructor <;> ring
    have := (h _ (mul_mem_continuousCharactersModN_subgroup w' (pow_mem_continuousCharactersModN w ((-l β' / l β - 1).val + 1)))).1
    rw [((h β' w').2 _ (pow_mem_continuousCharactersModN w _)).1, ((h β' w').2 _ (pow_mem_continuousCharactersModN w _)).2, (pw _).1, (pw _).2, ZMod.natCast_zmod_val, sub_add_cancel, div_mul_cancel₀ _ c, add_neg_cancel] at this
    have := this.2 rfl
    field_simp at this
    linear_combination -this
  have r1 := fun α z => pr (F α) (F' α) fun β w => ⟨zz α z β w, fun β' w' => ⟨(((f β w).2 α z).2 β' w').2.1, (((f' β w).2 α z).2 β' w').2.1⟩⟩
  have r2 := fun β w => pr (F · β) (F' · β) fun α z => ⟨zz α z β w, fun α' z' => ⟨(((f α z).2 β w).2 α' z').1, (((f' α z).2 β w).2 α' z').1⟩⟩
  obtain ⟨β, w, c⟩ := (f α z).1 α1
  let j : H →* H := (H.normalizerMonoidHom ⟨d, n⟩⁻¹).toMonoidHom
  have jc : ∀ α ∈ ContinuousCharactersModN p H, α.comp j ∈ ContinuousCharactersModN p H := fun α z => IsOpen.preimage (f := j) (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _) z
  have je : ∀ u u' : H, u.1 = d * u' * d⁻¹ → α.comp j u = α u' ∧ β.comp j u = β u' := fun u u' e => by
    rw [show u' = j u from Subtype.ext (show _ = d⁻¹ * u.1 * d⁻¹⁻¹ by rw [e]; group)]; exact ⟨rfl, rfl⟩
  have h1 := (((f α z).2 β w).2 _ (jc α z)).2.2 _ (jc β w) d n m je
  have h2 := (((f' α z).2 β w).2 _ (jc α z)).2.2 _ (jc β w) d n (e.ge m) je
  have c1 : F (α.comp j) (β.comp j) ≠ 0 := right_ne_zero_of_mul (h1 ▸ c)
  obtain ⟨δ, v, c2, c3⟩ : ∃ δ ∈ ContinuousCharactersModN p H, F α δ ≠ 0 ∧ F (α.comp j) δ ≠ 0 := by
    by_cases x1 : F (α.comp j) β = 0
    · by_cases x2 : F α (β.comp j) = 0
      · exact ⟨_, mul_mem_continuousCharactersModN_subgroup w (jc β w), by rwa [(((f β w).2 α z).2 _ (jc β w)).2.1, x2, add_zero], by rwa [(((f β w).2 _ (jc α z)).2 _ (jc β w)).2.1, x1, zero_add]⟩
      · exact ⟨_, jc β w, x2, c1⟩
    · exact ⟨β, w, c, x1⟩
  have q : PadicInt.toZMod (χ d : ℤ_[p]) = PadicInt.toZMod (ψ d : ℤ_[p]) := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mt (zz _ (jc α z) _ (jc β w)).1 c1) c1) (mul_ne_zero c2 c3)) (by
    linear_combination (F (α.comp j) (β.comp j) * F α δ * F (α.comp j) δ) * h2 - (F' (α.comp j) (β.comp j) * F α δ * F (α.comp j) δ) * h1 + (F (α.comp j) (β.comp j) * F (α.comp j) δ) * r1 α z β w δ v
      + (F α β * F (α.comp j) (β.comp j)) * r2 δ v α z _ (jc α z) - (F α β * F α δ) * r1 _ (jc α z) _ (jc β w) δ v)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at q
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  obtain ⟨k, i, i1, i2⟩ := Nat.exists_eq_pow_mul_and_not_dvd U.toSubgroup.index_ne_zero_of_finite p hp.out.ne_one
  have := emultiplicity_unit_pow_sub_one_eq_add p2 (u := χ d / ψ d) ((ψ d).isUnit.dvd_mul_right.1 (by rwa [sub_mul, ← Units.val_mul, div_mul_cancel, one_mul])) i1 k
  rw [← i2, div_pow, ← map_pow, ← map_pow, characters_eq_on_subgroup p2 A B a b _ (U.toSubgroup.pow_index_mem d), div_self', Units.val_one, sub_self, emultiplicity_zero] at this
  exact div_eq_one.1 (unit_eq_one_of_emultiplicity_sub_one_eq_top ((WithTop.add_eq_top.1 this.symm).resolve_right (ENat.natCast_ne_top k)))
theorem characters_eq_of_mul_self_ne_one (g : G) (n : g * g ≠ 1) : χ g = ψ g := by_contra fun h => by
  have e := characters_eq_on_subgroup p2 A B a b
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U.isOpen'.inter isOpen_ne) ⟨U.one_mem', n.symm⟩
  have k : ∀ u ∈ V, χ (g * u) ≠ ψ (g * u) := fun u m x => h (by rwa [map_mul, map_mul, e u (v m).1, mul_left_inj] at x)
  have t := fun F => (A.2 U a).2.2.2.2.2.2.2.2.2.1 V g F (fun m => (v m).2 rfl) fun u m x s f => k u m (characters_eq_of_smul_eq_self p2 B A b a s f).symm
  have t' : ∀ F : Module.End ℚ_[p] (ContinuousTwistedCocycles₂ ψ V.toSubgroup), (∀ c (v v' : V.toSubgroup), v.1 = g * v' * g⁻¹ → (F c).1 v = c.1 v') → (ψ g : ℤ_[p]) * LinearMap.trace _ _ F = (ψ g : ℤ_[p]) - 1 := fun F => (B.2 U b).2.2.2.2.2.2.2.2.2.1 V g F (fun m => (v m).2 rfl) fun u m x s f => k u m (characters_eq_of_smul_eq_self p2 A B a b s f)
  rw [show ContinuousTwistedCocycles₂ ψ V.toSubgroup = ContinuousTwistedCocycles₂ χ V.toSubgroup from congrArg _ (Set.ext fun _ => and_congr_right fun _ => forall₂_congr fun u _ => by rw [e u (v u.2).1])] at t'
  let j : V.toSubgroup →* V.toSubgroup := (MulAut.conjNormal g⁻¹).toMonoidHom
  let F : Module.End ℚ_[p] (ContinuousTwistedCocycles₂ χ V.toSubgroup) := (LinearMap.funLeft ℚ_[p] ℚ_[p] j).restrict (Submodule.span_le.2 (fun c m => Submodule.subset_span ⟨m.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _),
    fun u w => (congrArg c (j.map_mul u w)).trans ((m.2 _ _).trans (by rw [show χ (j u) = χ u by simp [j]]; rfl))⟩) : _ ≤ (ContinuousTwistedCocycles₂ χ V.toSubgroup).comap _)
  have f : ∀ c (v v' : V.toSubgroup), v.1 = g * v' * g⁻¹ → (F c).1 v = c.1 v' := fun c v v' e => congrArg c.1 (Subtype.ext (show g⁻¹ * v.1 * g⁻¹⁻¹ = _ by rw [e]; group))
  exact h (Units.ext (Subtype.ext (by linear_combination ((ψ g : ℤ_[p]) : ℚ_[p]) * t F f * (-1) + ((χ g : ℤ_[p]) : ℚ_[p]) * t' F f)))
end
theorem groupTheoreticComparison_holds : GroupTheoreticComparison := by
  intro p hp G _ _ _ p2 X Y _ _ χ ψ S T S' T' A B
  obtain ⟨V, v⟩ := exists_openNormalSubgroup_pow_dvd_sub_one A.1 1
  obtain ⟨V', v'⟩ := exists_openNormalSubgroup_pow_dvd_sub_one B.1 1
  have a : IsCharacterNearOne (V ⊓ V') χ := ⟨A.1, fun u m => (PadicInt.norm_lt_one_iff_dvd _).2 (by simpa using (v u).1 m.1)⟩
  have b : IsCharacterNearOne (V ⊓ V') ψ := ⟨B.1, fun u m => (PadicInt.norm_lt_one_iff_dvd _).2 (by simpa using (v' u).1 m.2)⟩
  obtain ⟨⟨x, s⟩, -, cx⟩ := (A.2 _ a).2.2.2.2.2.2.2.2.2.2
  refine ⟨MonoidHom.ext fun g => (em _).elim (fun n => ?_) (characters_eq_of_mul_self_ne_one p2 A B a b g), ?_⟩
  · obtain ⟨r, u, m, -, -, j⟩ := (eventually_exists_fixing_pow_dvd_sub_one_not_dvd p2 A a s (V ⊓ V').isClosed le_rfl (inf_top_eq (V ⊓ V').toSubgroup ▸ po_openSubgroup_inf ⟨1, fun W w _ => by rw [Subgroup.relIndex_eq_one.2 (le_top.trans w), pow_one]; exact hp.out.not_dvd_one⟩ isClosed_univ _)).exists
    have := characters_eq_of_mul_self_ne_one p2 A B a b (g * u) fun e => j (by
      have := emultiplicity_unit_pow_sub_one_eq_add p2 ((PadicInt.norm_lt_one_iff_dvd _).1 (a.2 u m)) (mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 p2) 0
      have e := congrArg χ e
      rw [map_mul, map_mul, mul_mul_mul_comm, ← map_mul, n, map_one, one_mul] at e
      rw [pow_zero, one_mul, sq, e, Units.val_one, sub_self, emultiplicity_zero, Nat.cast_zero, add_zero] at this
      simp [unit_eq_one_of_emultiplicity_sub_one_eq_top this.symm])
    rwa [map_mul, map_mul, characters_eq_on_subgroup p2 A B a b u m, mul_left_inj] at this
  choose f f1 f2 using fun y : S' => exists_mem_stabilizer_eq_stabilizer p2 A B a b y y.2
  refine ⟨.ofBijective (fun y => ⟨f y, f1 y⟩) ⟨fun y y' e => Subtype.ext (eq_of_stabilizer_le_stabilizer B b y'.2 y.2 (by rw [← f2, ← f2, show f y = f y' from congrArg Subtype.val e])), fun x => ?_⟩, fun y => ⟨not_iff_not.1
    (((cx _ (f1 y)).2.2.2.2.1 _ ⟨f1 y, (V ⊓ V').toOpenSubgroup, le_rfl, rfl⟩).symm.trans (((B.2 _ b).2.2.2.2.2.2.2.2.2.2.2.2 y y.2).2.2.2.2.1 _ ⟨y.2, (V ⊓ V').toOpenSubgroup, le_rfl, by rw [f2]⟩)),
    fun x => ⟨fun e => e ▸ f2 y, fun e => Subtype.ext (eq_of_stabilizer_le_stabilizer A a (f1 y) x.2 ((f2 y).trans e.symm).le)⟩⟩⟩
  obtain ⟨y, t, e⟩ := exists_mem_stabilizer_eq_stabilizer p2 B A b a x x.2
  exact ⟨⟨y, t⟩, Subtype.ext (eq_of_stabilizer_le_stabilizer A a x.2 (f1 _) (e.symm.trans (f2 ⟨y, t⟩).symm).le)⟩
end ProPGrothendieck.RestrictedRamification.B

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter Topology Subgroup
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicAlgCl_norm_natCast_eq_one_of_not_dvd₂ {m : ℕ} (h : ¬ p ∣ m) : ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
  exact h

theorem norm_eq_one_and_norm_mul_sub_one_lt {a b : PadicAlgCl p} (u : ‖a - 1‖ < ‖(p : PadicAlgCl p)‖) (v : ‖b - 1‖ < ‖(p : PadicAlgCl p)‖) : ‖a‖ = 1 ∧ ‖a * b - 1‖ < ‖(p : PadicAlgCl p)‖ := by
  have h : ‖a‖ = 1 := by
    have l := u.trans_le (IsUltrametricDist.norm_natCast_le_one _ p)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by simpa using l.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right l.le] at this
  refine ⟨h, ?_⟩
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, h, one_mul]) u)

theorem torsion_eq_one_of_pow_eq_one_of_norm_sub_one_lt₃ {n : ℕ} (n0 : n ≠ 0) {a : PadicAlgCl p} (u : ‖a - 1‖ < ‖(p : PadicAlgCl p)‖) (h : a ^ n = 1) : a = 1 := by
  have pw : ∀ i : ℕ, ‖a ^ i - 1‖ < ‖(p : PadicAlgCl p)‖ := fun i => by
    induction i with
    | zero => simpa using hp.out.ne_zero
    | succ i ih => rw [pow_succ]; exact (norm_eq_one_and_norm_mul_sub_one_lt ih u).2
  induction n using induction_on_primes with
  | zero => exact (n0 rfl).elim
  | one => simpa using h
  | prime_mul l m hl ih =>
    refine ih (right_ne_zero_of_mul n0) (by_contra fun z => ?_)
    have s : ∑ i ∈ Finset.range l, (a ^ m) ^ i = 0 := by
      have := mul_geom_sum (a ^ m) l
      rw [← pow_mul, mul_comm m l, h, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 z)
    obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range l) fun i => (a ^ m) ^ i - 1
    rw [Finset.sum_sub_distrib, s, ← pow_mul] at hi
    have := hi.trans_lt (pw _)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg] at this
    by_cases e : p ∣ l
    · rw [← (Nat.prime_dvd_prime_iff_eq hp.out hl).1 e] at this; exact this.false
    · exact (this.trans_le (IsUltrametricDist.norm_natCast_le_one _ p)).ne (padicAlgCl_norm_natCast_eq_one_of_not_dvd₂ e)

variable {E : Type} [Group E] [TopologicalSpace E] [Pf E]
omit hp in
theorem exists_eq_pow_mul_pow_of_mem_closure_zpowers {x d : E} (h : d ∈ (zpowers x).topologicalClosure) {n : ℕ} (n0 : 0 < n) : ∃ (i : ℕ) (e : E), Commute x e ∧ d = x ^ i * e ^ n := by
  have c : IsClosed (⋃ i ∈ Finset.range n, (fun e => x ^ i * e ^ n) '' {e | x * e = e * x}) :=
    isClosed_biUnion_finset fun i _ => ((isClosed_eq (by fun_prop) (by fun_prop)).isCompact.image (by fun_prop)).isClosed
  have := closure_minimal (s := (zpowers x : Set E)) (by
    rintro _ ⟨k, rfl⟩
    have a : 0 ≤ k % n := Int.emod_nonneg _ (by omega)
    refine Set.mem_biUnion (x := (k % n).toNat) (Finset.mem_range.2 ((Int.toNat_lt a).2 (Int.emod_lt_of_pos _ (by omega)))) ⟨x ^ (k / n), (Commute.self_zpow x _).eq, ?_⟩
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg a, Int.emod_add_ediv_mul]) c h
  obtain ⟨i, -, e, a, b⟩ := Set.mem_iUnion₂.1 this
  exact ⟨i, e, a, b.symm⟩

theorem exists_coprime_pow_mem_of_mem_closure_zpowers (χ : E →* ℤ_[p]ˣ) {x d : E} (hx : ¬ IsOfFinOrder (χ x)) (h : d ∈ (zpowers x).topologicalClosure) (o : χ d = 1) (N : OpenNormalSubgroup E) : ∃ m, ¬ p ∣ m ∧ d ^ m ∈ N := by
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨c, m, a, b⟩ := Nat.exists_eq_pow_mul_and_not_dvd (index_ne_zero_of_finite (H := N.toSubgroup)) p hp.out.ne_one
  refine ⟨m, a, by_contra fun z => hx (isOfFinOrder_iff_pow_eq_one.2 ⟨(p - 1) * p ^ c, Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _), Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)⟩)⟩
  obtain ⟨i, e, t, rfl⟩ := exists_eq_pow_mul_pow_of_mem_closure_zpowers h (pow_pos hp.out.pos (n + c))
  have ni : ¬ p ^ c ∣ i := by
    rintro ⟨j, rfl⟩
    refine z ?_
    rw [mul_comm _ j, pow_mul, pow_add, pow_mul, ← (t.pow_pow _ _).mul_pow, ← pow_mul, ← b]
    exact pow_index_mem N.toSubgroup _
  let φ := (powMonoidHom (p - 1)).comp ((Units.map (PadicInt.toZModPow (p := p) n).toMonoidHom).comp χ)
  have k : ∀ y, φ y ^ p ^ (n + c) = 1 := fun y => by
    rw [MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    refine (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient _)).trans ((Nat.totient_dvd_of_dvd (pow_dvd_pow p (by omega : n ≤ n + c + 1))).trans ?_)
    rw [Nat.totient_prime_pow_succ hp.out, mul_comm]
  have k1 : φ x ^ i = 1 := by
    have : φ (x ^ i * e ^ p ^ (n + c)) = 1 := by simp only [φ, MonoidHom.comp_apply, o, map_one]
    rwa [map_mul, map_pow, map_pow, k, mul_one] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one (k x))
  have : φ x ^ p ^ c = 1 := orderOf_dvd_iff_pow_eq_one.1 (hj ▸ pow_dvd_pow p (le_of_not_ge fun l => ni ((pow_dvd_pow p l).trans (hj ▸ orderOf_dvd_of_pow_eq_one k1))))
  simpa [φ, pow_mul] using congrArg Units.val this

theorem exists_continuous_character_not_isOfFinOrder (ba : CompactMatrixGroupFiniteEntryField) (f : E →* Multiplicative (PadicAlgCl p)) (hf : Continuous f) {y : E} (h : f y ≠ 1) : ∃ ψ : E →* PadicAlgCl p, Continuous ψ ∧ ¬ IsOfFinOrder (ψ y) := by
  have cf : Continuous fun e => (f e).toAdd := hf
  obtain ⟨L, _, hL⟩ := ba p E 2 ⟨⟨fun e => !![1, (f e).toAdd; 0, 1], by simp [Matrix.one_fin_two]⟩, fun a b => by simp [add_comm]⟩
    (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [cf, continuous_const])
  replace hL : ∀ e, (f e).toAdd ∈ L := fun e => hL e 0 1
  obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ_[p] (⟨_, hL y⟩ : L.toSubmodule)).1 fun c => h (congrArg Subtype.val c))
  have : FiniteDimensional ℚ_[p] L.toSubmodule := ‹FiniteDimensional ℚ_[p] L›
  have cg : Continuous fun e => l ⟨_, hL e⟩ := l.continuous_of_finiteDimensional.comp (cf.subtype_mk _)
  obtain ⟨C, hC⟩ := (isCompact_range cg).isBounded.exists_norm_le
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℚ_[p] (max C 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  let g : E → ℤ_[p] := fun e => ⟨l ⟨_, hL e⟩ / t, by rw [norm_div, div_le_one t0]; exact (hC _ ⟨e, rfl⟩).trans ((le_max_left _ _).trans ht.le)⟩
  have ad : ∀ a b, g (a * b) = g a + g b := fun a b => Subtype.ext (by
    change _ / t = _ / t + _ / t
    rw [← add_div, ← map_add]; exact congrArg (l · / t) (Subtype.ext (by simp)))
  have tp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  have : IsBoundedSMul ℤ_[p] ℚ_[p] := .of_norm_smul_le fun a b => (norm_mul (a : ℚ_[p]) b).le
  let κ : AddChar ℤ_[p] ℚ_[p] := PadicInt.addChar_of_value_at_one (p : ℚ_[p]) tp
  have ck : Continuous κ := PadicInt.continuous_addChar_of_value_at_one tp
  refine ⟨(algebraMap ℚ_[p] (PadicAlgCl p)).toMonoidHom.comp (κ.toMonoidHom.comp (MonoidHom.mk' (fun e => ofAdd (g e)) ad)),
    (continuous_algebraMap _ _).comp (ck.comp ((cg.div_const t).subtype_mk _)), fun o => ?_⟩
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have k1 : κ (n * g y) = 1 := (algebraMap ℚ_[p] (PadicAlgCl p)).injective (by rw [← nsmul_eq_mul, κ.map_nsmul_eq_pow, map_pow, map_one]; exact hn)
  have k2 : ∀ u, κ (u * (n * g y)) = 1 := fun u => PadicInt.denseRange_natCast.induction_on u (isClosed_eq (by fun_prop) continuous_const) fun i => by
    rw [← nsmul_eq_mul, κ.map_nsmul_eq_pow, k1, one_pow]
  have z : (n : ℤ_[p]) * g y ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') fun c => hl ((div_eq_zero_iff.1 (congrArg Subtype.val c)).resolve_right (norm_pos_iff.1 t0))
  have := k2 (PadicInt.unitCoeff z)⁻¹.1
  rw [(Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec z), ← Nat.cast_pow, ← nsmul_one, κ.map_nsmul_eq_pow, PadicInt.addChar_of_value_at_one_def] at this
  norm_cast at this
  simp [hp.out.ne_zero] at this

theorem exists_closed_subgroup_extend_additive_hom (χ : E →* ℤ_[p]ˣ) {G U : Subgroup E} [n : G.Normal] (cG : IsClosed (G : Set E)) (cU : IsClosed (U : Set E)) (k : G ≤ χ.ker) {x : E} (hx : ¬ IsOfFinOrder (χ x)) (xU : x ∈ U)
    (z : E → PadicAlgCl p) (cz : ContinuousOn z (G ⊓ U : Subgroup E)) (ad : ∀ a ∈ G ⊓ U, ∀ b ∈ G ⊓ U, z (a * b) = z a + z b) (iv : ∀ a ∈ G ⊓ U, z (x⁻¹ * a * x) = z a) :
    ∃ H ≤ U, IsClosed (H : Set E) ∧ G ⊓ U ≤ H ∧ x ∈ H ∧ ∃ f : H →* Multiplicative (PadicAlgCl p), Continuous f ∧ ∀ h : H, h.1 ∈ G → (f h).toAdd = z h := by
  set D := (zpowers x).topologicalClosure
  have cD : IsClosed (D : Set E) := isClosed_topologicalClosure _
  have DU : D ≤ U := topologicalClosure_minimal _ (zpowers_le.2 xU) cU
  have z1 : z 1 = 0 := by simpa using ad 1 (one_mem _) 1 (one_mem _)
  have cj : ∀ u ∈ U, ∀ a ∈ G ⊓ U, u * a * u⁻¹ ∈ G ⊓ U := fun u hu a ha => ⟨n.conj_mem a ha.1 u, U.mul_mem (U.mul_mem hu ha.2) (U.inv_mem hu)⟩
  have z0 : ∀ d ∈ D, d ∈ G → z d = 0 := fun d h g => norm_le_zero_iff.1 (le_of_forall_gt fun ε e => by
    obtain ⟨O, o, o1, s⟩ := mem_nhdsWithin.1 (cz 1 (one_mem _) (Metric.ball_mem_nhds _ e))
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o o1
    obtain ⟨m, a, b⟩ := exists_coprime_pow_mem_of_mem_closure_zpowers χ hx h (k g) N
    have dm : d ∈ G ⊓ U := ⟨g, DU h⟩
    have pw : ∀ i : ℕ, z (d ^ i) = i * z d := fun i => by
      induction i with
      | zero => simp [z1]
      | succ i ih => rw [pow_succ, ad _ (pow_mem dm i) _ dm, ih]; push_cast; ring
    simpa [z1, pw, padicAlgCl_norm_natCast_eq_one_of_not_dvd₂ a] using s ⟨hN b, pow_mem dm m⟩)
  let T : Subgroup E :=
    { carrier := {u | u ∈ U ∧ ∀ a ∈ G ⊓ U, z (u * a * u⁻¹) = z a}
      one_mem' := ⟨one_mem _, by simp⟩
      mul_mem' := fun {u v} a b => ⟨mul_mem a.1 b.1, fun y c => by rw [← b.2 y c, ← a.2 _ (cj v b.1 y c)]; simp [mul_assoc]⟩
      inv_mem' := fun {u} a => ⟨inv_mem a.1, fun y c => by rw [← a.2 _ (cj _ (inv_mem a.1) y c)]; simp [mul_assoc]⟩ }
  have DT : D ≤ T := topologicalClosure_minimal _ (zpowers_le.2 (inv_mem_iff.1 ⟨inv_mem xU, by simpa using iv⟩)) (by
    have : (T : Set E) = (U : Set E) ∩ ⋂ a ∈ G ⊓ U, (U : Set E) ∩ (fun u => z (u * a * u⁻¹)) ⁻¹' {z a} := Set.ext fun u => and_congr_right fun h => by simp [show u ∈ U from h]
    rw [this]
    exact cU.inter (isClosed_biInter fun a ha => (cz.comp (by fun_prop) fun u hu => cj u hu a ha).preimage_isClosed_of_isClosed cU isClosed_singleton))
  have dc : ∀ h : ↥((G ⊔ D) ⊓ U), ∃ g ∈ G ⊓ U, ∃ d ∈ D, g * d = h := fun h => by
    obtain ⟨g, a, d, b, c⟩ := (normal_mul G D).le h.2.1
    exact ⟨g, ⟨a, (mul_mem_cancel_right (DU b)).1 ((show g * d = h from c) ▸ h.2.2)⟩, d, b, c⟩
  choose g g1 d d1 e using dc
  have key : ∀ h : ↥((G ⊔ D) ⊓ U), ∀ a ∈ G ⊓ U, ∀ b ∈ D, a * b = h → z (g h) = z a := fun h a ha b hb c => by
    have s : g h = a * (b * (d h)⁻¹) := by rw [← mul_assoc, c, ← e, mul_inv_cancel_right]
    have t := (mul_mem_cancel_left ha).1 (s ▸ g1 h)
    rw [s, ad _ ha _ t, z0 _ (mul_mem hb (inv_mem (d1 h))) t.1, add_zero]
  refine ⟨(G ⊔ D) ⊓ U, inf_le_right, (normal_mul G D ▸ (cG.isCompact.mul cD.isCompact).isClosed : IsClosed ((G ⊔ D : Subgroup E) : Set E)).inter cU, inf_le_inf_right _ le_sup_left,
    ⟨mem_sup_right (le_topologicalClosure _ (mem_zpowers x)), xU⟩, MonoidHom.mk' (fun h => ofAdd (z (g h))) fun a b => ?_, continuous_ofAdd.comp (continuous_iff_isClosed.2 fun C c => ?_),
    fun h a => key h h ⟨a, h.2.2⟩ 1 (one_mem _) (mul_one _)⟩
  · have t := cj _ (DU (d1 a)) _ (g1 b)
    rw [key (a * b) _ (mul_mem (g1 a) t) _ (mul_mem (d1 a) (d1 b)) (by rw [coe_mul, ← e a, ← e b]; group), ad _ (g1 a) _ t, (DT (d1 a)).2 _ (g1 b), ofAdd_add]
  · convert ((cz.preimage_isClosed_of_isClosed (cG.inter cU) c).isCompact.mul cD.isCompact).isClosed.preimage (continuous_subtype_val (p := (· ∈ (G ⊔ D) ⊓ U))) using 1
    ext h
    exact ⟨fun a => ⟨_, ⟨g1 h, a⟩, _, d1 h, e h⟩, fun ⟨a, ha, b, hb, c⟩ => show z _ ∈ C from key h a ha.1 b hb c ▸ ha.2⟩
end ProPGrothendieck.MarkedExtensions₂.B

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.CoveringsOfLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t y : X.Ω}
theorem exists_galois_squaring_roots_of_unity (X : ClosedCurveField p) (hp : p ≠ 2) : ∃ σ : padicAbsGaloisGroup p, ∀ c j, c ^ p ^ j = 1 → σ c = c ^ 2 := by
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  exact ⟨σ, fun a j o => by rw [padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]⟩
theorem subPadic_self : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨.id _⟩⟩
theorem ut_of_isUnitOffCusps (h : Transcendental (Qb p) y) (m : t ∈ (Qb p)⟮y⟯) (o : isUnitOffCusps t y) : HasNonconstantProPUnit p (Qb p)⟮y⟯ (puncturePlaces _ t) :=
  ⟨y, h, fun s _ => s.1.commutes (AdjoinSimple.gen _ y), fun V v n => o V ((comap_notMem_iff_isPlaceOffPunctures m v).1 n)⟩
theorem conj_range_normal {Q : Type} [Group Q] : (MulAut.conj : Q →* _).range.Normal := ⟨by
  rintro _ ⟨a, rfl⟩ k
  exact ⟨k a, MulEquiv.ext fun x => by simp⟩⟩
theorem exists_mul_ne_mul_comm_of_units {Q : Type} [Group Q] [TopologicalSpace Q] {h : Ge (Qb p)⟮y⟯ →* Q} (G : IsProPCurveGroup p (puncturePlaces _ t) h) (hy : Transcendental (Qb p) y) (m : t ∈ (Qb p)⟮y⟯) (o1 : isUnitOffCusps t y) (o2 : isUnitOffCusps t (y - 1)) :
    ∃ a b : Q, a * b ≠ b * a :=
  let ⟨u, v, n⟩ := exists_commutator_notMem_nu_of_units hy m o1 o2
  ⟨h u, h v, fun e => n (G.2.2.2.le (by rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, e, inv_mul_cancel]))⟩
theorem not_forAllOuterCentralizers_of_transcendental (hp : p ≠ 2) (hy : Transcendental (Qb p) y) : ¬ ForAllOuterCentralizers fun q u i _ n => q = p → u → i → n := fun H => by
  classical
  have := isAlgebraic_adjoin_transcendental hy
  have my := mem_adjoin_simple_self (Qb p) y
  have m := mnT_mem my
  have o0 : isUnitOffCusps (mnT y) y := by simpa using isUnitOffCusps_mnT_sub_natCast hy (Nat.zero_le p)
  have o1 : isUnitOffCusps (mnT y) (y - 1) := by simpa using isUnitOffCusps_mnT_sub_natCast hy (NeZero.pos p)
  obtain ⟨Q, _, _, _, _, h, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces hy (mnT y))
  obtain ⟨κ, k⟩ := action_on_proP_group_of_line_covering G m
  have d : ∀ g : X.Au, g y = y ∨ g y = -y → g ∈ X.PointwiseFixingSubgroup {y ^ 2, mnT y} := fun g o => mem_Fx_iff_forall_apply_eq.2 fun x hx => by
    rcases hx with rfl | rfl
    · rcases o with o | o <;> simp [o]
    · exact map_mnT_eq_of_eq_or_eq_neg g o
  let N := ((MulAction.stabilizer X.Au y).subgroupOf _).map κ
  have i : ∀ (g) (a : Ge (Qb p)⟮y⟯), (∀ x, a.1 x = g.1 x) → MulAut.conj (h a) = κ g := fun g a e => MulEquiv.ext (G.2.2.1.forall.2 fun u => by
    rw [← (k g).2.1 u (a * u * a⁻¹) fun x => by rw [← e, ← e]; exact congrArg (fun z => a.1 (u.1 z)) (a.1.symm_apply_apply x)]
    simp)
  have R : ∀ g (a : Qb p) N, isUnitOffCusps (mnT y) (y - X.c a) → (∀ c j, c ^ p ^ j = 1 → g.1 (X.c c) = X.c (c ^ N)) → κ g ∈ MulAut.conj.range → IsAlgebraic (Qb p) ((y - X.c a) ^ N / g.1 (y - X.c a)) :=
    fun g a N o e n => by
      obtain ⟨b, f⟩ := (k g).2.2 n
      have s : y - X.c a ∈ (Qb p)⟮y⟯ := sub_mem my (_root_.algebraMap_mem _ _)
      have := isAlgebraic_pow_div_of_commutes_on_roots (restrictScalarsAut₂ b * g.1) (fun c j o => (congrArg b.1 (e c j o)).trans (geometric_fixes_const b _)) s fun u j r q => f u r fun n => maxProPUnramifiedKernel_fixes_iterated_root m my o0 (a := a) (k := 0) (w := y) (by simpa using o) (by simp) q
      rwa [show (restrictScalarsAut₂ b * g.1) _ = _ from b.1.commutes ⟨_, aut_mem_adjoin_of_fixes_square g _ s⟩] at this
  obtain ⟨θ, θ1, θ2⟩ := exists_aut_scaling_transcendental_lift hy 1 (neg_ne_zero.2 one_ne_zero)
  have θ3 : θ y = -y := by simpa using θ1
  have := R ⟨θ, d θ (.inr θ3)⟩ 1 1 (by simpa using o1) (fun c _ _ => by simpa using θ2 c) (H p X.Ω Q _ _ h N _ {y} hp G (exists_mul_ne_mul_comm_of_units G hy m o0 o1) (by rintro _ ⟨g, -, rfl⟩; exact (k g).1)
    ?_ (k _).1 ?_ ?_ rfl (ut_of_isUnitOffCusps hy m o0) ?_)
  · change IsAlgebraic _ (_ / θ _) at this
    rw [map_sub, θ1, θ2] at this
    have := eq_mul_of_isAlgebraic_linear_quotient hy (neg_ne_zero.2 one_ne_zero) this
    norm_num at this
  · rintro _ ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := G.2.2.1 q
    have e : restrictScalarsAut₂ a y = y := a.1.commutes ⟨y, my⟩
    exact ⟨⟨restrictScalarsAut₂ a, d _ (.inl e)⟩, e, (i _ a fun _ => rfl).symm⟩
  · rintro _ ⟨g, e, rfl⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    have e1 : g.1 y = y := e
    have r : X.res θ = 1 := res_eq_one_iff_fixes_Cs.2 (mem_Fx_iff_forall_apply_eq.2 (Set.forall_mem_range.2 θ2))
    obtain ⟨a, f⟩ := exists_galois_adjoin_of_fixes_constants (y := y) (θ * g.1 * θ⁻¹ * g.1⁻¹) (by
      show θ (g.1 (θ.symm (g.1.symm y))) = y
      rw [g.1.symm_apply_eq.2 e1.symm, θ.symm_apply_eq.2 (show y = θ (-y) by simp [θ3])]
      simp [θ3, e1]) (fun c => by rw [← c_res_eq_apply_c]; simp [r])
    exact ⟨h a, i _ a f⟩
  · intro s κ' e f n o
    have e1 := e y (Finset.mem_singleton_self y)
    have : κ' ∈ N := ⟨⟨s, d s (.inl e1)⟩, e1, MulEquiv.ext (G.2.2.1.forall.2 fun u => let ⟨v, a, b⟩ := f u; ((k _).2.1 u v a).symm.trans b)⟩
    exact mul_mem (mul_mem this o) (inv_mem this)
  · by_contra n
    obtain ⟨σ, hσ⟩ := exists_galois_squaring_roots_of_unity X hp
    obtain ⟨g, gy, rfl⟩ := exists_apply_eq_self_and_res_eq hy σ
    obtain ⟨n, n0, -, o, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero n (a := κ ⟨g, d g (.inl gy)⟩) ⟨_, gy, rfl⟩
    have := R (⟨g, d g (.inl gy)⟩ ^ n) 0 (2 ^ n) (by simpa using o0) (fun c j e => by
      show (g ^ n) _ = _
      clear o n0
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, ← c_res_eq_apply_c, map_pow, hσ c j e, ← pow_mul, pow_succ']) (by rwa [map_pow])
    have e : (g ^ n) y = y := (MulAction.stabilizer X.Au y).pow_mem gy n
    obtain ⟨j, f⟩ : ∃ j, 2 ^ n = j + 1 + 1 := ⟨2 ^ n - 2, by have := Nat.one_lt_two_pow n0.ne'; omega⟩
    rw [map_zero, sub_zero, Subgroup.coe_pow, e, f, pow_succ, mul_div_cancel_right₀ _ (transcendental_sub_const_and_ne_zero hy 0).2] at this
    exact hy.pow j.succ_pos this
theorem exists_examples_over_algebraicClosure (hp : p ≠ 2) (ht : Transcendental (Qb p) t) : (¬ ForAllMapsOverSubPadicGalois fun q u _ g _ => q = p → u → g) ∧ ¬ ForAllOuterCentralizers fun q u _ g _ => q = p → u → g := by
  have := isAlgebraic_adjoin_transcendental ht
  have m := mem_adjoin_simple_self (Qb p) t
  obtain ⟨Q, _, _, _, _, h, G⟩ := exists_isProPCurveGroup (cv_adjoin_puncturePlaces ht t)
  obtain ⟨κ, k⟩ := action_on_proP_group_of_line_covering G m
  obtain ⟨σ, hσ⟩ := exists_galois_squaring_roots_of_unity X hp
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq ht σ
  obtain ⟨ψ, Δ, c, e, f, uq⟩ := induced_tripod_map_and_inducing_curve_maps ht G G g gt le_rfl (N := 2) fun a j o => by rw [← c_res_eq_apply_c, hσ a j o]
  let G0 : X.PointwiseFixingSubgroup {t ^ 2, t} := ⟨g, mem_Fx_iff_forall_apply_eq.2 (by simp [gt])⟩
  have z : ∀ q, κ G0⁻¹ q = ψ q := G.2.2.1.forall.2 fun u => ((k _).2.1 u (Δ u) fun x => g.eq_symm_apply.2 ((f u _).symm.trans (congrArg u.1 (g.apply_symm_apply x)))).symm.trans (e u).symm
  have ut := ut_of_isUnitOffCusps ht m fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1
  obtain ⟨a, b, na⟩ := exists_mul_ne_mul_comm_of_units G ht m (fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).1) fun V v => (valuation_eq_one_and_valuation_sub_one_eq_one ht v).2
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have ge : ∀ s : X.Ω ≃ₐ[(Qb p)⟮t⟯] X.Ω, s ∈ Ge (Qb p)⟮t⟯ := fun s => (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => let ⟨c, o⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o; o ▸ s.commutes (algebraMap (Qb p) _ c)
    let j := h.comp ((MonoidHom.id _).codRestrict _ ge)
    have cj : Continuous j := G.2.1.comp (continuous_id.subtype_mk _)
    obtain ⟨u, rfl⟩ := G.2.2.1 a
    obtain ⟨v, rfl⟩ := G.2.2.1 b
    obtain ⟨f, ⟨θ, -, a, b⟩, -⟩ := H p ℚ_[p] (Qb p) X.Ω Q _ _ _ _ (ψ.comp j) j hp subPadic_self G.1 G.1 cj (G.2.2.1.forall.2 fun u => ⟨u.1, rfl⟩)
      (Subgroup.ext fun s => ⟨fun o => ⟨⟨s, ge s⟩, G.2.2.2.le o, rfl⟩, by rintro ⟨n, o, rfl⟩; exact G.2.2.2.ge o⟩)
      ⟨u.1, u.2, v.1, v.2, fun o => na ((κ G0⁻¹).injective (by rw [z, z, ← map_mul, ← map_mul]; exact o))⟩ (c.comp cj) (fun s o => (congrArg ψ (G.2.2.2.ge o)).trans ψ.map_one)
      (fun s s' _ x o => ((mem_Ge_iff_fixes_algebraic _ _).1 (ge s) x o).trans ((mem_Ge_iff_fixes_algebraic _ _).1 (ge s') x o).symm) rfl ut
    exact (uq f θ a fun u u' o => (b u.1 u'.1 fun x => (o x).symm).symm).2 rfl
  · have n := conj_range_normal (Q := Q)
    obtain ⟨θ, a, b⟩ := H p X.Ω Q _ _ h MulAut.conj.range (κ G0⁻¹) ∅ hp G ⟨a, b, na⟩ (by rintro _ ⟨q, rfl⟩; exact (continuous_const.mul continuous_id).mul continuous_const) le_rfl (k _).1
      (fun n' o => mul_mem (n.conj_mem _ o _) (inv_mem o)) (fun _ _ _ _ _ o => n.conj_mem _ o _) rfl ut
    exact (uq ((θ.toAlgHom.comp (Qb p)⟮t⟯.val).codRestrict (Qb p)⟮t⟯.toSubalgebra fun x => (a _).2 x.2) θ (fun _ => rfl) fun u u' o => (z _).symm.trans (b u u' o)).2 rfl
end ProPGrothendieck.HyperbolicCurves

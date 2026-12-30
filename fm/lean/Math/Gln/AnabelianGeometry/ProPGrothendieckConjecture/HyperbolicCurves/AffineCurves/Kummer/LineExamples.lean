import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.AlgebraicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.CommutatorsOnRoots

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem exists_line_example_of_transcendental {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {y : X.Ω} (hp : p ≠ 2) (hy : Transcendental (Qb p) y) : ¬ ForAllMapsOverSubPadicGalois fun q u i _ r => q = p → u → i → ¬ r := fun H => by
  have := isAlgebraic_adjoin_transcendental hy
  let K := fixedField (commutator (Qb p ≃ₐ[ℚ_[p]] Qb p))
  have my := mem_adjoin_simple_self (Qb p) y
  have ky := mem_adjoin_simple_self K y
  have m := mnT_mem my
  have o0 : isUnitOffCusps (mnT y) y := by simpa using isUnitOffCusps_mnT_sub_natCast hy (Nat.zero_le p)
  have o1 : isUnitOffCusps (mnT y) (y - 1) := by simpa using isUnitOffCusps_mnT_sub_natCast hy (NeZero.pos p)
  obtain ⟨C, cv, ok, dn, up⟩ := exists_curve_over_subfield K hy (mnT_mem ky) m
  have := cv.2.2.2.1
  have := normal_map_Nu K⟮y⟯ C p
  have : IsClosed ((MaxProPUnramifiedKernel K⟮y⟯ C p).map (Ge K⟮y⟯).subtype : Set (X.Ω ≃ₐ[K⟮y⟯] X.Ω)) := (isClosed_Ge K⟮y⟯).isClosedEmbedding_subtypeVal.isClosedMap _ (by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1)
  let j := QuotientGroup.mk' ((MaxProPUnramifiedKernel K⟮y⟯ C p).map (Ge K⟮y⟯).subtype)
  have jj : ∀ a b, j a = j b → ∃ n ∈ MaxProPUnramifiedKernel (Qb p)⟮y⟯ (puncturePlaces _ (mnT y)) p, ∀ x, b x = a (n.1 x) := fun a b e =>
    let ⟨n, o, f⟩ := QuotientGroup.eq.1 e
    let ⟨n', o', f'⟩ := dn n o
    ⟨n', o', fun x => a.symm_apply_eq.1 ((f' x).trans (DFunLike.congr_fun f x)).symm⟩
  have ge : ∀ {M : IntermediateField (Qb p) X.Ω} (u : Ge M), y ∈ M → ∃ s ∈ Ge K⟮y⟯, ∀ x, s x = u.1 x := fun u o =>
    let ⟨s, e⟩ := up (restrictScalarsAut₂ u) (u.1.commutes ⟨y, o⟩) fun c _ => geometric_fixes_const u c
    ⟨s, (mem_Ge_iff_fixes_algebraic _ _).2 fun x h => (e x).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 x ((isAlgebraic_iff_isAlgebraic_closure K).1 h)), e⟩
  refine H p ℚ_[p] K X.Ω _ _ _ C C j j hp subPadic_self cv cv QuotientGroup.continuous_mk QuotientGroup.mk_surjective (QuotientGroup.ker_mk' _) ?_ QuotientGroup.continuous_mk
    (fun s o => (QuotientGroup.eq_one_iff _).2 ⟨s, o, rfl⟩) (fun s s' e x h => ?_) rfl
    ⟨y, fun h => hy ((isAlgebraic_iff_isAlgebraic_closure K).1 h), fun s _ => s.1.commutes ⟨y, ky⟩, fun V v n => o0 V (ok V v n)⟩ ?_ fun n n0 => ?_
  · obtain ⟨u, v, n⟩ := exists_commutator_notMem_nu_of_units hy m o0 o1
    obtain ⟨a, a1, a2⟩ := ge u my
    obtain ⟨b, b1, b2⟩ := ge v my
    refine ⟨b, b1, a, a1, fun e => n ?_⟩
    obtain ⟨c, c1, c2⟩ := jj _ _ e
    convert c1 using 1
    refine Subtype.ext (AlgEquiv.ext fun x => (v * u).1.symm_apply_eq.2 ?_)
    show u.1 (v.1 x) = v.1 (u.1 (c.1 x))
    simpa only [AlgEquiv.mul_apply, a2, b2] using c2 x
  · obtain ⟨c, -, c2⟩ := jj _ _ e
    rw [c2, (mem_Ge_iff_fixes_algebraic _ _).1 c.2 x ((isAlgebraic_iff_isAlgebraic_closure K).1 h)]
  swap
  · have : NeZero n := ⟨n0⟩
    obtain ⟨z, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
    exact ⟨⟨z, fun γ => commutator_fixes_root_of_unity γ.2 n0 h.pow_eq_one⟩, .of_map_of_injective (f := K.val) h Subtype.val_injective⟩
  by_contra n
  obtain ⟨τ, hτ⟩ := exists_galois_squaring_roots_of_unity X hp
  obtain ⟨γ, h, mv⟩ := exists_commutator_moving_roots_of_p τ hτ
  obtain ⟨g, gy, rfl⟩ := exists_apply_eq_self_and_res_eq hy γ
  obtain ⟨s, e⟩ := up g gy fun c o => (c_res_eq_apply_c g c).symm.trans (congrArg X.c (o ⟨_, h⟩))
  obtain ⟨N, N0, -, o⟩ := Subgroup.exists_pow_mem_of_index_ne_zero n (j s)
  have := (Ge_normal₃ K⟮y⟯).map j QuotientGroup.mk_surjective
  obtain ⟨_, ⟨b, b1, rfl⟩, c, c1, f⟩ := Subgroup.mem_sup_of_normal_left.1 o
  rw [← map_pow, ← eq_inv_mul_iff_mul_eq, ← map_inv, ← map_mul] at f
  subst f
  obtain ⟨a, ea, na⟩ := mv N N0
  let g' : X.Au := ((b⁻¹ * s ^ N).restrictScalars K).restrictScalars ℚ_[p]
  have r : ∀ c, g' (X.c c) = X.c ((X.res g ^ N) c) := fun c => by
    have : ∀ (n : ℕ) x, (s ^ n) x = (g ^ n) x := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n i => exact fun x => by rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, i]
    show b⁻¹ ((s ^ N) _) = _
    rw [this, ← c_res_eq_apply_c, map_pow]
    exact (mem_Ge_iff_fixes_algebraic _ _).1 (inv_mem b1) _ ((isAlgebraic_iff_isAlgebraic_closure K).2 (isAlgebraic_algebraMap _))
  obtain ⟨w, ew⟩ := IsAlgClosed.exists_pow_nat_eq y (NeZero.pos (p ^ (N + 1)))
  have hw : Transcendental (Qb p) w := fun o => hy (ew ▸ o.pow _)
  have mw := mem_adjoin_simple_self (Qb p) w
  obtain ⟨z, ez⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (r := g' w / w) (NeZero.pos (p ^ (N + 1))) (by
    rw [div_pow, ← map_pow, ew, show g' y = y from (b⁻¹ * s ^ N).commutes ⟨y, ky⟩, div_self (transcendental_sub_const_and_ne_zero hy 0).2]; exact isAlgebraic_one))
  rw [eq_div_iff (transcendental_sub_const_and_ne_zero hw 0).2] at ez
  have R : ∀ a : Qb p, isUnitOffCusps (mnT y) (y - X.c a ^ p ^ (N + 1)) → (X.res g ^ N) a = z * a := fun a o => by
    have := isAlgebraic_pow_div_of_commutes_on_roots (y := w) (N := 1) g' (fun c k e => by rw [r, commutator_fixes_root_of_unity (pow_mem h N) (NeZero.ne _) e, pow_one]) (sub_mem mw (_root_.algebraMap_mem _ a)) fun u k x q => by
      obtain ⟨d, d1, d2⟩ := ge u (ew ▸ pow_mem mw _)
      obtain ⟨n, n1, n2⟩ := jj (d * (b⁻¹ * s ^ N)) (b⁻¹ * s ^ N * d) ((j.map_mul _ _).trans ((c1 _ ⟨d, d1, rfl⟩).trans (j.map_mul _ _).symm))
      have := n2 x
      rw [maxProPUnramifiedKernel_fixes_iterated_root m my o0 o ew q n1] at this
      rw [← d2, ← d2]
      exact this.symm
    rw [map_sub, ← ez, ← c_eq_algebraMap₂, r] at this
    exact eq_mul_of_isAlgebraic_linear_quotient hw (fun o => (map_ne_zero g').2 (transcendental_sub_const_and_ne_zero hw 0).2 (by rw [← ez, o, map_zero, zero_mul])) this
  have z1 := R 1 (by simpa using o1)
  rw [map_one, mul_one] at z1
  exact na (by rw [R a (by rw [← map_pow, ea, map_natCast]; exact isUnitOffCusps_mnT_sub_natCast hy le_rfl), ← z1, one_mul])
theorem nonconstantUnitExamples_holds : ProPGrothendieck.HyperbolicCurves.NonconstantUnitExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, w, hw⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  exact ⟨exists_line_example_of_transcendental hp hw, (exists_examples_over_algebraicClosure hp hw).1, not_forAllOuterCentralizers_of_transcendental hp hw, (exists_examples_over_algebraicClosure hp hw).2⟩
end ProPGrothendieck.HyperbolicCurves

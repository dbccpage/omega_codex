import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem mem_of_valuation_mul_one_sub_eq_one {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {t : Ω} (h : V.valuation (t * (1 - t)) = 1) : t ∈ V ∧ t⁻¹ ∈ V ∧ (t - 1)⁻¹ ∈ V := by
  have a : t ∈ V := by_contra fun n => by
    have o : 1 < V.valuation t := not_le.1 (mt (V.valuation_le_one_iff t).1 n)
    rw [map_mul, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one])] at h
    exact (o.trans_le (le_mul_of_one_le_right' o.le)).ne' h
  have b : (t * (1 - t))⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  have c : t * (1 - t) ≠ 0 := fun e => by simp [e] at h
  have c0 := left_ne_zero_of_mul c
  have c1 := right_ne_zero_of_mul c
  refine ⟨a, ?_, ?_⟩
  · convert mul_mem (sub_mem (one_mem V) a) b using 1
    field_simp
  · convert neg_mem (mul_mem a b) using 1
    rw [← neg_sub, inv_neg]
    field_simp
variable {p : ℕ} [Fact p.Prime]
theorem thrice_punctured_line_infinite_image (hp : p ≠ 2) (X : ClosedCurveField p) (t : X.Ω) (C) (tp : IsThreePointSet (K := ℚ_[p]) t C) : HasInfiniteOuterImage₂ {p} _ C := by
  have hq : p.Prime := Fact.out
  have hK := fun x : X.Ω => (isAlgebraic_padic_iff_mem_Cs (x := x)).trans isAlgebraic_Qb_iff_mem_Cs.symm
  have ht : Transcendental (Qb p) t := fun a => tp.1 ((hK t).2 a)
  have le : NuS _ C {p} ≤ NuS _ (threePointPlaces ℚ_[p] t) {p} := sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v n => u.2.2.2 V v ((pl_and_comap_notMem_iff_isPlaceOffPunctures hK).2 ⟨⟨v.1, fun x o => v.2 x ((hK x).2 o)⟩, by
    obtain ⟨a, b, c⟩ := mem_of_valuation_mul_one_sub_eq_one V ((tp.2 V v).1 n)
    rintro x (rfl | rfl | rfl) <;> assumption⟩).2⟩
  have := isAlgebraic_adjoin_transcendental ht
  have := ((ev_holds₂ p X hp).2 t ht).1
  have m := mem_adjoin_simple_self (Qb p) t
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq ht σ
  have hg : ∀ c j, c ^ p ^ j = 1 → g (X.c c) = X.c (c ^ 2) := fun a j o => by
    rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
  have nz : ∀ j k, 0 < k → k < p ^ j → X.c (X.ζ j ^ (k + 1)) ≠ X.c (X.ζ j) := fun j k a b e => by
    rw [X.c.injective.eq_iff, pow_succ, mul_eq_right₀ ((X.ep j).1.ne_zero (NeZero.ne _))] at e
    exact (X.ep j).1.pow_ne_one_of_pos_of_lt a.ne' b e
  intro U
  have := isGalois_of_isAlgClosed_of_charZero ℚ_[p]⟮t⟯
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  let s := (galEquivFixingSubgroup ℚ_[p]⟮t⟯).symm ⟨g, by rwa [Fx_adjoin_eq, mem_Fx_singleton_iff]⟩
  obtain ⟨n, n0, -, o⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
  have hs : ∀ j n, (s ^ n) (X.c (X.ζ j)) = X.c (X.ζ j ^ 2 ^ n) := fun j n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, AlgEquiv.mul_apply, show s _ = _ from hg _ j (X.ep j).1.pow_eq_one, map_pow, map_pow, i, pow_succ 2, pow_mul, map_pow _ _ 2]
  obtain ⟨ψ, s1, s2, s3⟩ := exists_surjective_geometric_group_threePointPlaces hK (t := t)
  obtain ⟨-, u, -, -, -, hu⟩ := exists_inertia_map_root_eq_zeta_mul ht 0
  obtain ⟨u, rfl⟩ := s1 u
  simp only [map_zero, sub_zero, s2] at hu
  refine ⟨_, o, fun τ a => ⟨u, u.2, fun ⟨w, w1, w2⟩ => nz (2 ^ n) (2 ^ n - 1) (Nat.sub_pos_of_lt (Nat.one_lt_two_pow n0.ne'))
    ((Nat.sub_le _ _).trans_lt (Nat.lt_pow_self hq.one_lt)) ?_⟩⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ 2 ^ n))
  have rt : ∀ (b : X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) r, r ^ p ^ 2 ^ n = t → b r ^ p ^ 2 ^ n = t := fun b r e => by
    rw [← map_pow, e]; exact b.commutes (AdjoinSimple.gen _ t)
  have e := (s2 w _).symm.trans (maxProPUnramifiedKernel_fixes_tripod_root ht m (.inl (rt u.1 _ (rt (τ * s ^ n) r hr))) (s3 {p} rfl w (le w1)))
  rw [show w.1 = _ from w2, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel_right, inv_mul_cancel_right, AlgEquiv.mul_apply, hu _ _ hr,
    hu _ _ (rt _ r hr), map_mul, AlgEquiv.mul_apply, hs, (mem_Ge_iff_fixes_algebraic _ _).1 a _ (isAlgebraic_padic_iff_mem_Cs.2 ⟨_, rfl⟩)] at e
  rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  exact mul_right_cancel₀ (fun z => (transcendental_sub_const_and_ne_zero ht 0).2 (by rw [← rt (τ * s ^ n) r hr, z, zero_pow (NeZero.ne _)])) e
theorem It_padic_of_ne_two (hp : p ≠ 2) : HasTripodInfiniteImage {p} ℚ_[p] := by
  obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
  let f : Qb p →ₐ[ℚ_[p]] AlgebraicClosure (RatFunc ℚ_[p]) := IsAlgClosed.lift
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) (AlgebraicClosure (RatFunc ℚ_[p])) := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsAlgebraic (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have d : Algebra.trdeg (Qb p) (AlgebraicClosure (RatFunc ℚ_[p])) = 1 := by
    have e := trdeg_add_eq ℚ_[p] (Qb p) (A := AlgebraicClosure (RatFunc ℚ_[p]))
    rw [trdeg_eq_zero (R := ℚ_[p]), zero_add] at e
    rw [e, ← trdeg_add_eq ℚ_[p] (RatFunc ℚ_[p]), ← trdeg_add_eq ℚ_[p] (Polynomial ℚ_[p]) (A := RatFunc ℚ_[p]), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  exact fun C tp => thrice_punctured_line_infinite_image hp { Ω := AlgebraicClosure (RatFunc ℚ_[p]), dim := d, ζ := ζ, ep := hζ } _ C tp
theorem MY_holds : ProPGrothendieck.HyperbolicCurves.SurfaceFunctionFieldExample := by
  intro p hq hp H
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨Ω, _, _, t, _, tb⟩ := mvX ℚ_[p] 2
  have := tb.isAlgebraic_field
  set L := adjoin ℚ_[p] (Set.range t)
  have fg : L.FG := fg_adjoin_of_finite (Set.finite_range t)
  have e : MaximalProPKernel L {p} = NuS L .univ {p} := congrArg sInf (Set.ext fun U => ⟨fun u => ⟨u.1, u.2.1, u.2.2, fun _ _ n => (n trivial).elim⟩, fun u => ⟨u.1, u.2.1, u.2.2.1⟩⟩)
  obtain ⟨E, _, _, _, _, j, jc, js, jk⟩ := mvQ (N := (MaximalProPKernel L {p}).map (Ge L).subtype) (e ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel L _ _) ((isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (by
    rw [MaximalProPKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1))
  refine H p {p} ℚ_[p] Ω Ω E L L _ .refl j j hp rfl ⟨ℚ_[p], _, _, inferInstance, ℚ_[p], _, _, fg_top _ _, ⟨.id _⟩⟩ fg fg jc js jk jc
    (by rw [j.range_eq_top.2 js]; exact isOpen_univ) (fun s s' o x y q => ?_) rfl rfl ?_ rfl (It_padic_of_ne_two hp)
  · obtain ⟨γ, -, w⟩ := jk.le (j.eq_iff.1 o)
    exact q.trans (s'.symm_apply_eq.1 ((DFunLike.congr_fun w x.1).symm.trans (γ.2 ⟨x, mem_algebraicClosure_iff.1 x.2⟩))).symm
  · have d := trdeg_add_eq ℚ_[p] L (A := Ω)
    rw [trdeg_eq_zero (R := L), add_zero] at d
    rw [d, ← tb.cardinalMk_eq_trdeg]
    simp
end ProPGrothendieck.HyperbolicCurves

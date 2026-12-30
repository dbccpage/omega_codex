import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.NearbyPlaces

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField Filter Topology ProPGrothendieck.SurfaceActionLimitTower.A
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
section
variable {k F K Ω : Type} [Field k] [Field F] [NormedField K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω] (t : Ω) [Algebra.IsAlgebraic K⟮t⟯ Ω] {V : ValuationSubring Ω}
  [Algebra k K] [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k K Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic k K] [IsGalois F Ω] {H D : Subgroup (Ω ≃ₐ[F] Ω)}
theorem nr_fin (u : Ω) : (Set.range fun a : Ω ≃ₐ[F] Ω => a u).Finite := by
  refine ((minpoly F u).rootSet_finite Ω).subset ?_
  rintro _ ⟨a, rfl⟩
  exact (mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral u))).2 (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
include t k in
theorem nr_sep (h : IsPlaceTrivialOnConstants K V) (c : IsClosed (H : Set (Ω ≃ₐ[F] Ω))) (a : Ω ≃ₐ[F] Ω) (n : ∀ s ∈ H, ¬ PreservesValuationSubring₃ (a * s) V) :
    ∃ y, (∀ s ∈ H, s y = y) ∧ (∀ b : Ω ≃ₐ[F] Ω, b y ∈ V) ∧ V.valuation y = 1 ∧ V.valuation (a y) < 1 := by
  obtain ⟨u, u1, u2⟩ : ∃ u, (∀ s ∈ H, s u = u) ∧ ¬ (u ∈ V ↔ a u ∈ V) := by_contra fun o => by
    obtain ⟨s, m, e⟩ := rep_conj H c V (V.comap a.toRingEquiv.toRingHom) fun u f => by_contra fun g => o ⟨u, f, g⟩
    exact n s m e
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).exists_notMem_finite ((nr_fin (F := F) u).image fun w => vl (RingHom.id K) w V)
  have key : ∀ b : Ω ≃ₐ[F] Ω, b (u - j)⁻¹ ∈ V ∧ (vl (RingHom.id K) (b (u - j)⁻¹) V = 0 ↔ b u ∉ V) := fun b => by
    rw [map_inv₀, map_sub, map_natCast]
    by_cases m : b u ∈ V
    · have z : vl (RingHom.id K) (b u - j) V ≠ 0 := by
        rw [placeValue_sub₃ _ t h m (natCast_mem V j), ← map_natCast (algebraMap K Ω), placeValue_algebraMap₄ _ h, sub_ne_zero]
        exact fun o => hj ⟨_, ⟨b, rfl⟩, o⟩
      obtain ⟨i1, i2⟩ := placeValue_inv₃ _ t h (sub_mem m (natCast_mem V j)) z
      exact ⟨i1, iff_of_false (i2 ▸ inv_ne_zero z) (not_not.2 m)⟩
    · have z : b u - j ∉ V := fun o => m (by simpa using add_mem o (natCast_mem V j))
      have i := (V.mem_or_inv_mem _).resolve_left z
      refine ⟨i, iff_of_true ((placeValue_eq_zero_iff _ t h i).2 ?_) m⟩
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
      exact .inr z
  have fx : ∀ s ∈ H, s (u - j)⁻¹ = (u - j)⁻¹ := fun s m => by rw [map_inv₀, map_sub, map_natCast, u1 s m]
  generalize (u - j)⁻¹ = y at key fx
  have k1 : y ∈ V ∧ (vl (RingHom.id K) y V = 0 ↔ u ∉ V) := key 1
  obtain ⟨m, m1, m2⟩ : ∃ m : k[X], aeval (vl (RingHom.id K) (a y) V) m = 0 ∧ aeval (vl (RingHom.id K) y V) m ≠ 0 := by
    by_cases o : u ∈ V
    · exact ⟨X, by rw [aeval_X, (key a).2]; tauto, by rw [aeval_X, Ne, k1.2]; tauto⟩
    · refine ⟨_, minpoly.aeval k _, ?_⟩
      rw [k1.2.2 o, ← coeff_zero_eq_aeval_zero', _root_.map_ne_zero]
      exact minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral _) (by rw [Ne, (key a).2]; tauto)
  have e : ∀ b : Ω ≃ₐ[F] Ω, b (aeval y m) = aeval (b y) m := fun b => (aeval_algHom_apply (b.restrictScalars k) y m).symm
  have f : ∀ w ∈ V, aeval w m ∈ V ∧ (V.valuation (aeval w m) < 1 ↔ aeval (vl (RingHom.id K) w V) m = 0) := fun w o => by
    rw [← aeval_map_algebraMap K w]
    exact ⟨place_aeval_mem h o _, by rw [← placeValue_eq_zero_iff (RingHom.id K) t h (place_aeval_mem h o _), placeValue_aeval₂ _ t h o, Polynomial.map_id, eval_map_algebraMap]⟩
  exact ⟨aeval y m, fun s o => by rw [e, fx s o], fun b => e b ▸ (f _ (key b).1).1,
    le_antisymm ((V.valuation_le_one_iff _).2 (f _ k1.1).1) (not_lt.1 fun o => m2 ((f _ k1.1).2.1 o)), e a ▸ (f _ (key a).1).2.2 m1⟩
include t k in
theorem exists_fixed_unit_valuation_conj_lt_one (h : IsPlaceTrivialOnConstants K V) (c : IsOpen (H : Set (Ω ≃ₐ[F] Ω))) (l : H ≤ D) (d : ∀ a ∈ D, PreservesValuationSubring₃ a V → a ∈ H) :
    ∃ z, (∀ s ∈ H, s z = z) ∧ (∀ b : Ω ≃ₐ[F] Ω, b z ∈ V) ∧ V.valuation z = 1 ∧ ∀ a ∈ D, a ∉ H → V.valuation (a z) < 1 := by
  classical
  have := H.quotient_finite_of_isOpen c
  have := Fintype.ofFinite ((Ω ≃ₐ[F] Ω) ⧸ H)
  have : ∀ a : Ω ≃ₐ[F] Ω, ∃ y, (∀ s ∈ H, s y = y) ∧ (∀ b : Ω ≃ₐ[F] Ω, b y ∈ V) ∧ V.valuation y = 1 ∧ (a ∈ D → a ∉ H → V.valuation (a y) < 1) := fun a => by
    by_cases o : a ∈ D ∧ a ∉ H
    · obtain ⟨y, a1, a2, a3, a4⟩ := nr_sep (k := k) t h (H.isClosed_of_isOpen c) a fun s m r => o.2 ((mul_mem_cancel_right m).1 (d _ (mul_mem o.1 (l m)) r))
      exact ⟨y, a1, a2, a3, fun _ _ => a4⟩
    · exact ⟨1, fun s _ => map_one s, fun b => (map_one b).symm ▸ V.one_mem, map_one _, fun u v => (o ⟨u, v⟩).elim⟩
  choose y y1 y2 y3 y4 using this
  refine ⟨∏ q : (Ω ≃ₐ[F] Ω) ⧸ H, y q.out, fun s m => ?_, fun b => ?_, ?_, fun a m n => ?_⟩
  · rw [map_prod]; exact Finset.prod_congr rfl fun q _ => y1 _ s m
  · rw [map_prod]; exact prod_mem fun q _ => y2 _ b
  · rw [map_prod]; exact Finset.prod_eq_one fun q _ => y3 _
  · obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul H a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (a : (Ω ≃ₐ[F] Ω) ⧸ H)), map_mul, map_mul, map_prod a, e]
    refine (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (prod_mem fun q _ => y2 _ a))).trans_lt ?_
    have := y4 (a * s) (mul_mem m (l s.2)) fun o => n ((mul_mem_cancel_right s.2).1 o)
    rwa [AlgEquiv.mul_apply, y1 _ s s.2] at this
include k in
theorem nr_main [IsAlgClosed Ω] [IsUltrametricDist K] {x : K} (ht : Transcendental K t) (h : IsPlaceTrivialOnConstants K V) (lx : V.valuation (t - algebraMap K Ω x) < 1) (op : IsOpen (H : Set (Ω ≃ₐ[F] Ω))) (l : H ≤ D)
    (d : ∀ a ∈ D, PreservesValuationSubring₃ a V → a ∈ H) (χ : (Ω ≃ₐ[F] Ω) → K → K) (x1 : ∀ a c, a (algebraMap K Ω c) = algebraMap K Ω (χ a c)) (x2 : ∀ a c, ‖χ a c‖ = ‖c‖) (ft : ∀ a : Ω ≃ₐ[F] Ω, a t = t)
    (g : ∀ g : Ω ≃ₐ[K⟮t⟯] Ω, ∃ a ∈ D, ∀ y, g y = a y) :
    ∀ᶠ x' in 𝓝 x, (∀ a ∈ D, χ a x' = x') → ∃ W, IsPlaceTrivialOnConstants K W ∧ W.valuation (t - algebraMap K Ω x') < 1 ∧ ∀ a ∈ D, PreservesValuationSubring₃ a W → a ∈ H := by
  classical
  obtain ⟨z, z1, z2, z3, z4⟩ := exists_fixed_unit_valuation_conj_lt_one (k := k) t h op l d
  obtain ⟨c, hc⟩ := place_exists_residue (x := z) t h (z2 1)
  have c0 : 0 < ‖c‖ := norm_pos_iff.2 fun o => by rw [o, map_zero, sub_zero, z3] at hc; exact hc.false
  obtain ⟨O, hO⟩ : ∃ O : Finset Ω, ∀ w, w ∈ O ↔ ∃ a ∈ D, a z = w :=
    ⟨((nr_fin (F := F) z).subset (t := {w | ∃ a ∈ D, a z = w}) fun w ⟨a, _, e⟩ => ⟨a, e⟩).toFinset, fun w => Set.Finite.mem_toFinset _⟩
  have zO : z ∈ O := (hO z).2 ⟨1, one_mem D, rfl⟩
  have st : ∀ a ∈ D, ∀ w ∈ O, a w ∈ O := fun a m w o => by
    obtain ⟨b, n, rfl⟩ := (hO w).1 o
    exact (hO _).2 ⟨a * b, mul_mem m n, rfl⟩
  have sg : ∀ a : Ω ≃ₐ[K⟮t⟯] Ω, ∀ w ∈ O, a w ∈ O := fun a w o => by
    obtain ⟨b, n, e⟩ := g a
    exact e w ▸ st b n w o
  have le : ∀ w ∈ O, V.valuation w ≤ 1 := fun w o => by
    obtain ⟨b, -, rfl⟩ := (hO w).1 o
    exact (V.valuation_le_one_iff _).2 (z2 b)
  have lt : ∀ w ∈ O, w ≠ z → V.valuation w < 1 := fun w o n => by
    obtain ⟨b, m, rfl⟩ := (hO w).1 o
    exact z4 b m fun r => n (z1 b r)
  have gc : ∀ a : Ω ≃ₐ[K⟮t⟯] Ω, a (algebraMap K Ω c) = algebraMap K Ω c := fun a => algEquiv_apply_eq_of_mem_adjoin a (IntermediateField.algebraMap_mem _ c)
  have e1 := nr_small ht h lx (y := ∑ w ∈ O, w - algebraMap K Ω c) (fun a => by
    rw [map_sub, gc, map_sum, Finset.sum_bijective a a.bijective (g := fun w => w) (t := O) (fun w => ⟨sg a w, fun o => by simpa using sg a.symm _ o⟩) fun _ _ => rfl,
      ← Finset.add_sum_erase _ _ zO, add_sub_right_comm]
    exact V.valuation.map_add_lt hc (V.valuation.map_sum_lt one_ne_zero fun w o => lt w (Finset.mem_of_mem_erase o) (Finset.ne_of_mem_erase o))) c0
  have e2 := O.eventually_all.2 fun w o => nr_small ht h lx (y := w * (w - algebraMap K Ω c)) (fun a => by
    rw [map_mul, map_sub, gc, map_mul]
    obtain e | e := eq_or_ne (a w) z
    · rw [e, z3, one_mul]; exact hc
    · exact (mul_le_of_le_one_right' (V.valuation.map_sub_le (le _ (sg a w o)) ((V.valuation_le_one_iff _).2 (place_algebraMap_mem h c)))).trans_lt (lt _ (sg a w o) e)) c0
  have e3 := O.eventually_all.2 fun w o => (O.erase w).eventually_all.2 fun u r => nr_small ht h lx (y := w * u) (fun a => by
    have r1 := sg a u (Finset.mem_of_mem_erase r)
    rw [map_mul, map_mul]
    obtain e | e := eq_or_ne (a w) z
    · rw [e, z3, one_mul]; exact lt _ r1 fun f => Finset.ne_of_mem_erase r (a.injective (f.trans e.symm))
    · exact (mul_le_of_le_one_right' (le _ r1)).trans_lt (lt _ (sg a w o) e)) (mul_pos c0 c0)
  filter_upwards [e1, e2, e3] with x' f1 f2 f3 fx
  obtain ⟨W, w0, w1, w2⟩ := FinitelyGeneratedFields.exists_valuationSubring_valuation_sub_const_lt_one t ht x'
  have w := place_of_ne_top_of_isAlgClosed w0 w1
  have m : ∀ u ∈ O, u ∈ W := fun u o => by_contra fun n => by
    have := add_mem (mul_mem ((W.mem_or_inv_mem _).resolve_left n) (f2 u o W w w2).1) (w1 c)
    rw [inv_mul_cancel_left₀ (fun e : u = 0 => n (e ▸ W.zero_mem)), sub_add_cancel] at this
    exact n this
  obtain ⟨u, o, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨z, zO⟩ fun u => vl (RingHom.id K) u W
  replace f1 := (f1 W w w2).2
  rw [placeValue_sub₃ _ t w (sum_mem m) (w1 c), placeValue_sum₂ _ t w O m, placeValue_algebraMap₄ _ w, RingHom.id_apply] at f1
  replace b : ‖c‖ ≤ ‖vl (RingHom.id K) u W‖ := le_trans (by_contra fun n => by
    have := IsUltrametricDist.norm_add_le_max (-(∑ u ∈ O, vl (RingHom.id K) u W - c)) (∑ u ∈ O, vl (RingHom.id K) u W)
    rw [neg_sub, sub_add_cancel, norm_sub_rev] at this
    exact (max_lt f1 (not_le.1 n)).not_ge this) b
  obtain ⟨a, ad, rfl⟩ := (hO u).1 o
  obtain ⟨U, hU⟩ : ∃ U : ValuationSubring Ω, ∀ y, a y ∈ W ↔ y ∈ U := ⟨W.comap a.toRingEquiv.toRingHom, fun _ => Iff.rfl⟩
  have pu : IsPlaceTrivialOnConstants K U := place_of_ne_top_of_isAlgClosed (fun e => w0 (top_unique fun y _ => by simpa using (hU (a.symm y)).2 (e ▸ ValuationSubring.mem_top _))) fun c => (hU _).1 (x1 a c ▸ w1 _)
  refine ⟨U, pu, by rw [← nr_lt a hU, map_sub, ft, x1, fx a ad]; exact w2, fun s sd ks => by_contra fun n => ?_⟩
  obtain ⟨r, hr⟩ := place_exists_residue t pu ((hU z).1 (m _ o))
  have nv : ∀ a : Ω ≃ₐ[F] Ω, (∀ y, a y ∈ W ↔ y ∈ U) → ‖vl (RingHom.id K) (a z) W‖ = ‖r‖ := fun a e => by
    rw [← nr_lt a e, map_sub, x1] at hr
    rw [placeValue_eq_of_valuation_sub_lt_one₃ _ w hr, RingHom.id_apply, x2]
  have o' := st _ (mul_mem ad sd) z zO
  have := (f3 _ o ((a * s) z) (Finset.mem_erase.2 ⟨fun e => (z4 s sd n).ne ((congrArg V.valuation (a.injective e)).trans z3), o'⟩) W w w2).2
  rw [nv a hU] at b
  rw [placeValue_mul₅ _ t w (m _ o) (m _ o'), norm_mul, nv a hU, nv (a * s) fun y => (hU (s y)).trans (ks y)] at this
  exact this.not_ge (mul_self_le_mul_self c0.le b)
end
theorem nr_holds : NearbyPointSections := by
  rintro p _ k _ _ _ S e ι q - - ⟨qc, i2, i1, i3, -, -⟩ G - go x V H - ⟨pl, lx⟩ ho d
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let _ : Algebra k (Qb p) := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] k (Qb p) := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  have : Algebra.IsAlgebraic k (Qb p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) k
  let _ : Algebra (Qb p) (RatFuncAlgebraicClosure₃ k) := ι.toAlgebra
  have : IsScalarTower k (Qb p) (RatFuncAlgebraicClosure₃ k) := IsScalarTower.of_algebraMap_eq fun c => (i1 c).symm
  have ht : Transcendental k (tt k) := (transcendental_algebraMap_iff (algebraMap (RatFunc k) (RatFuncAlgebraicClosure₃ k)).injective).2 RatFunc.transcendental_X
  have a1 : ∀ y : RatFunc k, algebraMap _ (RatFuncAlgebraicClosure₃ k) y ∈ k⟮tt k⟯ := fun y => by
    have := adjoin_map k {(RatFunc.X : RatFunc k)} (IsScalarTower.toAlgHom k (RatFunc k) (RatFuncAlgebraicClosure₃ k))
    rw [RatFunc.adjoin_X, Set.image_singleton] at this
    exact this.le ⟨y, trivial, rfl⟩
  have a2 : ∀ y ∈ k⟮tt k⟯, y ∈ (Qb p)⟮tt k⟯ := fun y o => (adjoin_le_iff (T := (Qb p)⟮tt k⟯.restrictScalars k)).2 (subset_adjoin (Qb p) _) o
  have : Algebra.IsAlgebraic k⟮tt k⟯ (RatFuncAlgebraicClosure₃ k) := ⟨fun y => ((Algebra.IsIntegral.isIntegral (R := RatFunc k) y).map_of_comp_eq ((algebraMap _ (RatFuncAlgebraicClosure₃ k)).codRestrict k⟮tt k⟯ a1) (RingHom.id _) rfl).isAlgebraic⟩
  have : Algebra.IsAlgebraic (Qb p)⟮tt k⟯ (RatFuncAlgebraicClosure₃ k) := ⟨fun y => ((Algebra.IsIntegral.isIntegral (R := RatFunc k) y).map_of_comp_eq
    ((algebraMap _ (RatFuncAlgebraicClosure₃ k)).codRestrict (Qb p)⟮tt k⟯ fun y => a2 _ (a1 y)) (RingHom.id _) rfl).isAlgebraic⟩
  have := isGalois_adjoin_simple_of_isAlgClosed (k := k) (tt k)
  have := nr_main (k := k) (K := Qb p) (H := H ⊓ G.comap (q.comp (mq p _))) (D := G.comap (q.comp (mq p _))) (tt k) (ht.extendScalars _) (place_of_ne_top_of_isAlgClosed pl.1 fun c => pl.2 _ ((i2 _).1 ⟨c, rfl⟩)) lx
    (ho.inter (go.preimage (qc.comp QuotientGroup.continuous_mk))) inf_le_right (fun a m r => ⟨d a r m, m⟩) (fun a c => q (mq p _ a) c) (fun a c => (i3 a c).symm)
    (fun a c => (spectralNorm_eq_of_equiv _ c).symm) (fun a => algEquiv_apply_eq_of_mem_adjoin a (mem_adjoin_simple_self k _)) fun g => by
      let a : Au k := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun y => algEquiv_apply_eq_of_mem_adjoin g (a2 _ y.2)
      have : q (mq p _ a) = 1 := AlgEquiv.ext fun z => ι.injective ((i3 a z).trans (algEquiv_apply_eq_of_mem_adjoin g (IntermediateField.algebraMap_mem _ z)))
      exact ⟨a, show q (mq p _ a) ∈ G from this ▸ one_mem G, fun _ => rfl⟩
  filter_upwards [this] with x' f fx
  obtain ⟨W, w1, w2, w3⟩ := f fun a m => fx _ m
  exact ⟨W, ⟨⟨w1.1, fun y o => w1.2 y (o.tower_top _)⟩, w2⟩, fun a r m => (w3 a m r).1⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients

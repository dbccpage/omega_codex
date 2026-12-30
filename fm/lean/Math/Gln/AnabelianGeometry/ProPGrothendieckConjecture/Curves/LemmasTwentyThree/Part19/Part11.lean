import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part56

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T Topology Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem disc_statement_of_uniformInertiaBound (lu : K.SmoothLayersFormModPower) (ri : PassageToBoundary) (ru : UniformInertiaBound) (dm : RootsOnDisc) : DL := by
  intro p hp Y T v D ζ U x na cv z sm W dk iv B C x' eU on co τ s m cs ⟨h, _, nm⟩ ur ld m1 dx mo
  obtain ⟨δ, d1, R⟩ := ru p Y T v D ζ U x na cv z sm W dk iv B C x' eU on co
  obtain rfl : U = ⊤ := OpenSubgroup.toSubgroup_injective eU
  have L := (lu p Y T v D ζ ⊤ x na cv z sm).2.2.2
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  have := Fintype.ofFinite (Y.Q ⧸ B.toSubgroup)
  have tv : IsTransversal₂ B.toSubgroup ⊤ fun q : Y.Q ⧸ B.toSubgroup => q.out := ⟨fun _ => trivial, fun b _ => ⟨b, QuotientGroup.eq.1 (QuotientGroup.out_eq' _), fun q o => q.out_eq'.symm.trans (QuotientGroup.eq.2 o)⟩⟩
  have sm' : ∀ d (c : Qb p) a, T.af d (c • a) = c • T.af d a := fun d c a => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, T.lin.1]
  have km : ∀ k y, Km T ζ s k y → Km T ζ (nT h s) k (ruN T B y) := fun k y o => ⟨Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero _).2 o.1, fun d => by
    obtain ⟨π, c, i, e⟩ := exists_injective_mul_eq_of_Tv tv d
    rw [transferNorm_eq_prod_of_isTransversal h tv s d e, show ζ k ^ (∏ i, s (c i)).toAdd.appr k = _ from map_prod (g2c (z k).1.1) _ _, ruN, ← Finset.prod_smul, map_prod, ← (Finite.injective_iff_bijective.1 i).prod_comp]
    exact Finset.prod_congr rfl fun q _ => by rw [← RingAut.mul_apply, ← map_mul, e, map_mul, RingAut.mul_apply, o.2, sm']; rfl⟩
  have ex := fun k => U.exists_km_of_continuous_openSubgroup (T := T) z B s cs k
  have ct : Continuous (nT h s) := continuous_of_continuousAt_one _ (Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨k, l⟩ := PadicInt.exists_pow_neg_lt p e
    obtain ⟨y, o⟩ := ex k
    refine mem_of_superset (((T.lin.2 (ruN T B y)).preimage continuous_subtype_val).mem_nhds (by simp)) fun d q => lt_of_le_of_lt ?_ l
    have := PadicInt.appr_spec k (nT h s d).toAdd
    rw [Nat.eq_zero_of_dvd_of_lt ((z k).1.dvd_of_pow_eq_one _ (smul_left_injective _ (km k y o).1 ((((km k y o).2 d).symm.trans q).trans (one_smul _ _).symm))) (PadicInt.appr_lt _ _), ← PadicInt.norm_le_pow_iff_mem_span_pow, Nat.cast_zero] at this
    rw [map_one]; exact (dist_eq_norm (nT h s d).toAdd 0).trans_le this)
  have vp : v (p ^ 1 * D x) < 1 := by rw [map_mul, dx, mul_one, pow_one]; exact abv_prime_lt_one₂ cv
  obtain ⟨-, κ, k1, H⟩ := dm p Y T v D ζ ⊤ x na cv z sm W dk iv (nT h s) m dx (fun V sz d _ kv => by
    have := B.toSubgroup.finiteIndex_of_finite_quotient
    have n0 := (B.toSubgroup.finiteIndex_normalCore).1
    have mb : ∀ t, t⁻¹ * d ^ B.toSubgroup.normalCore.index * t ∈ B.toSubgroup := fun t => B.toSubgroup.normalCore_le (Subgroup.Normal.conj_mem' inferInstance _ (Subgroup.pow_index_mem _ d) t)
    generalize B.toSubgroup.normalCore.index = n at n0 mb
    have kn : ∀ a, T.af (d ^ n) a ∈ V ↔ a ∈ V := n.rec (by simp) fun n i a => by rw [pow_succ, map_mul, RingAut.mul_apply, i, kv]
    refine ⟨⟨d, trivial⟩, (pow_eq_one_iff_left n0).1 ((map_pow _ _ n).symm.trans ((transferNorm_eq_prod_of_isTransversal h tv s _ (π := id) (c := fun q => ⟨_, mb q.out⟩) fun q => by simp [mul_assoc]).trans (Finset.prod_eq_one fun q _ => ?_))), rfl⟩
    refine (Subgroup.mem_map_iff_mem B.toSubgroup.subtype_injective).1 (ur (V.comap (T.af q.out).toRingHom) ⟨⟨fun z => sz.1.1 (top_unique ((T.af q.out).surjective.forall.2 fun a _ => z.ge (trivial : a ∈ ⊤))), fun a l => sz.1.2 _ (l.algHom ⟨(T.af q.out).toRingHom, T.lin.1 _⟩)⟩,
      fun a o => (sz.2 a o).imp fun c t => ⟨?_, t.2⟩⟩ _ (mb _) fun a => ?_)
    · rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at t ⊢
      exact t.1.imp_right fun n u => n (by rw [← (tower_mem_fixedField_top_iff T _).1 (inv_mem (sub_mem ((dk.2.2.1 a).1 o).1 (_root_.algebraMap_mem _ c))) q.out]; exact u)
    · show T.af _ (T.af (q.out⁻¹ * d ^ n * q.out) a) ∈ V ↔ T.af _ a ∈ V
      rw [← RingAut.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, RingAut.mul_apply, kn]) (by
    obtain ⟨⟨y, o⟩, a⟩ := L τ 1 ld.1
    obtain ⟨M, b, c⟩ := ((a 1 y o vp).2.and ld.2).exists
    obtain ⟨y', o'⟩ := (L τ M ld.1).1
    have := (L _ 1 ct).2 1 y ⟨o.1, fun d => by
      obtain ⟨t, e⟩ := nm d
      rw [o.2, show (nT h s d).toAdd = _ from eq_add_of_sub_eq e, show ζ 1 ^ (p * t + (τ d).toAdd).appr 1 = g2c (z 1).1.1 (ofAdd t ^ p * τ d) by rw [← nsmul_eq_mul]; rfl, map_mul, map_pow, show g2c (z 1).1.1 (ofAdd t) ^ p = 1 from (pow_right_comm _ _ _).trans (by rw [show ζ 1 ^ p = 1 by simpa using (z 1).1.1, one_pow]), one_mul]; rfl⟩ vp
    exact ⟨ct, this.2.mono fun n q y k => et_tr na (q y k) (et_tr na ((v.map_sub _ _).trans_lt (b y' o')) (c y' o'))⟩) m1 mo
  have Q0 := pow_ne_zero C hp.1.ne_zero
  obtain ⟨κ', rfl⟩ := IsAlgClosed.exists_pow_nat_eq κ (Nat.pos_of_ne_zero Q0)
  have k2 : ‖κ'‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Q0).1 (norm_pow κ' _ ▸ k1)
  obtain ⟨ε, e1, e2⟩ := ((eventually_rimFilter_abv_le_mul ((ri p Y T v D ζ ⊤ x na cv z sm W dk iv).1 _).1 co.2.2).and self_mem_nhdsWithin).exists
  refine ⟨κ', k2, Ri_iff_eventually_rimFilter.2 ?_⟩
  filter_upwards [Ri_iff_eventually_rimFilter.1 R, e1, eventually_rimFilter_exists_circle, tendsto_rimFilter_nhdsLT_one (Ioo_mem_nhdsLT (max_lt d1 (abv_prime_lt_one₂ cv)))] with w r a ⟨ϖ, w0, w1, ck⟩ b k
  have n := ck.1
  have wc : ∀ (c : Qb p) a, w (c • a) = ‖c‖ * w a := fun c a => by rw [Algebra.smul_def, map_mul, (ck.2.1 c).1]
  have wp : w p < w x := by rw [← map_natCast (algebraMap (Qb p) T.KK), (ck.2.1 _).1, ← cv, map_natCast]; exact (le_max_right _ _).trans_lt b.1
  have d0 : 0 ≤ δ := by simpa using r.1 1 (one_mem _) 1
  replace a : HasSameLeadingTerm₂ w (x' ^ p ^ C) x := a.trans_lt (mul_lt_of_lt_one_left ((w.nonneg _).trans_lt wp) e2)
  have pw : ∀ {a b} (i : ℕ), RelativeErrorBound w δ a b → RelativeErrorBound w δ (a ^ i) (b ^ i) := fun i o => i.rec (by simpa using RelativeErrorBound.rf d0 1) fun i q => by rw [pow_succ, pow_succ]; exact q.mul n d1 o
  have rt : ∀ a, w (a ^ p ^ C) ≤ 1 → w a ≤ 1 := fun a o => (pow_le_one_iff_of_nonneg (w.nonneg _) Q0).1 (by rwa [← map_pow])
  obtain ⟨y, o⟩ := ex k
  obtain ⟨y₀, o₀, u⟩ := H k
  replace u := (u _ w (norm_pos_iff.2 w0) w1 ck).trans_eq (val_eq_norm_of_Ck ck).symm
  obtain ⟨g, mg, ng⟩ := r.2 (ruN T B y / y₀) ((tower_mem_fixedField_top_iff T _).2 fun d => by rw [map_div₀, (km k y o).2 ⟨d, trivial⟩, o₀.2 ⟨d, trivial⟩, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ ((z k).1.ne_zero (NeZero.ne _))))])
  have g0 : g ≠ 0 := ne_zero_pow Q0 (w.ne_zero_iff.1 ((RelativeErrorBound.eq n d1 ng).trans_ne (w.ne_zero (div_ne_zero (km k y o).1 o₀.1))))
  have N := ((norm_near_pow_index (T := T) (B := B) n d0 d1 (r.1 (y ^ p ^ k) ((tower_mem_fixedField_iff T _ _).2 fun d q => by rw [map_pow, o.2 ⟨d, q⟩, smul_pow, pow_right_comm, (z k).1.1, one_pow, one_smul]))).sy n d1).mul n d1 ((pw (p ^ k) ng).inv n d1)
  rw [co.1, show ruN T B (y ^ p ^ k) = ruN T B y ^ p ^ k by simp only [ruN, map_pow, Finset.prod_pow], pow_right_comm g, ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow, ← div_pow, div_div_cancel₀ (km k y o).1] at N
  refine ⟨y / g, ⟨div_ne_zero o.1 g0, fun d => by rw [map_div₀, o.2, (tower_mem_fixedField_iff T _ _).1 mg d d.2, smul_div_assoc]⟩, lt_of_pow_lt_pow_left₀ (p ^ C) (w.nonneg _) ?_⟩
  have x1 : w (κ' • x') ≤ w 1 := by rw [wc, k2, one_mul, map_one]; exact rt _ ((a.eq n).trans_le b.2.le)
  have y1 : w (y₀ ^ p ^ k) ≤ 1 := by simpa using abv_add_le_of_le_of_le n (abv_add_le_of_le_of_le n (u.trans b.2).le ((wc (κ' ^ p ^ C) x).trans_le (by rw [k1, one_mul]; exact b.2.le))) w.map_one.le
  have u1 := abv_add_le_of_le_of_le n le_rfl x1
  generalize (y / g) ^ p ^ k = G at N
  have f1 := abv_add_pow_prime_pow_sub_le₂ n hp.1 one_ne_zero le_rfl x1 C
  have f2 := abv_add_pow_prime_pow_sub_le₂ n hp.1 one_ne_zero ((s0_sub n G _).trans (max_le ((rt G ((N.eq n d1).trans_le y1)).trans_eq w.map_one.symm) u1)) u1 C
  simp only [map_one, one_pow, mul_one] at f1 f2
  rw [← map_pow, ← map_pow, a.eq n, sub_sub]
  have f3 : w (κ' ^ p ^ C • (x' ^ p ^ C - x)) < w x := by rwa [wc, k1, one_mul]
  refine lt_of_eq_of_lt (congrArg w ?_) (K.absoluteValue_sub_lt_of_lt₂ n (K.absoluteValue_sub_lt_of_lt₂ n (K.absoluteValue_sub_lt_of_lt₂ n (et_alt n (N.trans_lt ((mul_le_of_le_one_right d0 y1).trans_lt ((le_max_left _ _).trans_lt b.1))) u) (f1.trans_lt wp)) (f2.trans_lt wp)) f3)
  rw [sub_add_cancel, smul_pow, smul_sub]; ring
end ProPGrothendieck.CurveTowers.W

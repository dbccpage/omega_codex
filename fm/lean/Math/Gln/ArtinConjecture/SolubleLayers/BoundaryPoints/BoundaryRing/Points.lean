import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P IsUltrametricDist IsLocalRing Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {C T : Type} [NormedField C]

theorem norm_root_le [IsUltrametricDist C] {Q : C[X]} (hQ : Q.Monic) {r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ i < Q.natDegree, ‖Q.coeff i‖ ≤ r ^ (Q.natDegree - i)) {z : C} (hz : Q.eval z = 0) : ‖z‖ ≤ r := by
  refine not_lt.1 fun hr => ?_
  have z0 := r0.trans_lt hr
  rw [eval_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul] at hz
  have : ‖∑ i ∈ .range Q.natDegree, Q.coeff i * z ^ i‖ < ‖z‖ ^ Q.natDegree :=
    Finset.sum_induction _ (‖·‖ < ‖z‖ ^ Q.natDegree) (fun a b ha hb => (norm_add_le_max a b).trans_lt (max_lt ha hb))
      (by rw [norm_zero]; positivity) fun i hi => by
        have hi := Finset.mem_range.1 hi
        rw [norm_mul, norm_pow, ← pow_sub_mul_pow _ hi.le]
        exact mul_lt_mul_of_pos_right ((h i hi).trans_lt (pow_lt_pow_left₀ hr r0 (by omega))) (by positivity)
  simp [eq_neg_of_add_eq_zero_left hz] at this

variable [NormedAlgebra (PadicAlgCl p) C]

variable (p C) in
theorem norm_p_lt' : ‖(p : C)‖ < 1 := by
  rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap']; exact Disc.norm_p_lt

variable (B : Boundary p C)

theorem norm_le_of_integral {c : C} (h : B.j.IsIntegralElem c) : ‖c‖ ≤ 1 :=
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  let ⟨_, h1, h2⟩ := h; norm_root_le (h1.map B.j) zero_le_one (by simp [B.norm_j]) (by rwa [eval_map])

theorem integral_of_mem {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {c : C}
    (h : c ∈ Subring.closure (Set.range B.j ∪ s)) : B.j.IsIntegralElem c :=
  let _ := B.j.toAlgebra
  (Subring.closure_le (t := (integralClosure (WittVector p B.k) C).toSubring)).2
    (Set.union_subset (Set.range_subset_iff.2 fun _ => B.j.isIntegralElem_map) hs) h

theorem p_dvd_iff {k : Type} [CommRing k] [CharP k p] [PerfectRing k p] (w : WittVector p k) :
    (p : WittVector p k) ∣ w ↔ WittVector.constantCoeff w = 0 :=
  Ideal.mem_span_singleton.symm.trans (WittVector.mem_span_p_iff_coeff_zero_eq_zero w)

theorem exists_residue {c : C} (hc : ‖c‖ ≤ 1) : ∃ w, ‖c - B.j w‖ < 1 := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  obtain ⟨d, ⟨P, P0, hP⟩, hd⟩ := B.dense.exists_dist_lt c one_pos
  suffices ∃ w, dist d (B.j w) < 1 from this.imp fun w h => dist_eq_norm c _ ▸ (_root_.dist_triangle_max _ d _).trans_lt (max_lt hd h)
  have d1 : ‖d‖ ≤ 1 := by simpa using (_root_.dist_triangle_max d c 0).trans (max_le (dist_comm c d ▸ hd.le) (by simpa))
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ B.j.rangeRestrict_surjective P
  have hP : P.eval₂ B.j d = 0 := by rwa [aeval_def, eval₂_map] at hP
  have dv (Q : (WittVector p B.k)[X]) : Polynomial.C (p : WittVector p B.k) ∣ Q ↔ Q.map WittVector.constantCoeff = 0 := by
    simp only [C_dvd_iff_dvd_coeff, p_dvd_iff, Polynomial.ext_iff, coeff_map, coeff_zero]
  obtain ⟨n, Q, Q0, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := P) (by rintro rfl; simp at P0)
    (isUnit_C.not.2 (WittVector.irreducible p (k := B.k)).1)
  have hQ : Q.eval₂ B.j d = 0 := by simpa [eval₂_pow, hp.out.ne_zero] using hP
  rw [dv] at Q0
  generalize hq : Q.map WittVector.constantCoeff = q at Q0
  obtain ⟨R, hR⟩ := (dv ((q.roots.map fun a => X - Polynomial.C (WittVector.teichmuller p a)).prod -
      Polynomial.C (WittVector.teichmuller p q.leadingCoeff⁻¹) * Q)).2 (by
    have := congrArg (Polynomial.C q.leadingCoeff⁻¹ * ·) (IsAlgClosed.splits q).eq_prod_roots
    simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 Q0)] at this
    simp [Polynomial.map_multiset_prod, hq, this])
  have hR := congrArg (eval₂ B.j d) hR
  simp [hQ, eval₂_multiset_prod] at hR
  have R1 : ‖R.eval₂ B.j d‖ ≤ 1 := by
    rw [eval₂_eq_sum_range]
    exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
      (norm_mul_le_of_le (B.norm_j _) ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) d1))).trans (by simp)
  by_contra! H
  have : 1 ≤ ‖p * R.eval₂ B.j d‖ := hR ▸ Multiset.prod_induction (1 ≤ ‖·‖) _
    (fun a b ha hb => by rw [norm_mul]; nlinarith) (by simp) (Multiset.forall_mem_map_iff.2 fun _ _ => dist_eq_norm d _ ▸ H _)
  linarith [norm_mul_le_of_le (le_refl ‖(p : C)‖) R1, norm_p_lt' p C]

variable [CommRing T] {B} (O : Over T B)

theorem Over.integral (w : O.W) : B.j.IsIntegralElem (w : C) := let ⟨_, h, e⟩ := O.gen; integral_of_mem B h (e.le w.2)

theorem Over.norm_le (w : O.W) : ‖O.W.subtype w‖ ≤ 1 := norm_le_of_integral B (O.integral w)

theorem Over.j_mem (w) : B.j w ∈ O.W := let ⟨_, _, e⟩ := O.gen; e.ge (Subring.subset_closure (.inl ⟨w, rfl⟩))

instance : IsLocalHom (O.str.comp MvPowerSeries.C) :=
  have := O.finite.to_isIntegral.isLocalHom O.injective
  ⟨fun _ h => by simpa using (IsUnit.of_map O.str _ h).map MvPowerSeries.constantCoeff⟩

variable [CA.IsCNL T]

theorem Over.p_mem_W : (p : O.W) ∈ maximalIdeal O.W := fun h => by
  obtain ⟨w, hw⟩ := h.exists_right_inv
  have := norm_mul_le_of_le (le_refl ‖O.W.subtype p‖) (O.norm_le w)
  rw [← map_mul, hw, map_one, norm_one, mul_one, map_natCast] at this
  exact (norm_p_lt' p C).not_ge this

include O in
theorem Over.p_mem : (p : T) ∈ maximalIdeal T := by
  simpa only [map_natCast] using map_nonunit (O.str.comp MvPowerSeries.C) _ O.p_mem_W

variable {O} (x : O.Pt)

theorem Over.Pt.le_radical : maximalIdeal T ≤ (RingHom.ker x.hom ⊔ .span {(p : T)}).radical := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun Q ⟨h, hQ⟩ => ?_
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at h
  have hX : RingHom.ker MvPowerSeries.constantCoeff ≤ Q.comap O.str := by
    rw [CA.ker_constantCoeff, Ideal.span_le, Set.range_subset_iff]
    intro s
    obtain ⟨n, hn⟩ := x.root s
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out 1 (O.str (.X s)) n
    refine hQ.mem_of_pow_mem (p ^ n) ?_
    convert sub_mem (h.1 (x := (1 + O.str (.X s)) ^ p ^ n - 1) (by simp [hn])) (Q.mul_mem_right (O.str (.X s) * r) h.2) using 1
    rw [hr]; ring
  have hW := eq_maximalIdeal ((hQ.comap (O.str.comp MvPowerSeries.C)).isMaximal
    ((Submodule.ne_bot_iff _).2 ⟨p, by simpa using h.2, by simp [hp.out.ne_zero]⟩))
  have : maximalIdeal _ = Q.comap O.str := (maximalIdeal.isMaximal _).eq_of_le Ideal.IsPrime.ne_top' fun a ha => by
    have h1 : .C a.constantCoeff ∈ Q.comap O.str := hW.ge (MvPowerSeries.isUnit_iff_constantCoeff.not.1 ha)
    simpa using add_mem (hX (x := a - .C a.constantCoeff) (by simp)) h1
  exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' O.str O.finite.to_isIntegral Q
    (this ▸ inferInstance))).ge

theorem Over.Pt.exists_gen : ∃ s : Finset C, (∀ c ∈ s, B.j.IsIntegralElem c) ∧ ∀ a, x a ∈ Subring.closure (Set.range B.j ∪ s) := by
  classical
  obtain ⟨D, _, q, i, hq, hi, e⟩ : ∃ (D : Type) (_ : CommRing D) (q : T →+* D) (i : D →+* C), Function.Surjective q ∧
    Function.Injective i ∧ ∀ a, x a = i (q a) := ⟨_, _, _, x.hom.range.subtype, x.hom.rangeRestrict_surjective, Subtype.val_injective, fun _ => rfl⟩
  have := i.domain_nontrivial
  have : IsLocalRing D := .of_surjective' q hq
  have := isNoetherianRing_of_surjective T D q hq
  have := hq.isLocalHom
  let f := q.comp (O.str.comp MvPowerSeries.C)
  have fin : f.Finite := by
    refine CA.finite_of_radical (maximalIdeal _) f (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2
      (Ideal.map_le_iff_le_comap.2 (map_nonunit f))) (hq.forall.2 fun a ha => ?_)) ((residue_surjective.comp hq).forall.2 fun a => ?_)
    · rw [← Ideal.mem_comap, Ideal.comap_radical]
      refine Ideal.radical_mono (sup_le (fun b hb => ?_) ?_) (x.le_radical fun h => ha (h.map q))
      · simp [(map_eq_zero_iff i hi).1 ((e b).symm.trans hb)]
      · simpa using Ideal.mem_map_of_mem f O.p_mem_W
    · obtain ⟨w, hw⟩ := O.residue a
      exact ⟨w, (Ideal.Quotient.eq.2 (map_sub q _ _ ▸ map_nonunit q _ hw)).symm⟩
  have hf : i.comp f = O.W.subtype := RingHom.ext fun w => (e _).symm.trans (x.lin w)
  have int : (B.j.codRestrict O.W O.j_mem).IsIntegral := fun w => .of_map (g := O.W.subtype) Subtype.val_injective (O.integral w)
  let _ := f.toAlgebra
  have ⟨⟨t, ht⟩⟩ := fin
  obtain ⟨s, hs, es⟩ := O.gen
  refine ⟨s ∪ t.image i, Finset.forall_mem_union.2 ⟨hs, Finset.forall_mem_image.2 fun d _ => ?_⟩, fun a => ?_⟩
  · have := (RingHom.IsIntegral.trans _ _ int fin.to_isIntegral d).map i
    rwa [← RingHom.comp_assoc, hf] at this
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (ht.ge (Submodule.mem_top (x := q a)))
  rw [e, ← hc, map_sum]
  refine sum_mem fun d hd => ?_
  rw [Algebra.smul_def, map_mul, show i (algebraMap _ D (c d)) = c d from RingHom.congr_fun hf _]
  exact mul_mem (Subring.closure_mono (Set.union_subset_union_right _ (by simp)) (es.le (c d).2))
    (Subring.subset_closure (.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))))

theorem Over.Pt.integral (a : T) : B.j.IsIntegralElem (x a) := let ⟨_, h, k⟩ := x.exists_gen; integral_of_mem B h (k a)

theorem Over.Pt.norm_le (a : T) : ‖x a‖ ≤ 1 := norm_le_of_integral B (x.integral a)

theorem Over.Pt.cont {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, ∀ a ∈ maximalIdeal T ^ n, ‖x a‖ ≤ r := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (norm_p_lt' p C)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := .span {(p : T) ^ k} ⊔ RingHom.ker x.hom)
    (x.le_radical.trans (Ideal.radical_le_radical_iff.2 (sup_le (le_sup_right.trans Ideal.le_radical)
      ((Ideal.span_singleton_le_iff_mem _).2 ⟨k, Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)⟩)))) (IsNoetherian.noetherian _)
  refine ⟨n, fun a ha => ?_⟩
  obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 (hn ha)
  simpa [RingHom.mem_ker.1 hb] using mul_le_mul (x.norm_le c) hk.le (by positivity) zero_le_one

theorem Over.Pt.eventually {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, ∀ a ∈ maximalIdeal T ^ n, ‖x a‖ ≤ r :=
  let ⟨n, h⟩ := x.cont hr; (eventually_ge_atTop n).mono fun _ le a ha => h a (Ideal.pow_le_pow_right le ha)

end ArtinSoluble.D.BoundaryPointRing

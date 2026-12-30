import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.FiniteFibrePoints
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open GenericPurity FibrationGenerators InducedMatrices RigD PtsA
theorem finite_pushforward_holds : PushforwardRelDimZero := by
  intro ka kb _ _ _ l _ A _ _ _ B _ _ _ _ _ b R hb hA hB hi _ hu
  have := hb.1
  have := hB.2.1
  obtain ⟨a, r, hN, r1, r2, r3, k⟩ := Push0B.core hb hB.1 hi
  have := r.range.quotient_finite_of_isOpen r3
  have := Fintype.ofFinite (FractionFieldGaloisGroup A ⧸ r.range)
  obtain ⟨q, h⟩ : ∃ q : FractionFieldGaloisGroup A ⧸ r.range → FractionFieldGaloisGroup A, IsLeftTransversal r.range q := ⟨Quotient.out, fun x => by
    simp only [← QuotientGroup.eq, QuotientGroup.out_eq']; exact existsUnique_eq⟩
  obtain ⟨R', f, f1, f2, f3, f4⟩ := Push0A.ind r r1 r2 r3 R q h
  have hu' : R'.Unr kb ka a := fun u u0 g hg => M_one.2 (f4 g fun x => by
    obtain ⟨ph, p1, p2⟩ := Frb_iff_exists_ringHom.1 hg
    obtain ⟨Z, z1, -, z3, z4⟩ := k u ph u0 p1
    obtain ⟨w, hw⟩ := (z3 x (g * x)).1 (AlgHom.ext fun y => by simp [(z4 g 0 p2 x).1])
    rw [← mul_assoc] at hw
    exact ⟨w, hw, M_one.1 (hu _ (z1 x) w ((z4 g 0 p2 x).2 w hw))⟩)
  have key : ∀ u : A →ₐ[ka] kb, u a ≠ 0 → ∃ T : Finset (B →ₐ[ka] kb), (∀ z ∈ T, z b ≠ 0) ∧ (∀ z, z ∈ T ↔ ∀ x, z (algebraMap A B x) = u x) ∧
      ∀ n, Rat n u → R'.tr n u = ∑ z ∈ T with Rat n z, R.tr n z := fun u u0 => by
    obtain ⟨ph, p1⟩ := RigE.exists_absoluteIntegralClosure_extension hb u
    obtain ⟨Z, z1, z2, z3, z4⟩ := k u ph u0 p1
    refine ⟨Finset.univ.image (fun i => Z (q i)), by simp [z1], fun z => Iff.trans ?_ (z2 z).symm, fun n hn => ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ => (h x).exists.imp fun i hi => ((z3 _ _).2 hi).trans e⟩
    obtain ⟨g, p2⟩ := exF hN ⟨u0, hn⟩ ph p1
    rw [tr_eq pts_holds hb hN hu' u0 (Frb_iff_exists_ringHom.2 ⟨ph, p1, p2⟩), f3, Finset.sum_filter,
      Finset.sum_image fun i _ j _ e => (h (q j)).unique ((z3 _ _).1 e) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (q i)⁻¹ * g⁻¹ * q i = ((q i)⁻¹ * g * q i)⁻¹ := by group
    rw [e]
    split_ifs with hr
    · obtain ⟨w, hw⟩ := (z3 (q i) (g * q i)).1 (AlgHom.ext fun y => (((z4 g n p2 _).1 y).trans (hr y)).symm)
      rw [← mul_assoc] at hw
      rw [← hw, ← map_inv, f1]
      exact (tr_eq pts_holds hb hB hu (z1 _) ((z4 g n p2 _).2 w hw)).symm
    · refine f2 _ fun H => hr ?_
      obtain ⟨w, hw⟩ := inv_mem_iff.1 H
      exact rat_of_frb ((z4 g n p2 _).2 w hw)
  refine ⟨a, R', hN, hu', fun io w hp n hn u u0 x hx => ?_, fun n _ u ⟨u0, hn⟩ => ?_⟩
  · have hr : Rat n u := by
      unfold LadicGaloisSystem.ev at hx
      split_ifs at hx with e
      exacts [rat_of_frb e.choose_spec, by simp at hx]
    obtain ⟨T, t1, -, t3⟩ := key u u0
    choose N n1 n2 using rat_ex (A := B) hb
    obtain ⟨K, hK⟩ : ∃ K, K = ∏ z ∈ T, N z := ⟨_, rfl⟩
    have K0 : 0 < K := hK ▸ Finset.prod_pos fun z _ => n1 z
    have t4 : ∀ z ∈ T, z ∈ RationalPointsOfBasicOpen ka kb b (n * K) := fun z hz => by
      obtain ⟨c, hc⟩ := (hK ▸ Finset.dvd_prod_of_mem N hz : N z ∣ K).mul_left n
      exact hc ▸ mem_PQ_mul ⟨t1 z hz, n2 z⟩ c
    have u1 := mem_PQ_mul (a := a) ⟨u0, hr⟩ K
    have : R'.ev (n * K) u = ∑ z ∈ T, R.ev (n * K) z := ps_inj (ev_ne _ _ _) (by simp [ev_ne]) 0 fun m _ => by
      rw [← tr_pow pts_holds hb hN hu' u1, t3 _ (mem_PQ_mul u1 m).2, Finset.filter_true_of_mem fun z hz => (mem_PQ_mul (t4 z hz) m).2, ps_sum]
      exact Finset.sum_congr rfl fun z hz => tr_pow pts_holds hb hB hu (t4 z hz) m
    rw [ev_pow pts_holds hb hN hu' ⟨u0, hr⟩] at this
    obtain ⟨z, hz, e⟩ := Multiset.mem_sum.1 (this ▸ Multiset.mem_map_of_mem (· ^ K) hx)
    have := hp _ (Nat.mul_pos hn K0) z (t1 z hz) _ e
    rw [map_pow, norm_pow, pow_right_comm, Nat.cast_mul, ← mul_assoc, Real.rpow_mul_natCast (by positivity)] at this
    exact (pow_left_inj₀ (by positivity) (by positivity) (by omega)).1 this
  · obtain ⟨T, t1, t2, t3⟩ := key u u0
    rw [t3 n hn, ← finsum_mem_coe_finset]
    refine finsum_mem_congr (Set.ext fun z => ?_) fun _ _ => rfl
    rw [Finset.coe_filter]
    exact ⟨fun H => ⟨(t2 z).2 H.2, H.1.2⟩, fun H => ⟨⟨t1 z H.1, H.2⟩, (t2 z).1 H.1⟩⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A MulAction Module
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p}
theorem isAlgebraic_adjoin_of_transcendental_of_tower (ok : X.IsUnramifiedOrdinary) {u : X.E} (tr : Transcendental X.k u) : Algebra.IsAlgebraic X.k⟮u⟯ X.E := by
  obtain ⟨K, hK, _, td⟩ := p2_K X ⊤ ok
  have ho := ok.2.2.1
  have : Algebra.IsAlgebraic K X.E := ⟨fun a => IsIntegral.isAlgebraic (by
    have := (stabilizer X.F a).quotient_finite_of_isOpen (ho a)
    have := Fintype.ofFinite (X.F ⧸ stabilizer X.F a)
    let f : Polynomial X.E := ∏ q : X.F ⧸ stabilizer X.F a, (Polynomial.X - Polynomial.C (q.out • a))
    have s : ∀ γ : X.F, γ • f = f := fun γ => by
      rw [Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm γ) _ _ fun q => by rw [smul_sub, Polynomial.smul_X, Polynomial.smul_C, p1_out fun _ => id]; rfl
    obtain ⟨g, u, -, v⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap K X.E) (p := f)
      ((Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, (hK _).2 fun γ _ => by rw [← Polynomial.coeff_smul, s]⟩, rfl⟩) (Polynomial.monic_prod_X_sub_C _ _)
    refine ⟨g, v, ?_⟩
    rw [← Polynomial.eval_map, u, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : X.F) : X.F ⧸ stabilizer X.F a)) (by rw [p1_mk fun _ => id]; simp))⟩
  have e : Algebra.trdeg X.k X.E = 1 := by rw [← trdeg_add_eq X.k K, td, trdeg_eq_zero, add_zero]
  have := (((algebraicIndependent_unique_type_iff (x := fun _ : Unit => u)).2 tr).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [e])).isAlgebraic_field
  rwa [Set.range_const] at this
def principalDivisorAddSubgroup (V : Subgroup X.F) {I : Type} (S : I → ValuationSubring X.E) : AddSubgroup (I → ℤ) where
  carrier := {d | ∃ a, HasDivisor₂ X V S d a}
  zero_mem' := ⟨1, fun _ _ => smul_one _, fun _ _ _ => by simp, fun _ _ => map_one _⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun γ m => by rw [smul_mul', h.1 γ m, k.1 γ m], fun i s m => by rw [map_mul, h.2.1 i s m, k.2.1 i s m, Pi.add_apply, zpow_add₀ (l1_ne m)],
    fun W m => by rw [map_mul, h.2.2 W m, k.2.2 W m, one_mul]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨a⁻¹, fun γ m => by rw [smul_inv'', h.1 γ m], fun i s m => by rw [map_inv₀, h.2.1 i s m, Pi.neg_apply, zpow_neg], fun W m => by rw [map_inv₀, h.2.2 W m, inv_one]⟩
variable (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F)
include p1 hp ok
theorem sum_divisor_orders_eq_zero {n : ℕ} {S : Fin n → ValuationSubring X.E} {d : Fin n → ℤ} (h : PlacesInDistinctOrbits X V S) {a : X.E} (dv : HasDivisor₂ X V S d a) : ∑ i, d i = 0 := by
  obtain ⟨Q, W, ι, rfl, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup h
  choose s pa using fun q => ((p1 p X V hp ok).1 _ (ds q).1).1
  obtain ⟨K, r, hL, g, hK, -, -, -, hc, -, rm, -⟩ := exists_level_riemann_inequality_and_residue_zero p1 hp ok V ds cov pa
  have j : Function.Injective ι := fun i i' e => (h i).2 i' 1 (one_mem _) (by simp [e])
  let D : Q →₀ ℤ := ∑ i, .single (ι i) (d i)
  have D1 : ∀ i, D (ι i) = d i := fun i => by simp [D, Finsupp.single_apply, j.eq_iff]
  have D2 : ∀ q, (∃ i, ι i = q) ∨ D q = 0 ∧ PlaceCondition X V (W ∘ ι) (W q) := fun q => (em _).imp_right fun n =>
    ⟨by simp [D, not_exists.1 n], (ds q).1, fun i γ g e => n ⟨i, (ds _).2 _ γ g e⟩⟩
  have D3 : ∑ i, d i = D.degree := by simp [D]
  obtain ⟨m, u, v⟩ := dv
  obtain rfl | a0 := eq_or_ne a 0
  · refine Finset.sum_eq_zero fun i _ => absurd (u i _ (pa _)).symm ?_
    rw [map_zero]
    exact zpow_ne_zero _ (l1_ne (pa _))
  refine D3 ▸ degree_principal_divisor_eq_zero_of_valuation hL hc rm ((hK a).2 m) a0 fun q => ?_
  obtain ⟨i, rfl⟩ | ⟨z, o⟩ := D2 q
  exacts [D1 i ▸ u i _ (pa _), by rw [z, zpow_zero, v _ o]]
theorem exists_function_divisor_two_points (O P : ValuationSubring X.E) (ds : PlacesInDistinctOrbits X V ![O, P]) : ∃ m ≠ (0 : ℤ), ∃ a, HasDivisor₂ X V ![O, P] ![-m, m] a := by
  have := Fact.mk hp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨Q, W, ι, e, dq, cov⟩ := exists_place_in_each_orbit V.toSubgroup ds
  obtain rfl : W (ι 0) = O := congrFun e 0
  obtain rfl : W (ι 1) = P := congrFun e 1
  have ne : ι 0 ≠ ι 1 := fun c => zero_ne_one ((ds 0).2 1 1 (one_mem _) (by simp [c]))
  choose s pa using fun q => ((p1 p X V hp ok).1 _ (dq q).1).1
  obtain ⟨K, r, hL, n, hK, -, -, -, hc, fi, rm, -⟩ := exists_level_riemann_inequality_and_residue_zero p1 hp ok V dq cov pa
  have lt : ∀ q b, b * (s q)⁻¹ ∈ W q → (W q).valuation b < 1 := fun q b o => by
    have := ((W q).valuation_le_one_iff _).2 o
    rw [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 (l1_ne (pa q))), one_mul] at this
    exact this.trans_lt (pa q).2.2.1
  obtain ⟨u, um, u0⟩ := (riemannRochSpaceOfDivisor K hL (.single (ι 0) (n + 1) - .single (ι 1) 1)).ne_bot_iff.1 fun o => by
    have := rm (.single (ι 0) (n + 1) - .single (ι 1) 1)
    rw [o, finrank_bot, map_sub, Finsupp.degree_single, Finsupp.degree_single] at this
    omega
  have fu := (hK u).1 um.1
  have vP : (W (ι 1)).valuation u < 1 := lt _ _ (by simpa [Finsupp.single_apply, ne] using um.2 (ι 1))
  have uW : ∀ q ≠ ι 0, u ∈ W q := fun q c => by
    by_cases c' : q = ι 1
    · exact c' ▸ ((W (ι 1)).valuation_le_one_iff _).1 vP.le
    · simpa [Finsupp.single_apply, Ne.symm c, Ne.symm c'] using um.2 q
  have uo : u ∉ W (ι 0) := fun o => by
    obtain ⟨c, rfl⟩ := hc u um.1 fun q => by
      by_cases c : q = ι 0
      exacts [c ▸ o, uW q c]
    have := ((W (ι 1)).valuation_le_one_iff _).2 ((dq (ι 1)).1.2 _ (isAlgebraic_algebraMap c).inv)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 u0))] at this
    exact vP.not_ge this
  have tr : Transcendental X.k u := fun a => uo ((dq _).1.2 _ a)
  have := isAlgebraic_adjoin_of_transcendental_of_tower ok tr
  have H : groupActionHypothesis X.k V.toSubgroup u := ⟨tr, fun a => (ok.2.2.1 a).preimage continuous_subtype_val, fun γ => fu γ γ.2, fun W γ h e => Subtype.ext (ok.2.2.2.2.2.2.2.1 W γ h e)⟩
  have tq : ∀ q, q ≠ ι 0 → q ≠ ι 1 → ∃ t ∈ regularWhereRegularSubring X.k u, (∀ γ : V.toSubgroup, γ • t = t) ∧ (W q).valuation t = 1 ∧ (W (ι 1)).valuation t < 1 := fun q a b => by
    obtain ⟨t, t1, t2, t3, t4⟩ := p1_k2 (a := (s q)⁻¹) (a' := (s (ι 1))⁻¹) p H (dq q).1 (dq (ι 1)).1 (uW q a) (uW _ ne.symm) fun γ e => b ((dq q).2 _ γ γ.2 e)
    refine ⟨t, t1, t2, ?_, lt _ _ t4⟩
    rw [← add_sub_cancel 1 t]
    exact Valuation.map_one_add_of_lt _ (lt _ _ t3)
  choose! t t1 t2 t3 t4 using tq
  let Z := (((fi u⁻¹ (inv_mem um.1)).toFinset.erase (ι 0)).erase (ι 1)).image t
  have hZ : ∀ g ∈ insert u Z, g = u ∨ ∃ q, q ≠ ι 0 ∧ q ≠ ι 1 ∧ g = t q := fun g o => (Finset.mem_insert.1 o).imp_right fun o => by
    obtain ⟨q, a, rfl⟩ := Finset.mem_image.1 o
    exact ⟨q, (Finset.mem_erase.1 (Finset.mem_erase.1 a).2).1, (Finset.mem_erase.1 a).1, rfl⟩
  obtain ⟨a, m, a0, ha⟩ := l1_cl (FixedPoints.subfield V.toSubgroup X.E) (insert u Z) (Finset.mem_insert_self u Z) (fun g o => by
      obtain rfl | ⟨q, c, c', rfl⟩ := hZ g o
      exacts [fun γ => fu γ γ.2, t2 q c c']) uo fun g o U y => by
    obtain rfl | ⟨q, c, c', rfl⟩ := hZ g o
    · exact y
    obtain rfl | w := eq_or_ne U ⊤
    · trivial
    refine p1_R.1 (t1 q c c') U ⟨w, fun z k => isIntegral_iff_forall_valuationSubring.1 k.isIntegral U fun c => (U.valuation_le_one_iff _).1 (not_lt.1 fun l => ?_)⟩ y
    obtain ⟨n, n0, e⟩ := ok.1 c
    have := pow_lt_pow_right₀ l (Nat.one_lt_pow n0 hp.one_lt)
    rw [pow_one, ← map_pow, ← map_pow, e] at this
    exact this.false
  have fa : X.IsFixedBySubgroup₆ V a := fun γ g => m ⟨γ, g⟩
  obtain ⟨i, hi⟩ := exists_order_at_place p1 hp ok (dq (ι 0)).1 a0
  obtain ⟨j, hj⟩ := exists_order_at_place p1 hp ok (dq (ι 1)).1 a0
  have dv : HasDivisor₂ X V ![W (ι 0), W (ι 1)] ![i, j] a := ⟨fa, Fin.forall_fin_two.2 ⟨hi, hj⟩, fun U w => by
    obtain ⟨q, γ, g, rfl⟩ : ∃ q, ∃ γ ∈ V.toSubgroup, γ • W q = U := by
      by_contra! c
      exact cov U ⟨w.1, c⟩
    have c : q ≠ ι 0 := by rintro rfl; exact w.2 0 γ g rfl
    have c' : q ≠ ι 1 := by rintro rfl; exact w.2 1 γ g rfl
    rw [valuation_eq_one_iff_mem_and_inv_mem₇ a0, p2_mem fa g, p2_mem (fun δ i => by rw [smul_inv'', fa δ i]) g, ← valuation_eq_one_iff_mem_and_inv_mem₇ a0]
    obtain ⟨k1, k2⟩ := ha (W q) (uW q c)
    refine (((W q).valuation_le_one_iff _).2 k1).eq_of_not_lt fun l => ?_
    have k3 := k2.1 l
    refine (k3 (t q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨c', Finset.mem_erase.2 ⟨c, ?_⟩⟩)))).ne (t3 q c c')
    exact (Set.Finite.mem_toFinset _).2 (inv_notMem_of_valuation_lt_one (k3 u (Finset.mem_insert_self _ _)) u0)⟩
  obtain rfl : i = -j := by simpa [add_eq_zero_iff_eq_neg] using sum_divisor_orders_eq_zero p1 hp ok V ds dv
  refine ⟨j, ?_, a, dv⟩
  rintro rfl
  refine ((ha _ (uW _ ne.symm)).2.2 fun g o => ?_).ne (by simpa using hj _ (pa _))
  obtain rfl | ⟨q, c, c', rfl⟩ := hZ g o
  exacts [vP, t4 q c c']
theorem degree_zero_divisor_class_finite_order {n : ℕ} {S : Fin n → ValuationSubring X.E} {d : Fin n → ℤ} (ds : PlacesInDistinctOrbits X V S) (hd : ∑ i, d i = 0) : ∃ M ≠ (0 : ℕ), ∃ a, HasDivisor₂ X V S (M • d) a := by
  obtain _ | n := n
  · exact ⟨1, one_ne_zero, (Subsingleton.elim 0 (1 • d) ▸ (principalDivisorAddSubgroup V.toSubgroup S).zero_mem :)⟩
  have : ∀ i, Pi.single i 1 - Pi.single 0 1 ∈ (AddCommGroup.torsion _).comap (QuotientAddGroup.mk' (principalDivisorAddSubgroup V.toSubgroup S)) := fun i => by
    obtain rfl | i0 := eq_or_ne i 0
    · rw [sub_self]; exact zero_mem _
    obtain ⟨m, m0, a, h⟩ := exists_function_divisor_two_points p1 hp ok V (S 0) (S i) (Fin.forall_fin_two.2 ⟨⟨(ds 0).1, Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun γ o e => (i0 ((ds 0).2 i γ o e).symm).elim⟩⟩,
      (ds i).1, Fin.forall_fin_two.2 ⟨fun γ o e => (i0 ((ds i).2 0 γ o e)).elim, fun _ _ _ => rfl⟩⟩)
    refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m, m0, (map_zsmul _ _ _).symm.trans ((QuotientAddGroup.eq_zero_iff _).2 ⟨a, h.1, fun j => ?_, fun W w => h.2.2 W ⟨w.1, Fin.forall_fin_two.2 ⟨w.2 0, w.2 i⟩⟩⟩)⟩
    obtain rfl | j0 := eq_or_ne j 0
    · simpa [i0] using h.2.1 0
    obtain rfl | ji := eq_or_ne j i
    · simpa [j0] using h.2.1 1
    exact fun s _ => by simpa [j0, ji] using h.2.2 _ ⟨(ds j).1, Fin.forall_fin_two.2 ⟨fun γ o e => j0 ((ds 0).2 j γ o e).symm, fun γ o e => ji ((ds i).2 j γ o e).symm⟩⟩
  have := sum_mem fun i (_ : i ∈ Finset.univ) => zsmul_mem (this i) (d i)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd, zero_smul, sub_zero] at this
  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single] at this
  obtain ⟨M, M0, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 this
  exact ⟨M, M0.ne', (QuotientAddGroup.eq_zero_iff _).1 ((map_nsmul _ _ _).trans h)⟩
end ProPGrothendieck.CurveTowers.W

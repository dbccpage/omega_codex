import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts Multiplicative
open scoped Pointwise
set_option maxHeartbeats 800000 in
theorem j1_of (lv : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (W : CurveWithCusps X) m (χ : X.Au → ZMod (p ^ m * p)) o, p ≠ 2 → W.IsHomExtendedByZero (pure 0) χ → o ∈ W.J → χ o = 1 → ∃ (B : CurveWithCusps X) (C : IntermediateField (Qb p) X.Ω), (restrictScalarsToAutOnGe C).range = B.J ∧ B.J = X.PointwiseFixingSubgroup C ∧ Cv C ∅ ∧
    (∀ s, s ∈ B.J ↔ s ∈ W.J ∧ χ s = 0) ∧ ∀ u, restrictScalarsToAutOnGe C u ∈ CurvesOverTowers.K.ProPQuotientKernel₂ W → u ∈ MaxProPUnramifiedKernel C ∅ p) (bt : PointsToValuations) : J1 := by
  classical
  rintro p hp Y k G - - - E _ _ _ α - - O l m N d s oO cl NO hN hd eg ⟨c₀, ⟨-, c1⟩, c2⟩ P S X W h A ⟨v₀, g₀, hA⟩ ⟨hy, hm, hr, op, cu, nr⟩ ⟨r, c, g, q, χ₀, v, ev, ⟨gn, gp, ga⟩, gi, ⟨o, om, o1⟩, ⟨t, t1, t2, t3⟩, kχ, vx⟩
  replace hA : A ≤ O := hA.le.trans inf_le_left
  have mA : ∀ u ∈ W.J, h u ∈ A := fun u a => hr.le ⟨u, a, rfl⟩
  obtain ⟨L, kL⟩ : ∃ L : O →* Multiplicative (ZMod (p ^ m * p)), ∀ y (a : ℤ), (L y).toAdd = a ↔ (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd - a := ⟨(AddMonoidHom.toMultiplicative (PadicInt.toZModPow (m + 1)).toAddMonoidHom).comp l, fun y a => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero]; rfl⟩
  replace hN : ∀ y : O, y.1 ∈ N ↔ L y = 1 := fun y => (hN y).trans (by simpa using (kL y 0).symm)
  replace hd : L d = ofAdd 1 := by simpa using congrArg ofAdd ((kL d 1).2 (by simpa using hd))
  replace c1 : ∀ y, L (c₀ y) = L y := fun y => (ZMod.intCast_surjective (L y).toAdd).elim fun a e => ((kL _ a).2 (c1 l cl y ▸ (kL y a).1 e.symm)).trans e
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : W.J →* O, ∀ u, (Λ u).1 = h u := ⟨.mk' (fun u => ⟨_, hA (mA _ u.2)⟩) fun a b => Subtype.ext ((hm _ a.2).2 _ b.2), fun _ => rfl⟩
  obtain ⟨χ, x0, x1⟩ : ∃ χ : X.Au → _, (∀ u ∉ W.J, χ u = 0) ∧ ∀ u ∈ W.J, χ₀ u = χ u := ⟨Set.indicator W.J χ₀, fun u a => Set.indicator_of_notMem a _, fun u a => (Set.indicator_of_mem a _).symm⟩
  have xl : ∀ u : W.J, χ u = (L (Λ u)).toAdd := fun u => (ZMod.intCast_surjective (L (Λ u)).toAdd).elim fun a e => (x1 _ u.2).symm.trans (((kχ _ u.2 _ a (hΛ u)).2 ((kL _ a).1 e.symm)).trans e)
  have xn : ∀ u ∈ W.J, h u ∈ N ↔ χ u = 0 := fun u a => by rw [← hΛ ⟨u, a⟩, hN, xl ⟨u, a⟩]; rfl
  rw [x1 o om] at o1
  have oN : IsOpen (N : Set Y.Q) := Subgroup.isOpen_mono (H₁ := L.ker.map O.subtype) (by rintro _ ⟨y, a, rfl⟩; exact (hN y).2 a) (oO.isOpenMap_subtype_val _ (L.ker.isOpen_of_mem_nhds (g := 1) (mem_of_superset
    (cl.continuousAt.preimage_mem_nhds (by rw [map_one]; exact Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-(m + 1 : ℕ))))) fun y a => by
      simpa using (kL y 0).2 (by rw [Int.cast_zero, sub_zero]; exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_zero_iff.1 a))))))
  have hχ : W.IsHomExtendedByZero (pure 0) χ := ⟨fun a u b w => (xl (⟨a, u⟩ * ⟨b, w⟩)).trans (by rw [map_mul, map_mul, toAdd_mul, ← xl, ← xl]), x0, fun Z z => (op ⟨N, oN⟩).imp fun H e => ⟨e.1, fun u a => by rw [(xn u ((e.2 u).1 a).1).1 ((e.2 u).1 a).2]; exact z⟩⟩
  obtain ⟨B, C, jr, jf, cv, bj, kp⟩ := lv p X W m χ o Y.odd hχ om o1
  have := cv.2.2.2.1
  have bw : ∀ u, restrictScalarsToAutOnGe C u ∈ W.J := fun u => ((bj _).1 (jr.le ⟨u, rfl⟩)).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Ge C →* Y.Q, ∀ u, φ u = h (restrictScalarsToAutOnGe C u) := ⟨O.subtype.comp (Λ.comp ((restrictScalarsToAutOnGe C).codRestrict _ bw)), fun u => hΛ _⟩
  have cφ : Continuous φ := continuous_of_continuousAt_one φ (tendsto_def.2 fun Z z => by
    obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (φ.map_one ▸ z))
    obtain ⟨H, a, b⟩ := op U.toOpenSubgroup
    exact mem_of_superset ((isOpen_comap_restrictScalarsToAutOnGe a.2.1).mem_nhds (one_mem _)) fun w e => interior_subset (s := Z) (u (hφ w ▸ ((b _).1 e).2)))
  have rφ : φ.range = A ⊓ N := le_antisymm (by rintro _ ⟨u, rfl⟩; exact hφ u ▸ ⟨mA _ (bw u), (xn _ (bw u)).2 ((bj _).1 (jr.le ⟨u, rfl⟩)).2⟩) fun y a => by
    obtain ⟨u, b, rfl⟩ := hr.ge a.1
    obtain ⟨u, rfl⟩ := jr.ge ((bj u).2 ⟨b, (xn u b).1 a.2⟩)
    exact ⟨u, hφ u⟩
  obtain ⟨R, mv, ag, hg, su⟩ := exists_linearMap_additive_forms_onto cv (W := B) h φ hφ cφ fun u a => kp u ((hm _ (bw u)).1.1 ((hφ u).symm.trans a))
  obtain ⟨sa, s1, s2⟩ : ∃ sa : X.Au →* ConstantPreservingAutomorphisms (Qb p) X.Ω, (∀ g, (sa g).1.1 = g.toRingEquiv) ∧ ∀ g, (sa g).1.2 = (X.res g).toRingEquiv :=
    ⟨.mk' (fun g => ⟨(g.toRingEquiv, (X.res g).toRingEquiv), fun c => (c_res_eq_apply_c g c).symm⟩) fun a b => Subtype.ext (Prod.ext rfl (congrArg AlgEquiv.toRingEquiv (map_mul X.res a b))), fun _ => rfl, fun _ => rfl⟩
  have lo : ∀ a : ℕ, L (Λ (⟨o, om⟩ ^ a)) = ofAdd (a : ZMod _) := fun a => by rw [map_pow, map_pow, show L _ = ofAdd 1 from (xl ⟨o, om⟩).symm.trans o1, ← ofAdd_nsmul, nsmul_one]
  have ex : ∀ y, ∃ w, L (Λ w) = L y := fun y => ⟨_, (lo (L y).toAdd.val).trans (by simp)⟩
  have hc : ∀ (w : W.J), ∀ u ∈ W.J, h (w.1⁻¹ * u * w.1) = (Λ w).1⁻¹ * h u * (Λ w).1 := fun w u a => by
    have := hΛ (w⁻¹ * ⟨u, a⟩ * w)
    rw [map_mul, map_mul, map_inv, O.coe_mul, O.coe_mul, O.coe_inv, hΛ ⟨u, a⟩] at this
    exact this.symm
  have cj : ∀ f ∈ NewForms₂ p N (d.1 ^ p ^ m), ∀ a b : O, L a = L b → ∀ y, f (a.1 * y * a.1⁻¹) = f (b.1 * y * b.1⁻¹) := fun f a b e w y => by
    rw [← (mem_newForms_iff.1 a).cj (n := b.1 * e.1⁻¹) ((hN (b * e⁻¹)).2 (by rw [map_mul, map_inv, w, mul_inv_cancel])) (e.1 * y * e.1⁻¹)]
    exact congrArg f (by group)
  have s3 : ∀ g z, (sa g).1.1 z = g z := fun g => DFunLike.congr_fun (s1 g)
  have dw : ∀ (w : W.J) (y : O), L y = L (Λ w) → ∀ f ∈ NewForms₂ p N (d.1 ^ p ^ m), R f = ac p (sa w) (R (f ∘ MulAut.conj y.1)) := fun w y i f e => mv w.1 _ f _ (s3 _) fun u b => by
    rw [Function.comp, MulAut.conj_apply, cj f e y _ i, hc w u ((bj u).1 b).1]
    exact congrArg f (by group)
  have dk : ∀ a : ℕ, ∀ f ∈ NewForms₂ p N (d.1 ^ p ^ m), R f = ac p (sa o ^ a) (R (f ∘ MulAut.conj (d.1 ^ a))) := fun a => by
    have := dw _ (d ^ a) (by rw [lo a, map_pow, hd, ← ofAdd_nsmul, nsmul_one])
    rwa [Subgroup.coe_pow, Subgroup.coe_pow, map_pow sa] at this
  have nm : ∀ (y : O) x, y * x * y.1⁻¹ ∈ N ↔ x ∈ N := fun y x => (em (x ∈ O)).elim (fun a => (hN (y * ⟨x, a⟩ * y⁻¹)).trans (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← hN])) fun a =>
    iff_of_false (fun b => a ((O.mul_mem_cancel_left y.2).1 ((O.mul_mem_cancel_right (inv_mem y.2)).1 (NO b)))) (mt (@NO x) a)
  have hq : ∀ f ∈ NewForms₂ p N (d.1 ^ p ^ m), f ∘ φ ∈ PadicH1OfSubfield p C := fun f e => by
    have n := mem_newForms_iff.1 e
    have φN := fun u => (rφ.le ⟨u, rfl⟩).2
    refine additive_mem_of_vanishes_on_inertia cv ((n.ho oN).1.comp cφ) (fun x y => (congrArg f (map_mul φ x y)).trans (n.2.2.1 _ (φN x) _ (φN y))) fun V a u b => ?_
    replace b := (inertia_iff_restrictScalarsToAutOnGe_smul_eq (Pl_iff_Pl_padic.1 a) u).1 b
    by_cases w : V ∈ W.C
    · obtain ⟨i, y, z⟩ := (cu _ (mA _ (bw u))).2 ⟨V, w, _, bw u, b, rfl⟩
      obtain ⟨x, xN, z'⟩ := eg i y
      have cm : ∀ {x y : Y.Q}, x * y = y * x → ∀ z ∈ AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc x, y * z = z * y := fun e z h => (Subgroup.mem_centralizer_singleton_iff.1
        (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 e)) (Set.isClosed_centralizer _) h)).symm
      have co : Commute (d.1 ^ p ^ m * x) (φ u) := (MulAut.conj y).injective (by rw [map_mul, map_mul _ (φ u), hφ]; exact cm (cm rfl _ z') _ z)
      have := (Finset.sum_congr rfl fun j _ => (cj f e ((d ^ p ^ m) ^ j) ((d ^ p ^ m * ⟨x, NO xN⟩) ^ j) (by rw [map_pow, map_pow _ (_ * _), map_mul, (hN ⟨x, _⟩).1 xN, mul_one]) (φ u)).trans
        (congrArg f (co.pow_left j).mul_inv_cancel)).symm.trans (n.2.2.2 (φ u))
      simpa [hp.1.ne_zero] using this
    simpa [hφ, (hm _ (bw u)).1.2 (Subgroup.mem_sInf.2 fun H e => e.1.2.2 V (Pl_iff_Pl_padic.1 a) w _ (bw u) b)] using n.2.2.1 1 N.one_mem 1 N.one_mem
  obtain ⟨w, hw⟩ := ex q
  have wr : X.res (w.1⁻¹ * g) = X.res g := by rw [map_mul, map_inv, res_eq_one_iff_fixes_Cs.2 ((go_geo W).1 w.2), inv_one, one_mul]
  have g1 : W.NormalisesGroupAndCusps (w.1⁻¹ * g) := (curveStabilizer W).mul_mem (inv_mem (geometric_le_curveStabilizer W w.2)) gn
  have gj : ∀ {g}, W.NormalisesGroupAndCusps g → ∀ u, g⁻¹ * u * g ∈ W.J ↔ u ∈ W.J := fun n u => (n.1 _).symm.trans (by simp [mul_assoc])
  have g2 : ∀ u ∈ W.J, α s (h ((w.1⁻¹ * g)⁻¹ * u * (w.1⁻¹ * g))) = (q⁻¹ * Λ w).1 * h u * (q⁻¹ * Λ w).1⁻¹ := fun u a => by
    have := (ga _ ((gj g1 u).2 a)).symm.trans ((congrArg h (by simp [mul_assoc])).trans (hc w⁻¹ u a))
    rw [eq_inv_mul_of_mul_eq (eq_mul_of_mul_inv_eq this)]; simp [mul_assoc]
  refine ⟨fun y a => (ex ⟨y, a⟩).elim fun u e => ?_, C, sa o, sa (w.1⁻¹ * g), R, _, gp, by rw [s2, wr], bt p X Y.odd W m r c _ o χ v C _ _ _ hy ev hχ ⟨g1, wr ▸ gi, funext fun u => ?_⟩ om o1 (jf ▸ bj) (s1 _) (s1 _)
    ⟨t, t1, t2, (congrArg _ t3).trans (mem_Fx_iff_forall_apply_eq.1 (t2 (inv_mem w.2)) t rfl)⟩ fun i => ?_, fun f e => ⟨?_, ⟨fun z x a => ?_, fun z => (ag f 0 fun u a => z _ (mA _ ((bj u).1 a).1)).trans R.map_zero⟩, by simpa using dk 1 f e,
      mv (w.1⁻¹ * g) _ _ _ (s3 _) fun u a => ((congrArg f (g2 u ((bj u).1 a).1)).trans ((mem_newForms_iff.1 e).cj ((hN _).2 (by simp [hw])) _)).symm⟩, ?_, fun U u => ?_⟩
  · rw [← mul_inv_cancel_left (Λ u).1 y]
    exact Subgroup.mul_mem_sup (hΛ u ▸ mA _ u.2) ((hN ((Λ u)⁻¹ * ⟨y, a⟩)).2 (by rw [map_mul, map_inv, e, inv_mul_cancel]))
  · by_cases a : u ∈ W.J
    · refine (xl ⟨_, (gj g1 u).2 a⟩).trans (.trans ?_ (xl ⟨u, a⟩).symm)
      rw [← c1, show c₀ _ = q⁻¹ * Λ w * Λ ⟨u, a⟩ * (q⁻¹ * Λ w)⁻¹ from Subtype.ext ((c2 _).trans (by rw [hΛ, g2 u a, ← hΛ ⟨u, a⟩]; rfl)), map_mul L, map_mul L, map_inv L, mul_inv_cancel_comm]
    exact (x0 _ (mt (gj g1 u).1 a)).trans (x0 u a).symm
  · obtain ⟨⟨a1, a2, a3, a4, ⟨y, a5, a6⟩, a7⟩, b, u, e, f, z⟩ := vx i
    refine ⟨⟨a1, a2, by convert a3 using 2; exact funext fun u => propext (and_congr_right fun e => by rw [x1 u e]), a4, ⟨y, a5, x1 y a5 ▸ a6⟩, fun y a => x1 y a ▸ a7 y a⟩, b, _, (w⁻¹ * ⟨u, e⟩).2, by simpa [mul_assoc] using f, _, z _ (hΛ ⟨u, e⟩), ?_⟩
    simpa using (kL (q⁻¹ * Λ ⟨u, e⟩) (χ (w⁻¹ * ⟨u, e⟩).1).val).1 (by rw [xl]; simp [hw])
  · obtain ⟨f, a, rfl⟩ := exists_eq_sub_comp_conj_of_mem_nf (nm (d ^ p ^ m)) e
    exact ⟨_, (hg _ (hq _ (comp_conj_mem_newForms (nm (d ^ p ^ m)) a))).1, by rw [map_sub, dk (p ^ m) f a]; rfl⟩
  · exact (em (x ∈ N)).elim (fun b => (rφ.ge ⟨a, b⟩).elim fun u y => y ▸ congrFun ((hg f (hq f e)).2 z) u) ((mem_newForms_iff.1 e).2.1 x)
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨f, f1, f2, f3, rfl⟩ := su x a
    rw [rφ] at f1 f2 f3
    have yA : (Λ (⟨o, om⟩ ^ p ^ m)).1 ∈ A := hΛ _ ▸ mA _ (Subtype.prop _)
    refine ⟨_, yA, (hN ((d ^ p ^ m)⁻¹ * Λ _)).2 (by rw [map_mul, lo, map_inv, map_pow, hd, ← ofAdd_nsmul, nsmul_one, inv_mul_cancel]), _, isNewForm_comp_conj_inv_sub (fun x => and_congr ((A.mul_mem_cancel_right (inv_mem yA)).trans (A.mul_mem_cancel_left yA)) (nm _ x))
      ⟨pow_mem yA p, (hN (Λ _ ^ p)).2 (by rw [← map_pow, ← pow_mul, lo, ZMod.natCast_self]; rfl)⟩ f1 f2 f3, fun f' e => (ag _ _ fun u b => e _ ⟨mA _ ((bj u).1 b).1, (xn u ((bj u).1 b).1).2 ((bj u).1 b).2⟩).trans ?_⟩
    have := fun w : W.J => mv w.1 _ (f ∘ MulAut.conj (Λ w).1⁻¹) f (s3 _) fun u b => by rw [hc w u ((bj u).1 b).1, Function.comp, MulAut.conj_apply, inv_inv]
    rw [map_sub, this, Subgroup.coe_pow, map_pow sa]; rfl
  obtain ⟨T, a, b⟩ := nr U u
  refine ⟨a.toFinset, fun τ γ e z => ?_⟩
  have y : ∀ c, γ.1.1 (X.c c) = X.c (τ c) := fun c => (γ.2 c).trans (by rw [e]; rfl)
  let g' : X.Au := { γ.1.1 with commutes' c := by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p)]; exact (y _).trans (congrArg _ (τ.commutes c)) }
  obtain ⟨x, e1, e2, e3, e4⟩ := b g' (mem_Fx_iff_forall_apply_eq.2 fun x i => z x (a.mem_toFinset.2 i))
  exact ⟨x, e1, (show X.res g' = τ from AlgEquiv.ext fun c => X.c.injective ((c_res_eq_apply_c _ c).trans (y c))) ▸ e3, fun f => mv g' γ _ _ (fun _ => rfl) fun u i => congrArg f (by simpa [mul_assoc] using e4 _ ((gj e2 u).2 ((bj u).1 i).1))⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S

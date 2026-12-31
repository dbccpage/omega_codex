import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PullbackUpToFactor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PointHyperplane
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
theorem linkedClassLineCondition_of_genericZerosParallelPair (kp : DiscClassesNotFinitelyGenerated) (gp : GenericZerosParallelPair) : linkedClassLineCondition := by
  classical
  rintro p _ Y S₁ O h x sy ch X A tg nc rfl Y₀ S₀ A₀ u t0 n0 nh h6 uq nb S ⟨Z, hZ, hS⟩ ψ e ⟨-, wψ, D₁, f₁, he⟩
  have hp := Y.odd
  obtain ⟨n, l, g, li, sp, hl, rat, dc⟩ := exists_coeffs_formValue_weightPreserving A tg
  obtain ⟨n6, rg, bf⟩ := six_le_card_forms_and_basePointFree sy tg nc h6 sp
  obtain ⟨G, li', sp', hG⟩ := exists_logForms_of_weightPreserving_image tg t0 uq li hl
  have U := isWeightPreservingLinear_of_isInjectiveLinearOnHoms tg uq
  have zl := fun i => (hl i).1.1
  replace dc : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], (∀ V, A.bz 1 c V = ∑ i, b i * X.ev V (g i)) ∧ ∀ V, A₀.bz 1 (u c) V = ∑ i, b i * X.ev V (G i) := fun c z => (dc c z).imp fun b k =>
    ⟨fun V => by simpa only [id, (hl _).2.2] using k Y A id tg ⟨fun _ _ _ _ _ => rfl, fun _ _ => id⟩ V, fun V => by simpa only [(hG _).2.2] using k Y₀ A₀ u t0 U V⟩
  have pl : ∀ (z : A₀.P) (z' : A.P), (pointHyperplane fun i => X.ev z' (g i)) = (pointHyperplane fun i => X.ev z (G i)) → IsParallelPair A₀ A u z z' := fun z z' k c o => by
    obtain ⟨b, q, r⟩ := dc c o
    rw [q, r]
    exact (Set.ext_iff.1 k b).symm
  obtain ⟨C, fC, bt⟩ := simple_zeros_off_base_points_of_free_member hp A isOpen_univ li ⟨0, by omega⟩ (fun f => (sp f).2) rg univ_mem
  obtain ⟨C', fC', bt'⟩ := simple_zeros_off_base_points_of_free_member hp A₀ (O := ⊤) isOpen_univ li' ⟨0, by omega⟩ sp' (fun W _ => by
    obtain ⟨c, H, a1, a2, a3, a4⟩ := nb W
    obtain ⟨b, -, q⟩ := dc c a1
    exact ⟨H, mem_span_of_values_eq_sum (fun i => (hG i).2.1.2.1) a2.2.1 fun V => (a4 V).symm.trans (q V), a3⟩) hZ
  obtain ⟨F, c1, c2, fr⟩ := exists_countable_hypersurfaces_derivationValuesFree n (fC.union fC').countable
  obtain ⟨F', c3, c4, gp⟩ := exists_pointHyperplane_eq_of_dependent gp hp n6 li li'
  replace bt := fun a (o : ∀ f ∈ F ∪ F', MvPolynomial.eval a f ≠ 0) => bt a fun b => (fr a (fun f m => o f (.inl m)) b).imp fun _ q => ⟨fun c m => q.1 c (.inl m), q.2⟩
  replace bt' := fun a (o : ∀ f ∈ F ∪ F', MvPolynomial.eval a f ≠ 0) => bt' a fun b => (fr a (fun f m => o f (.inl m)) b).imp fun _ q => ⟨fun c m => q.1 c (.inr m), q.2⟩
  let k : Bool → Fin n → Y₀.Q → ℂ_[p] := fun b i => cond b (u (l i)) (u (l i) - l i ∘ ψ)
  have wk : ∀ b i, A₀.HasWeight₂ ⊤ 1 (k b i) := Bool.forall_bool.2 ⟨fun i => weight_sub_of_weight (hG i).1 (wψ _ (hl i).1), fun i => (hG i).1⟩
  obtain ⟨T₁, p1⟩ := exists_values_mem_closedSpanAddSubgroup hp tg zl
  choose T₂ p2 using fun b => exists_values_mem_closedSpanAddSubgroup hp t0 fun i => (wk b i).1
  replace p1 := fun (_ : Unit) q => closedSpanAddSubgroup_mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion T₂)) (p1 q)
  replace p2 := fun b q => closedSpanAddSubgroup_mono ((Finset.subset_biUnion_of_mem T₂ (Finset.mem_univ b)).trans (Finset.subset_union_right (s₁ := T₁))) (p2 b q)
  generalize T₁ ∪ _ = T at p1 p2
  have c5 : 0 ∉ F ∪ F' := fun o => o.elim c2 c4
  obtain ⟨E, e1, ⟨a₀, e2, e3⟩, e4⟩ := exists_open_set_small_free_lines A T ((eventually_isBoundedHom_sum_smul A zl).and (eventually_isBoundedHom_sum_smul A₀ fun i => (hG i).1.1)) (c1.union c3) c5
  obtain ⟨m, V₀, v₀⟩ := (bt a₀ e3).1
  obtain ⟨m', W₀, w₀⟩ := (bt' a₀ e3).1
  obtain ⟨D₂, f₂, q1⟩ := zeros_on_curve_move hp (fun f => (sp f).2) kp tg (l := fun _ : Unit => l) (fun _ i => (hl i).1) v₀
  obtain ⟨D₃, f₃, q2⟩ := zeros_on_curve_move hp sp' kp t0 wk w₀
  obtain ⟨D₄, f₄, q3⟩ := nearOne_and (near_exists_galois_action_top tg) (nearOne_forall fun i => (hl i).1.2)
  have fD := (f₁.union f₄).union (f₂.union f₃)
  obtain ⟨s1, P1, r1⟩ := q1 _ (fun _ o => .inr (.inl o)) fD T p1
  obtain ⟨s2, P2, r2⟩ := q2 _ (fun _ o => .inr (.inr o)) fD T p2
  have ey : (fun s i => l i (e s)) ∈ twistedCocycles (fixingSubgroupOverInertia _) T := fun s (a : s ∈ fixingSubgroupOverInertia (D₁ ∪ D₄ ∪ (D₂ ∪ D₃))) => ⟨p1 () _, fun t b i => by
    obtain ⟨⟨κ, c, -⟩, d⟩ := q3 s (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 a.1).1).2
    simp only [he s (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 a.1).1).1 t (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 b.1).1).1 κ c, trivial_cocycle_map_mul (zl i) trivial trivial, d i κ c _ trivial, pow_one, add_comm]⟩
  generalize D₁ ∪ D₄ ∪ (D₂ ∪ D₃) = D at *
  obtain ⟨a, ⟨⟨V, W⟩, _⟩, ⟨-, ⟨ea, ⟨v, aK, rV⟩, w, -, rW⟩, -⟩, ge, ab⟩ := exists_generic_state_mem_span_of_relation (statesAdmitSmallMoves_sum (statesAdmitSmallMoves_sum P1 P2 E e1) (statesAdmitSmallMoves_const _ _ fun (_ : Unit) s i => l i (e s)) (fun _ => True) (by simp))
    (fun r => (kf_mem _ _).2 fun s _ => (X.res s).commutes r) (nearCoboundaries_anti _ _) (c1.union c3) c5 ![1, -1, -1, 1] (v := ((V₀, W₀), ())) ⟨trivial, ⟨e2, s1, s2⟩, trivial⟩
  replace ab := fun i o j b c x => gp a (fun f m => ge f (.inr m)) _ _ i j x (ab i o j b c)
  obtain ⟨⟨b1, b2⟩, ij⟩ := e4 a ea
  have uL := map_sum_smul_of_isWeightPreservingLinear U .univ zl fun i => (a i : ℂ_[p])
  obtain ⟨wL, bL⟩ := wv_sum_and_bz_sum_eq_ev_sum hl a
  have bU := (wv_sum_and_bz_sum_eq_ev_sum hG a).2
  rw [← uL] at b2 bU
  replace uL : ∀ q, ∑ i, a i * k true i q = u (∑ i, (a i : ℂ_[p]) • l i) q := fun q => by rw [uL, Finset.sum_apply]; rfl
  have eL : ∀ q, ∑ i, a i * l i q = (∑ i, (a i : ℂ_[p]) • l i) q := fun q => by rw [Finset.sum_apply]; rfl
  generalize ∑ i, (a i : ℂ_[p]) • l i = L at *
  have ψL : ∀ q, ∑ i, a i * k false i q = u L q - L (ψ q) := fun q => by simp only [← uL, ← eL, ← Finset.sum_sub_distrib, ← mul_sub]; rfl
  have yV : ∀ j, isZeroValueVectorOfCombination g G (fun i => X.ev (V j) (g i)) a := fun j => ⟨_, g, ⟨(V j).2.1, .inl rfl, fun i => (hl i).2.1.2.1 _,
    (eval_sum_smul_of_mem (V j).2.1 a fun i => (hl i).2.1.2.1 _).2.symm.trans ((v.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩)⟩, rfl⟩
  have yW : ∀ j, isZeroValueVectorOfCombination g G (fun i => X.ev (W j) (G i)) a := fun j => ⟨_, G, ⟨(W j).2.1, .inr rfl, fun i => (hG i).2.1.2.1 _,
    (eval_sum_smul_of_mem (W j).2.1 a fun i => (hG i).2.1.2.1 _).2.symm.trans ((w.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩)⟩, rfl⟩
  have nz : A.P → ∃ i, A.bz 1 (l i) ≠ 0 := fun V => (Function.ne_iff.1 (bf V)).imp fun i o q => o ((map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 (((hl i).2.2 V).symm.trans (congrFun q V)))
  have kV := fun j => And.intro ((r1 ()).1 _ (rV j)).1 (show pointCocycleClass A l (V j) - pointCocycleClass A l (V j) ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r from sub_self (pointCocycleClass A l (V j)) ▸ zero_mem _)
  have ne : ∀ {i j}, (pointHyperplane fun k => X.ev (V i) (g k)) = (pointHyperplane fun k => X.ev (V j) (g k)) → i = j := fun o => v.2.1 _ _ (conj_of_pointHyperplane_eq nh sp o)
  refine ⟨L, m, V, _, line_of_goodForm tg b1 wL bL (goodForm_of_zerosSimpleOrLeastOrder v bf) v.2.2 ?_, ⟨b1, fun q => ⟨fun o => ⟨trivial, fun c y _ => ?_⟩, fun o => o.2 L wL wL.1⟩⟩, b2, w.1.1, w.1.2.1,
    fun o => goodForm_of_zerosSimpleOrLeastOrder w fun W q => ?_, bU, ?_⟩
  · rintro i _ ⟨o, -, rfl⟩ qd
    by_contra bad
    obtain ⟨j, x, j1, j2, j3⟩ := exists_index_sum_sign_dvd_two i bad
    obtain ⟨r, q⟩ := ab (fun r => .inl (.inl ((), i r))) (signed_sum_four_mem_iInf_nearCoboundaries A fD ij aK _ (fun r => kV (i r)) ⟨p1 () o, (r1 ()).2 o⟩ (nearOne_mono qd fun s q y d hd => by
      choose γ c1 c2 using fun r => rV (i r) s y
      simpa only [fun r => pointCocycleClass_eq l (c1 r).1 (c2 r), hd, eL] using q γ fun r => ⟨c1 r, c2 r⟩)) (.inl (.inl ((), j))) (nz (V j))
      (fun q => by rw [show (∑ k, _ : ℤ) = 0 by simpa only [Sum.inl.injEq, Prod.mk.injEq, true_and] using q] at j3; omega) (fun r => .inl (.inl ((), x r))) (bf _) (yV j) (fun r => yV _)
      fun r q => .inr ((j2 r fun c => q (c ▸ rfl)).imp fun _ c => by simp only [c])
    exact j1 ⟨r, (ne q).symm⟩
  · obtain ⟨b, rfl⟩ := rat c y
    simp [fun i => show l i q = 0 from congrFun (ij _ (mem_span_of_mem_closedSpanAddSubgroup (p1 () q)) ((eL q).trans o)) i]
  · obtain ⟨c, y, o⟩ := o W
    obtain ⟨b, -, r⟩ := dc c y
    exact o (by simp [r, fun i => show X.ev W (G i) = 0 from congrFun q i])
  rintro z j j01 z0 ⟨α, β, q2⟩
  choose ι cj using fun r => (w.2.2 _).1 (z0 r)
  have yz : ∀ r, (fun i => X.ev (W (ι r)) (G i)) = fun i => X.ev (z r) (G i) := fun r => funext fun i => (cj r).elim fun _ c => c.2 ▸ (eval_smul_eq_of_mem_fibreSums c.1 (hG i).2.1.1 _).symm
  have rz := fun r => (((r2 true).1 _ (rW (ι r))).2 _ (cj r)).1
  have kz := fun b r => And.intro ((r2 b).1 _ (rz r)).1 (((r2 b).1 _ (rW (ι r))).2 _ (cj r)).2
  have hc : ∀ α, (l · α) + (k true · β) ∈ closedSpanAddSubgroup T ∧ twistedCoboundaryHom X ((l · α) + (k true · β)) ∈ twistedCocycles (fixingSubgroupOverInertia D) T := fun α => ⟨add_mem (p1 () α) (p2 true β), by
    rw [map_add]; exact add_mem ((r1 ()).2 α) ((r2 true).2 β)⟩
  replace q2 := nearOne_mono q2 (R' := fun s => s ∈ fixingSubgroupOverInertia D → ∃ γ γ' : Fin 2 → X.Au, (∀ r, γ r ∈ A₀.J ∧ s • (z r).1 = γ r • (z r).1 ∧ γ' r ∈ A.J ∧ s • (V (j r)).1 = γ' r • (V (j r)).1) ∧
      u L (A₀.π (γ 0)) - L (A.π (γ' 0)) - u L (A₀.π (γ 1)) + L (A.π (γ' 1)) = zC p (X.χ s) * X.res s • (L α + u L β) - (L α + u L β)) fun s q y => by
    choose γ c1 c2 using fun r => rz r s y
    choose γ' c3 c4 using fun r => rV (j r) s y
    exact ⟨γ, γ', fun r => ⟨(c1 r).1, c2 r, (c3 r).1, c4 r⟩, q γ γ' fun r => ⟨(c1 r).1, c2 r, (c3 r).1, c4 r⟩⟩
  obtain ⟨r, q⟩ : ∃ r, (pointHyperplane fun i => X.ev (V (j 0)) (g i)) = pointHyperplane fun i => X.ev (z r) (G i) := by
    obtain ⟨r, q⟩ := ab ![.inl (.inr (true, ι 0)), .inl (.inl ((), j 0)), .inl (.inr (true, ι 1)), .inl (.inl ((), j 1))] (signed_sum_four_mem_iInf_nearCoboundaries A fD ij aK ![pointCocycleClass A₀ (k true) (z 0), pointCocycleClass A l (V (j 0)), pointCocycleClass A₀ (k true) (z 1), pointCocycleClass A l (V (j 1))]
      (fun r => by fin_cases r; exacts [kz true 0, kV (j 0), kz true 1, kV (j 1)]) (hc α) (nearOne_mono q2 fun s q y d hd => by
        obtain ⟨γ, γ', c, q⟩ := q y
        simpa only [Matrix.cons_val, fun r => pointCocycleClass_eq l (c r).2.2.1 (c r).2.2.2, fun r => pointCocycleClass_eq (k true) (c r).1 (c r).2.1, hd, eL, uL, Pi.add_apply, mul_add (a _ : ℂ_[p]), Finset.sum_add_distrib] using q))
      (.inl (.inl ((), j 0))) (nz (V (j 0))) (by simp [Fin.sum_univ_four, j01.symm]) ![.inl (.inr (true, ι 0)), .inl (.inr (true, ι 1)), .inl (.inl ((), j 1))] (bf _) (yV _)
      (fun r => by fin_cases r; exacts [yW _, yW _, yV _]) fun r => by fin_cases r <;> simp
    fin_cases r
    exacts [⟨0, yz 0 ▸ q⟩, ⟨1, yz 1 ▸ q⟩, (j01 (ne q)).elim]
  have y0 := ne_zero_of_pointHyperplane_eq q (bf _)
  obtain ⟨i₀, y1⟩ := Function.ne_iff.1 y0
  refine ⟨⟨r, hS ((bt' a ge).2 (z r) (z0 r) i₀ y1), pl (z r) (V (j 0)) q⟩, ?_⟩
  rintro ⟨c, wc, nc⟩ ⟨δ, lk⟩
  refine pl (z 1) (V (j 0)) ?_
  obtain rfl | rfl : r = 1 ∨ r = 0 := by omega
  · exact q
  obtain ⟨r, q'⟩ := ab ![.inl (.inr (false, ι 0)), .inr (), .inl (.inr (true, ι 1)), .inl (.inl ((), j 1))] (signed_sum_four_mem_iInf_nearCoboundaries A fD ij aK ![pointCocycleClass A₀ (k false) (z 0), fun s i => l i (e s), pointCocycleClass A₀ (k true) (z 1), pointCocycleClass A l (V (j 1))]
    (fun r => by fin_cases r; exacts [kz false 0, ⟨ey, by simp⟩, kz true 1, kV (j 1)]) (hc (α * δ)) (nearOne_mono (nearOne_and (nearOne_and q2 lk) (nearOne_and (near_exists_galois_action_top tg) wL.2)) fun s ⟨⟨q, o⟩, ⟨κ, ga, _⟩, w⟩ y d hd => by
      obtain ⟨γ, γ', c, q⟩ := q y
      replace o := congrArg L (o _ (c 0).1 _ (c 0).2.2.1 κ (c 0).2.1 (c 0).2.2.2 ga)
      simp only [Matrix.cons_val, fun r => pointCocycleClass_eq l (c r).2.2.1 (c r).2.2.2, fun b r => pointCocycleClass_eq (k b) (c r).1 (c r).2.1, hd, eL, uL, ψL, Pi.add_apply, mul_add (a _ : ℂ_[p]), Finset.sum_add_distrib,
        trivial_cocycle_map_mul wL.1 trivial trivial, w κ ga δ trivial, padicAbsGaloisGroup_smul_add] at o q ⊢
      linear_combination q + o))
    (.inl (.inr (false, ι 0))) (by_contra fun o => nc (by
      obtain ⟨b, rfl⟩ := rat c wc
      rw [map_sum_smul_of_isWeightPreservingLinear U _ zl, show _ - _ = ∑ i, (b i : ℂ_[p]) • k false i from funext fun q => by simp [k, mul_sub], (cocycle_finset_sum_and_form_sum (A := A₀) hp co_holds ⊤ _ (fun i => (wk false i).1) _).2]
      exact Finset.sum_eq_zero fun i _ => by rw [not_not.1 fun q => o ⟨i, q⟩, smul_zero]))
    (by simp [Fin.sum_univ_four]) ![.inl (.inr (true, ι 1)), .inl (.inl ((), j 1)), .inl (.inl ((), j 1))] (yz 0 ▸ y0 :) (yW _)
    (fun r => by fin_cases r; exacts [yW _, yV _, yV _]) fun r => by fin_cases r <;> simp
  replace q := (yz 0 ▸ q :).trans q'
  fin_cases r
  exacts [yz 1 ▸ q, (j01 (ne q)).elim, (j01 (ne q)).elim]
theorem geometricMapLineCondition_of_genericZerosParallelPair (kp : ProPGrothendieck.HyperbolicCurves.DiscClassesNotFinitelyGenerated) (gp2 : ProPGrothendieck.HyperbolicCurves.GenericZerosParallelPair) : ProPGrothendieck.HyperbolicCurves.GeometricMapLineCondition := geometricMapLineCondition_of_linkedClassLine (linkedClassLineCondition_of_genericZerosParallelPair kp gp2)
end ProPGrothendieck.HyperbolicCurves

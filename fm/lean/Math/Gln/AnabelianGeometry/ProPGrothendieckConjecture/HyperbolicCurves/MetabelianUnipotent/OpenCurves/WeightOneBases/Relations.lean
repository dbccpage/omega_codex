import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.WeightOneBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.WeightOneBases.MovingZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Submodule
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q R : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] {A : Cu X Q} {A₂ : Cu X R} {φ : R →* P}
  {B : Set (Qb p)} {mp : IsUnramifiedContinuousMap X A₂.t B A₂.J (φ ∘ A₂.π)} (hB : B ⊆ A₂.B)
include hB
theorem form_of_form_on_smaller_curve {f} (h : (u5_c mp).Lw ⊤ f) : A₂.Lw ⊤ f := by
  refine ⟨fun s m => h.1 s ⟨m.1, trivial⟩, fun V => h.2.1 ⟨V, PP_mono (Set.compl_subset_compl.2 hB) V.2⟩, fun V w w' k => ?_⟩
  by_cases y : V ∈ X.PP A₂.t Bᶜ
  · obtain ⟨-, rfl, rfl⟩ := k.resolve_right fun o => o.2.1 y.2.1
    have m : f ∈ V := h.2.1 ⟨V, y⟩
    refine ⟨mul_mem (sub_mem y.2.1 (c_mem_valuationSubring y.1 _)) m, .inr ?_⟩
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 m)).trans_lt (valuation_sub_placeValue_lt_one y.1 y.2.1)
  · have := h.2.2 V w w' (k.imp_left fun k => ⟨⟨k.1.1, k.1.2.1, by_contra fun o => y ⟨k.1.1, k.1.2.1, o⟩⟩, k.2⟩)
    exact ⟨this.1, this.2.imp_left fun ⟨v, s, a, b, c⟩ => ⟨v, s, a, b, fun o => c ((congrArg φ o).trans (map_one φ))⟩⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [IsTopologicalGroup R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
theorem relations_isParallelPair_smaller_curve (hp : p ≠ 2) (ok : A.IsAdmissibleRankSixCurveGroup) (t0 : (u5_c mp).IsProPGroupOfCurve₂) (t2 : A₂.IsProPGroupOfCurve₂) {u} (uq : IsInjectiveLinearOnHoms (u5_c mp) A u) (nb : NoBasePointOverMarkedValues (u5_c mp) u) {S} (hS : S ∈ (u5_c mp).𝓩) {ψ e}
    (wφ : ∀ l, (u5_c mp).HasWeight₂ ⊤ 1 l → A₂.HasWeight₂ ⊤ 1 (l ∘ φ)) (ex : keepsWeightOneWithNearCocycle A₂ A ψ e) : L5 (u5_c mp) A u fun z z' => (∃ k, z k ∈ S ∧ IsParallelPair (u5_c mp) A u (z k) (z' 0)) ∧
      ((∃ l, A.HasWeight₂ ⊤ 1 l ∧ A₂.bz 1 (u l ∘ φ - l ∘ ψ) ≠ 0) → ∀ o, isClassImageUpToCocycle A₂ A ψ e ⟨(z 0).1, o⟩ (z' 0) → IsParallelPair (u5_c mp) A u (z 1) (z' 0)) := by
  classical
  obtain ⟨tg, ⟨rg, bf, nh, -⟩, rk⟩ := ok
  obtain ⟨Z, hZ, hS⟩ := hS
  obtain ⟨-, wψ, D₁, f₁, he⟩ := ex
  let A₀ := u5_c mp
  obtain ⟨n, l, g, G, n6, li, sp, hl, rat, li', sp', hG, dc⟩ := u5_b hp tg t0 uq rk
  replace bf := eval_basis_ne_zero_of_basePointFree sp bf
  have zl := fun i => (hl i).1.1
  have pl : ∀ (z : A₀.P) (z' : A.P), (pointHyperplane fun i => X.ev z' (g i)) = (pointHyperplane fun i => X.ev z (G i)) → IsParallelPair A₀ A u z z' := fun z z' k c o => by
    obtain ⟨b, q, r⟩ := dc c o
    rw [q, r]
    exact (Set.ext_iff.1 k b).symm
  obtain ⟨C, fC, bt⟩ := simple_zeros_off_base_points_of_free_member hp A isOpen_univ li ⟨0, by omega⟩ (fun f => (sp f).2) (fun V _ => (rg V).imp fun _ o => ⟨(sp _).1 o.1, o.2⟩) univ_mem
  obtain ⟨C', fC', bt'⟩ := simple_zeros_off_base_points_of_free_member hp A₀ (O := ⊤) isOpen_univ li' ⟨0, by omega⟩ sp' (fun W _ => by
    obtain ⟨c, H, a1, a2, a3, a4⟩ := nb W
    obtain ⟨b, -, q⟩ := dc c a1
    exact ⟨H, mem_span_of_eval_eq_sum hp (fun i => (hG i).2.1.2.1) a2.2.1 fun V => (a4 V).symm.trans (q V), a3⟩) (inter_mem hZ A₂.mp.rc.2.1.compl_mem_cofinite)
  obtain ⟨F, c1, c2, fr⟩ := exists_countable_hypersurfaces_derivationValuesFree n (fC.union fC').countable
  obtain ⟨F', c3, c4, gp⟩ := exists_pointHyperplane_eq_of_dependent genericZerosParallelPair_holds hp n6 li li'
  replace bt := fun a (o : ∀ f ∈ F ∪ F', MvPolynomial.eval a f ≠ 0) => bt a fun b => (fr a (fun f m => o f (.inl m)) b).imp fun _ q => ⟨fun c m => q.1 c (.inl m), q.2⟩
  replace bt' := fun a (o : ∀ f ∈ F ∪ F', MvPolynomial.eval a f ≠ 0) => bt' a fun b => (fr a (fun f m => o f (.inl m)) b).imp fun _ q => ⟨fun c m => q.1 c (.inr m), q.2⟩
  let k : Fin n → P → ℂ_[p] := fun i => u (l i)
  let k' : Fin n → R → ℂ_[p] := fun i => u (l i) ∘ φ - l i ∘ ψ
  have wk : ∀ i, A₂.HasWeight₂ ⊤ 1 (k' i) := fun i => weight_class_sub (wφ _ (hG i).1) (wψ _ (hl i).1)
  obtain ⟨T₁, p1⟩ := exists_values_mem_closedSpanAddSubgroup hp tg zl
  obtain ⟨T₂, p2⟩ := exists_values_mem_closedSpanAddSubgroup hp t0 (l := k) fun i => (hG i).1.1
  obtain ⟨T₃, p3⟩ := exists_values_mem_closedSpanAddSubgroup hp t2 fun i => (wk i).1
  replace p1 := fun (_ : Unit) q => closedSpanAddSubgroup_mono (Finset.subset_union_left (s₂ := T₂ ∪ T₃)) (p1 q)
  replace p2 := fun (_ : Unit) q => closedSpanAddSubgroup_mono ((Finset.subset_union_left (s₂ := T₃)).trans (Finset.subset_union_right (s₁ := T₁))) (p2 q)
  replace p3 := fun q => closedSpanAddSubgroup_mono ((Finset.subset_union_right (s₁ := T₂)).trans (Finset.subset_union_right (s₁ := T₁))) (p3 q)
  generalize T₁ ∪ _ = T at p1 p2 p3
  have c5 : 0 ∉ F ∪ F' := fun o => o.elim c2 c4
  obtain ⟨E, e1, ⟨a₀, e2, e3⟩, e4⟩ := small_free_lines_open_generic hp A T ((eventually_isBoundedHom_sum hp A zl).and (eventually_isBoundedHom_sum hp A₀ fun i => (hG i).1.1)) (c1.union c3) c5
  obtain ⟨m, V₀, v₀⟩ := (bt a₀ e3).1
  obtain ⟨m', W₀, w₀⟩ := (bt' a₀ e3).1
  obtain ⟨D₂, f₂, q1⟩ := zeros_on_curve_move hp (fun f => (sp f).2) primitivesFromValuesAndPairing_holds tg (l := fun _ : Unit => l) (fun _ i => (hl i).1) v₀
  obtain ⟨D₃, f₃, q2⟩ := zeros_on_curve_move hp sp' primitivesFromValuesAndPairing_holds t0 (l := fun _ : Unit => k) (fun _ i => (hG i).1) w₀
  obtain ⟨D₅, f₅, q5⟩ := zeros_move_on_curve_with_more_marked_values hp mp hB (fun f o => form_of_form_on_smaller_curve hB (sp' f o)) sp' t0 t2 wk m'
  obtain ⟨D₄, f₄, q3⟩ := nearOne_and (near_one_exists_galois_action hp tg) (nearOne_forall fun i => (hl i).1.2)
  have fD := (f₁.union f₄).union (f₂.union (f₃.union f₅))
  obtain ⟨s1, P1, r1⟩ := q1 _ (fun _ o => .inr (.inl o)) fD T p1
  obtain ⟨s2, P2, r2⟩ := q2 _ (fun _ o => .inr (.inr (.inl o))) fD T p2
  obtain ⟨P3, r3⟩ := q5 _ (fun _ o => .inr (.inr (.inr o))) fD T p3
  have ey : (fun s i => l i (e s)) ∈ twistedCocycles (fixingSubgroupOverInertia _) T := fun s (a : s ∈ fixingSubgroupOverInertia (D₁ ∪ D₄ ∪ (D₂ ∪ (D₃ ∪ D₅)))) => ⟨p1 () _, fun t b i => by
    obtain ⟨⟨κ, c, -⟩, d⟩ := q3 s (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 a.1).1).2
    simp only [he s (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 a.1).1).1 t (mem_fixing_union_iff₂.1 (mem_fixing_union_iff₂.1 b.1).1).1 κ c, trivial_cocycle_map_mul (zl i) trivial trivial, d i κ c _ trivial, pow_one, add_comm]⟩
  generalize D₁ ∪ D₄ ∪ (D₂ ∪ (D₃ ∪ D₅)) = D at *
  obtain ⟨a, ⟨⟨V, W⟩, W', _⟩, ⟨-, ⟨ea, ⟨v, aK, rV⟩, w, -, rW⟩, -, ⟨⟨w', -, rW'⟩, -⟩, -⟩, ge, ab⟩ := exists_generic_state_mem_span_of_relation (statesAdmitSmallMoves_sum (statesAdmitSmallMoves_sum P1 P2 E e1) (statesAdmitSmallMoves_sum P3 (statesAdmitSmallMoves_const _ _ fun (_ : Unit) s i => l i (e s)) (fun _ => True) (by simp)) (fun _ => True) (by simp))
    (fun r => (kf_mem _ _).2 fun s _ => (X.res s).commutes r) (nearCoboundaries_anti _ _) (c1.union c3) c5 ![1, -1, -1, 1] (v := ((V₀, W₀), W₀, ())) ⟨trivial, ⟨e2, s1, s2⟩, trivial,
      ⟨s2, fun j o i => by_contra fun y => ((bt' a₀ e3).2 _ ((w₀.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩) i y).2 o⟩, trivial⟩
  replace ab := fun i o j b c x => gp a (fun f m => ge f (.inr m)) _ _ i j x (ab i o j b c)
  obtain ⟨⟨b1, b2⟩, ij⟩ := e4 a ea
  have uL := isInjectiveLinearOnHoms_map_sum hp uq .univ zl fun i => (a i : ℂ_[p])
  obtain ⟨wL, bL⟩ := wv_linear_combination_and_bz_eq_ev hp hl a
  have bU := (wv_linear_combination_and_bz_eq_ev hp hG a).2
  rw [← uL] at b2 bU
  replace uL : ∀ q, ∑ i, a i * k i q = u (∑ i, (a i : ℂ_[p]) • l i) q := fun q => by rw [uL, Finset.sum_apply]; rfl
  have eL : ∀ q, ∑ i, a i * l i q = (∑ i, (a i : ℂ_[p]) • l i) q := fun q => by rw [Finset.sum_apply]; rfl
  generalize ∑ i, (a i : ℂ_[p]) • l i = L at *
  have ψL : ∀ q, ∑ i, a i * k' i q = u L (φ q) - L (ψ q) := fun q => by simp only [← uL, ← eL, ← Finset.sum_sub_distrib, ← mul_sub]; rfl
  have yV : ∀ j, isZeroValueVectorOfCombination g G (fun i => X.ev (V j) (g i)) a := fun j => ⟨_, g, ⟨(V j).2.1, .inl rfl, fun i => (hl i).2.1.2.1 _,
    (eval_sum_smul_of_mem (V j).2.1 a fun i => (hl i).2.1.2.1 _).2.symm.trans ((v.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩)⟩, rfl⟩
  have yW : ∀ {W : Fin m' → A₀.P}, zerosSimpleOrLeastOrder ⊤ (span (Qb p) (Set.range G)) (∑ i, a i • G i) W → ∀ j, isZeroValueVectorOfCombination g G (fun i => X.ev (W j) (G i)) a := fun {W} w j => ⟨_, G, ⟨(W j).2.1, .inr rfl, fun i => (hG i).2.1.2.1 _,
    (eval_sum_smul_of_mem (W j).2.1 a fun i => (hG i).2.1.2.1 _).2.symm.trans ((w.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩)⟩, rfl⟩
  have nz : A.P → ∃ i, A.bz 1 (l i) ≠ 0 := fun V => (Function.ne_iff.1 (bf V)).imp fun i o q => o ((map_eq_zero (algebraMap (Qb p) ℂ_[p])).1 (((hl i).2.2 V).symm.trans (congrFun q V)))
  have kV := fun j => And.intro ((r1 ()).1 _ (rV j)).1 (show pointCocycleClass A l (V j) - pointCocycleClass A l (V j) ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r from sub_self (pointCocycleClass A l (V j)) ▸ zero_mem _)
  have ne : ∀ {i j}, (pointHyperplane fun k => X.ev (V i) (g k)) = (pointHyperplane fun k => X.ev (V j) (g k)) → i = j := fun o => v.2.1 _ _ (conjugate_of_eval_kernel_eq nh sp o)
  refine ⟨L, m, V, _, _, line_of_good_form hp tg b1 wL bL (good_form_of_zerosSimpleOrLeastOrder v bf) v.2.2 ?_, ⟨good_form_of_zerosSimpleOrLeastOrder v bf, v.2⟩, bL, ⟨b1, fun q => ⟨fun o => ⟨trivial, fun c y _ => ?_⟩, fun o => o.2 L wL wL.1⟩⟩, b2, w.1.1, w.1.2.1, bU, ?_⟩
  · rintro i _ ⟨o, -, rfl⟩ qd
    by_contra bad
    obtain ⟨j, x, j1, j2, j3⟩ := exists_index_sum_sign_dvd_two i bad
    obtain ⟨r, q⟩ := ab (fun r => .inl (.inl ((), i r))) (alternating_sum_mem_iInf_nearCoboundaries hp A fD ij aK _ (fun r => kV (i r)) ⟨p1 () o, (r1 ()).2 o⟩ (nearOne_mono qd fun s q y d hd => by
      choose γ c1 c2 using fun r => rV (i r) s y
      simpa only [fun r => pointCocycleClass_eq l (c1 r).1 (c2 r), hd, eL] using q γ fun r => ⟨c1 r, c2 r⟩)) (.inl (.inl ((), j))) (nz (V j))
      (fun q => by rw [show (∑ k, _ : ℤ) = 0 by simpa only [Sum.inl.injEq, Prod.mk.injEq, true_and] using q] at j3; omega) (fun r => .inl (.inl ((), x r))) (bf _) (yV j) (fun r => yV _)
      fun r q => .inr ((j2 r fun c => q (c ▸ rfl)).imp fun _ c => by simp only [c])
    exact j1 ⟨r, (ne q).symm⟩
  · obtain ⟨b, rfl⟩ := rat c y
    simp [fun i => show l i q = 0 from congrFun (ij _ (mem_span_of_mem_closedSpanAddSubgroup (p1 () q)) ((eL q).trans o)) i]
  rintro z j j01 z0 ⟨α, β, q2⟩
  choose ι cj using fun r => (w.2.2 _).1 (z0 r)
  have yz : ∀ r, (fun i => X.ev (W (ι r)) (G i)) = fun i => X.ev (z r) (G i) := fun r => funext fun i => (cj r).elim fun _ c => c.2 ▸ (eval_smul_eq_of_mem_fibreSums c.1 (hG i).2.1.1 _).symm
  have rz := fun r => (((r2 ()).1 _ (rW (ι r))).2 _ (cj r)).1
  have kz := fun r => And.intro ((r2 ()).1 _ (rz r)).1 (((r2 ()).1 _ (rW (ι r))).2 _ (cj r)).2
  have hc : ∀ α, (l · α) + (k · β) ∈ closedSpanAddSubgroup T ∧ twistedCoboundaryHom X ((l · α) + (k · β)) ∈ twistedCocycles (fixingSubgroupOverInertia D) T := fun α => ⟨add_mem (p1 () α) (p2 () β), by
    rw [map_add]; exact add_mem ((r1 ()).2 α) ((r2 ()).2 β)⟩
  replace q2 := nearOne_mono q2 (R' := fun s => s ∈ fixingSubgroupOverInertia D → ∃ γ γ' : Fin 2 → X.Au, (∀ r, γ r ∈ A₀.J ∧ s • (z r).1 = γ r • (z r).1 ∧ γ' r ∈ A.J ∧ s • (V (j r)).1 = γ' r • (V (j r)).1) ∧
      u L (A₀.π (γ 0)) - L (A.π (γ' 0)) - u L (A₀.π (γ 1)) + L (A.π (γ' 1)) = zC p (X.χ s) * X.res s • (L α + u L β) - (L α + u L β)) fun s q y => by
    choose γ c1 c2 using fun r => rz r s y
    choose γ' c3 c4 using fun r => rV (j r) s y
    exact ⟨γ, γ', fun r => ⟨(c1 r).1, c2 r, (c3 r).1, c4 r⟩, q γ γ' fun r => ⟨(c1 r).1, c2 r, (c3 r).1, c4 r⟩⟩
  obtain ⟨r, q⟩ : ∃ r, (pointHyperplane fun i => X.ev (V (j 0)) (g i)) = pointHyperplane fun i => X.ev (z r) (G i) := by
    obtain ⟨r, q⟩ := ab ![.inl (.inr ((), ι 0)), .inl (.inl ((), j 0)), .inl (.inr ((), ι 1)), .inl (.inl ((), j 1))] (alternating_sum_mem_iInf_nearCoboundaries hp A fD ij aK ![pointCocycleClass A₀ k (z 0), pointCocycleClass A l (V (j 0)), pointCocycleClass A₀ k (z 1), pointCocycleClass A l (V (j 1))]
      (fun r => by fin_cases r; exacts [kz 0, kV (j 0), kz 1, kV (j 1)]) (hc α) (nearOne_mono q2 fun s q y d hd => by
        obtain ⟨γ, γ', c, q⟩ := q y
        simpa only [Matrix.cons_val, fun r => pointCocycleClass_eq l (c r).2.2.1 (c r).2.2.2, fun r => pointCocycleClass_eq k (c r).1 (c r).2.1, hd, eL, uL, Pi.add_apply, mul_add (a _ : ℂ_[p]), Finset.sum_add_distrib] using q))
      (.inl (.inl ((), j 0))) (nz (V (j 0))) (by simp [Fin.sum_univ_four, j01.symm]) ![.inl (.inr ((), ι 0)), .inl (.inr ((), ι 1)), .inl (.inl ((), j 1))] (bf _) (yV _)
      (fun r => by fin_cases r; exacts [yW w _, yW w _, yV _]) fun r => by fin_cases r <;> simp
    fin_cases r
    exacts [⟨0, yz 0 ▸ q⟩, ⟨1, yz 1 ▸ q⟩, (j01 (ne q)).elim]
  have y0 := ne_zero_of_pointHyperplane_eq q (bf _)
  obtain ⟨i₀, y1⟩ := Function.ne_iff.1 y0
  refine ⟨⟨r, hS ((bt' a ge).2 (z r) (z0 r) i₀ y1).1, pl (z r) (V (j 0)) q⟩, ?_⟩
  rintro ⟨c, wc, nc⟩ z₂ ⟨δ, lk⟩
  refine pl (z 1) (V (j 0)) ?_
  obtain rfl | rfl : r = 1 ∨ r = 0 := by omega
  · exact q
  obtain ⟨ι', cj'⟩ := (w'.2.2 _).1 (z0 0)
  have yz' : (fun i => X.ev (W' ι') (G i)) = fun i => X.ev (z 0) (G i) := funext fun i => cj'.elim fun _ c => c.2 ▸ (eval_smul_eq_of_mem_fibreSums c.1 (hG i).2.1.1 _).symm
  have kz' := r3 _ _ (rW' ι') cj'
  rw [u5_k, dif_pos z₂] at kz'
  obtain ⟨r, q'⟩ := ab ![.inr (.inl ι'), .inr (.inr ()), .inl (.inr ((), ι 1)), .inl (.inl ((), j 1))] (alternating_sum_mem_iInf_nearCoboundaries hp A fD ij aK ![pointCocycleClass A₂ k' ⟨_, z₂⟩, fun s i => l i (e s), pointCocycleClass A₀ k (z 1), pointCocycleClass A l (V (j 1))]
    (fun r => by fin_cases r; exacts [kz', ⟨ey, by simp⟩, kz 1, kV (j 1)]) (hc (α * δ)) (nearOne_mono (nearOne_and (nearOne_and q2 lk) (nearOne_and (near_one_exists_galois_action hp tg) wL.2)) fun s ⟨⟨q, o⟩, ⟨κ, ga, _⟩, w⟩ y d hd => by
      obtain ⟨γ, γ', c, q⟩ := q y
      replace o := congrArg L (o _ (c 0).1 _ (c 0).2.2.1 κ (c 0).2.1 (c 0).2.2.2 ga)
      simp only [Matrix.cons_val, fun r => pointCocycleClass_eq l (c r).2.2.1 (c r).2.2.2, fun r => pointCocycleClass_eq k (c r).1 (c r).2.1, pointCocycleClass_eq (V := ⟨_, z₂⟩) k' (c 0).1 (c 0).2.1, show ∀ s, A₀.π s = φ (A₂.π s) from fun _ => rfl, hd, eL, uL, ψL, Pi.add_apply, mul_add (a _ : ℂ_[p]), Finset.sum_add_distrib,
        trivial_cocycle_map_mul wL.1 trivial trivial, w κ ga δ trivial, padicAbsGaloisGroup_smul_add] at o q ⊢
      linear_combination q + o))
    (.inr (.inl ι')) (by_contra fun o => nc (by
      obtain ⟨b, rfl⟩ := rat c wc
      rw [isInjectiveLinearOnHoms_map_sum hp uq _ zl, show _ - _ = ∑ i, (b i : ℂ_[p]) • k' i from funext fun q => by simp [k', mul_sub], (cocycle_finset_sum_and_form_sum (A := A₂) hp co_holds ⊤ _ (fun i => (wk i).1) _).2]
      exact Finset.sum_eq_zero fun i _ => by rw [not_not.1 fun q => o ⟨i, q⟩, smul_zero]))
    (by simp [Fin.sum_univ_four]) ![.inl (.inr ((), ι 1)), .inl (.inl ((), j 1)), .inl (.inl ((), j 1))] (yz' ▸ y0 :) (yW w' _)
    (fun r => by fin_cases r; exacts [yW w _, yV _, yV _]) fun r => by fin_cases r <;> simp
  replace q := (yz' ▸ q :).trans q'
  fin_cases r
  exacts [yz 1 ▸ q, (j01 (ne q)).elim, (j01 (ne q)).elim]
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.PowerSeriesRings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.RowIdentity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem k2_ind (l1 : L1) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {V : X.ValuationRings} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) (L : AddSubgroup ℂ_[p]) (cL : IsCompact (L : Set ℂ_[p])) {f h : ℂ_[p]⟦X⟧} (m : f ∈ ExponentialSumRing L) (m' : h ∈ ExponentialSumRing L)
    (f0 : f ≠ 0) (h0 : h ≠ 0) (k : X.Au → ℂ_[p]) (q : HoldsNearIdentity₃ X fun s => ga (X.res s) f * h = ex (k s) * f * ga (X.res s) h) : ∃ c ∈ L, HoldsNearIdentity₃ X fun s => k s = zC p (X.χ s) * X.res s • c - c := by
  obtain ⟨S, fS, hS⟩ := q
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V hV).2.2.2 S fS
  let W : OpenSubgroup (padicAbsGaloisGroup p) := ⟨(X.PointwiseFixingSubgroup S).map X.res, Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun σ o => (hU σ o).imp fun _ a => ⟨a.1, a.2.2⟩) U.isOpen⟩
  have : ∀ σ, ∃ a, σ ∈ W → ga σ f * h = ex a * f * ga σ h := fun σ => by
    by_cases o : σ ∈ W
    · obtain ⟨s, a, rfl⟩ := o
      exact ⟨_, fun _ => hS s a⟩
    · exact ⟨0, fun a => (o a).elim⟩
  choose k' hk using this
  obtain ⟨c, o, e⟩ := l1 p W L f h k' hp cL m m' f0 h0 hk
  refine ⟨c, o, S, fS, fun s a => Eq.trans (expSeries_injective ?_) (e _ ⟨s, a, rfl⟩)⟩
  exact mul_right_cancel₀ f0 (mul_right_cancel₀ ((map_ne_zero_iff _ (seriesGaloisRingEquiv (X.res s)).injective).2 h0) ((hS s a).symm.trans (hk _ ⟨s, a, rfl⟩)))
theorem k2_root {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (μ : ℕ) : HoldsNearIdentity₃ X fun s => ∀ a : ℂ_[p], a ^ p ^ μ = 1 → X.res s • a = a := by
  refine ⟨{X.c (X.ζ μ)}, Set.finite_singleton _, fun s o a e => ?_⟩
  have : NeZero (p ^ μ) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, -, rfl⟩ := ((X.ep μ).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one e
  rw [galois_smul_pow_complex]
  exact congrArg (· ^ i) ((padicAbsGalois_smul_coe _ _).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c s _).trans (mem_Fx_singleton_iff.1 o)))))
theorem k2_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) (l1 : L1) (kl : StableSubspacesSplitAlongLines) : K2 := by
  intro p _ X hp Q _ _ _ _ _ _ A tg _ _
  refine ⟨⊤, fun O _ r x ch r1 fr => ?_⟩
  intro _ σ m ⟨ζ, μ, tζ⟩ l n V km x0 lf
  obtain ⟨ec', wa, fx, -, -, -, -, -, -, -, -, -, -, -, gl⟩ := hP
  have ec4 := (ec' p Q O r x hp r1 fr).2.2.2.1
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Q O r x hp r1 fr).2 l hl
  obtain ⟨-, ri2, -, ri4⟩ := ri p X hp Q A O r x r1 fr
  obtain ⟨ri4, ri5⟩ := ri4 l hl
  have xO : ∀ i, x i ∈ O := fun i => fr.2.2.elim fun z o => o.1 i ▸ (z i).2
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := by simpa using la 1 (one_mem _) 1 (one_mem _)
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, eq_neg_of_add_eq_zero_left (by rw [← la _ (inv_mem u) _ u, inv_mul_cancel, l0])⟩ }
  have rx : ∀ a ∈ L, ex a ∈ ExponentialSumRing (l '' O) := fun a o => by simpa using exp_mul_C_mem_exponentialRing (L := l '' O) o 1
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (l '' O), coeff 0 f = φ ζ ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact ⟨f, (b f a).1, (b f a).2.1, a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  choose γ0 g1 g2 g3 using fun φ : AnalyticFunctionAlgebra₂ p O => gm 0 φ (w0 φ φ.2)
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ (ri5 (V i) 1 j.succ one_pos (zo i))
  let γ : AnalyticFunctionAlgebra₂ p O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl
      commutes' := fun c => seriesOnDisc_fst_eq (g3 _) (C_mem_seriesOnDisc c) fun _ _ => rfl }
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.yv O x (Ψ z0).1 (V i) j.succ) fun w o => by
    have a := ec4 _ (Fin.cons 0 w) (Ψ z0).2.1
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) a.1 fun i => by
      rw [ri2 _ _ _ a.1, a.2.1, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
      exact congrFun o i
    have b0 : b = 0 := (mul_eq_zero.1 ((e _ (xO 0)).symm.trans (congrFun a.2.1 0))).resolve_right fun v => x0 ((ow z0 z2).2 _ (xO 0) (sub_eq_zero.1 v))
    funext j
    exact (congrFun a.2.1 j.succ).symm.trans ((e _ (xO _)).trans (by rw [b0, zero_mul]; rfl))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  obtain ⟨_, _, _, N, NO, -, hN⟩ := fx p Q O r x hp r1 fr l 0 μ hl
  have ζN : ∀ u ∈ N, ζ.1 u = 1 := fun u o => by
    simpa using ((hN u (NO o)).2.2 0 ζ (isExponentialOnLine_and_eq_one hp hl ζ (z := 0) (by simpa using (Fact.out : p.Prime).pos) tζ ζ (by simp)).1).1 o
  obtain ⟨-, uq, gN, -⟩ := gl p X hp Q A tg
  obtain ⟨n1, -, n2⟩ := gN N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  refine ⟨γ, .of fun i j => R (ι i) j, ι, k2_le kl (A.kk O x σ m) (ExponentialSumRing (l '' O)) (fun e => seriesGaloisRingEquiv (X.res e.1.1)) (fun e i => ex (-l (q e.1.1 (ι i)))) (fun e i => ex (l (q e.1.1 (ι i)))) _ γ _ _
    ⟨g2, fun i j => R2 _ j⟩ (fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.yv O x (Ψ z).1 (V (ι i)) j.succ) (fun i j => R3 _ j) d z0 z2)) g1 (fun i j => R1 _ j)
    (fun e i => ⟨rx _ (neg_mem ⟨_, qO _ _, rfl⟩), rx _ ⟨_, qO _ _, rfl⟩, he _⟩) ?_ fun i j i' j' f mf h mh f0 h0 ev => ?_⟩
  · refine (k2_fil A).le ((((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).comap _ |>.mono ?_)
    rintro ⟨⟨s, κ⟩, G⟩ ⟨⟨⟨⟨st, κ', G', a⟩, b⟩, c⟩, d⟩
    obtain rfl := uq s κ κ' G G'
    have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
    have kO := ch κ G.1
    have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
      by_cases v : u ∈ O
      · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
      · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
    obtain ⟨k1, M, k2, k3⟩ := km ⟨⟨s, κ⟩, G⟩
    refine ⟨fun f => k2_rr' _ ?_ ?_, fun φ => (k1 φ).imp fun φ' o => ⟨o.1, seriesOnDisc_fst_eq (g3 φ') (galoisSeries_mem_seriesOnDisc _ (g3 φ)) fun z v => o.2 _ _ (key z v)⟩, M,
      C (cyclotomicScalar (X.res s))⁻¹ * (ex (l (x 0)) * C (ζ.1 (x 0)) - 1), mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) L.zero_mem (cyclotomicScalar (X.res s))⁻¹) (sub_mem (exp_mul_C_mem_exponentialRing (Set.mem_image_of_mem l (xO 0)) _) (one_mem _)),
      fun o => ?_, k2, fun i k => ?_⟩
    · rintro _ ⟨u, v, rfl⟩
      exact ⟨_, (kO u).2 v, b u v⟩
    · rintro _ ⟨u, v, rfl⟩
      have w : κ.symm u ∈ O := (kO _).1 ((κ.apply_symm_apply u).symm ▸ v)
      exact ⟨_, ⟨_, w, rfl⟩, by rw [← b _ w, κ.apply_symm_apply]⟩
    · have t := congrArg (coeff 0) o
      rw [coeff_C_mul, map_sub, coeff_mul_C, ex, coeff_rescale] at t
      simp [cyclotomicScalar_ne_zero, sub_eq_zero] at t
      exact x0 t
    · obtain ⟨g, u, v⟩ := d (ι i)
      have u' : g ∈ A.LayerAutomorphismSet O := ⟨u.1, NO u.2⟩
      have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι i))))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (g3 (M j k))))
        (mul_mem (sub_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 _ (xO 0))) (C_mem_seriesOnDisc (ζ.1 (x 0)))) (one_mem _)) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
          have w := k2_row A hp fr.1 G st (V (ι i)) u' v x ch ec4 ri2 (Ψ _).2.1 (Ψ z).2.1 (key z o) (by rw [ri4 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]) k
          rw [hΨ z o _ u'.2, hΨ z o _ (xO 0), ζN _ u.2, one_mul, hq s _ g u' v, mul_comm (ζ.1 _)] at w
          simpa only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, k3] using w
      simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
      have hC : C (cyclotomicScalar (X.res s))⁻¹ * C (cyclotomicScalar (X.res s)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero _), map_one]
      show ∑ j, R (ι i) j * γ0 (M j k) = _ * ex (-l (q s (ι i))) * ga (X.res s) (R (ι i) k)
      generalize ∑ j, R (ι i) j * γ0 (M j k) = S at y
      linear_combination C (cyclotomicScalar (X.res s))⁻¹ * ex (-l (q s (ι i))) * y - S * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * hC - S * he (l (q s (ι i)))
  · obtain ⟨c, o, e⟩ := k2_ind l1 hp (V (ι i)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
      (fun s => l (q s (ι i)) + -l (q s (ι j)) + -l (q s (ι i')) + l (q s (ι j'))) (k2_nr.2 (((k2_nr.1 n1).and (eventually_comap.1 ((k2_fil A).ge ev))).mono fun s ⟨⟨κ, G, _⟩, y⟩ => by
        have y : ex (-l (q s (ι i))) * ex (l (q s (ι j))) * ga (X.res s) f * h = ex (-l (q s (ι i'))) * ex (l (q s (ι j'))) * f * ga (X.res s) h := y ⟨⟨s, κ⟩, G⟩ rfl
        simp only [expSeries_add₂]
        linear_combination ex (l (q s (ι i))) * ex (-l (q s (ι j))) * y - ga (X.res s) f * h * he (l (q s (ι i))) - ga (X.res s) f * h * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * he (l (q s (ι j)))))
    refine (lf.key (ι ∘ ![i, j, i', j']) c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).imp (fun a => ⟨iι a.1, iι a.2⟩) fun a => ⟨iι a.1, iι a.2⟩
    rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, sub_eq_add_neg, sub_eq_add_neg]
    rfl
end ProPGrothendieck.HyperbolicCurves

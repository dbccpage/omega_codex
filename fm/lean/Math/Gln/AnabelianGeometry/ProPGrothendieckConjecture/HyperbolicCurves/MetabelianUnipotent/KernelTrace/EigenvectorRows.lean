import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
set_option maxHeartbeats 800000 in
theorem d4_leaf (qe : CharacterDiscOfFreeGroup) (wa : ProperRingLawsAndGerms) (gl : GaloisActionAndLayers) (rj : KoszulCocycleRows) (l1 : L1) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {hh r : ℕ} {x : Ix hh → Y.Q}
    (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O) (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) {i₀ : Ix hh} {η : Fin r → Ix hh} (en : EnumeratesComplementOfPair₂ i₀ η) (a : Fin r) (ζ : CharacterSpace₂ p O) {μ : ℕ} (tζ : ∀ u ∈ O, ζ.1 u ^ p ^ μ = 1) (x0 : ζ.1 (x i₀) ≠ 1)
    {l : Y.Q → ℂ_[p]} {n : ℕ} {V : Fin n → A.P} (lf : A.StableLineWithZeros O l V) {T} (hT : p3O O T) (gj : ∀ j, ∀ u ∈ O, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (kc O x i₀ ψ.1 j) u) f) (kl : ∀ u ∈ O, T l u = 0)
    (ei : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ (ψ' : CharacterSpace₂ p O) ψ c c', (∃ z, ∀ u ∈ O, ψ'.1 u = ζ.1 u * NormedSpace.exp (z * l u)) → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ'.1 c' → (∀ u ∈ O, c' (κ u) = X.res s • c u) →
      ∃ α β : ℂ_[p], ∀ u ∈ O, ((cyclotomicScalar (X.res s))⁻¹ • T c' + (α • c' + (β • (ψ'.1 - 1) + 0))) (κ u) = X.res s • T c u)
    {c : Y.Q → ℂ_[p]} (zc : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) (bc : A.bz ζ.1 c = 0) : ∃ k, A.bz ζ.1 (T c) (V k) = 0 := by
  have hp := Y.odd
  have qe3 := (qe p Y S O hh x fr ch).2.2
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Y S O hh x fr ch).2 l hl
  have ri2 := (rj p Y S O hh x fr ch X A i₀ i₀).2.1
  have ri4 := fun j => (rj p Y S O hh x fr ch X A i₀ j).2.2.2 l hl
  have xO : ∀ i, x i ∈ O := fun i => fr.2.elim fun z o => o.1 i ▸ (z i).2
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := dp_one hl.1
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, additive_cocycle_inv hl.1 u⟩ }
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, (z = 0 → ψ = ζ) ∧ (‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u)) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹ ∧ z ≠ 0
    · exact (k2_pt hp hl ζ o.1).imp fun _ a => ⟨fun e => (o.2 e).elim, fun _ => a⟩
    · exact ⟨ζ, fun _ => rfl, fun a => by simp [not_not.1 (not_and.1 o a)]⟩
  choose Ψ Ψ0 hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  let 𝒮 := k2T p ⊓ (ExponentialSumRing (l '' O)).comap (RingHom.fst _ _)
  let π : ℂ_[p] → 𝒮 →+* ℂ_[p] := fun z => (Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp 𝒮.subtype)
  have π0 : ∀ f : 𝒮, f.1.1 = 0 → ∀ z, ‖z‖ < (p : ℝ)⁻¹ → π z f = 0 := fun f e z o => (f.2.1.2 z o).symm.trans (by rw [e, mp_zero])
  have gm : ∀ φ : CharacterSpace₂ p O → ℂ_[p], (∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ φ f) → ∃ f : 𝒮, ∀ z, π z f = φ (Ψ z) := fun φ ⟨f, m, a⟩ =>
    ⟨⟨(f, φ ∘ Ψ), ⟨a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩, m⟩, fun _ => rfl⟩
  have gw : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f : 𝒮, ∀ z, π z f = φ (Ψ z) := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact gm φ ⟨f, (b f a).1, a⟩
  choose R hR using fun i j => gw _ _ ((ri4 j).2 (V i) 1 _ one_pos (zo i) rfl).1
  choose G hG using fun j k => gm _ (gj (η j) _ (xO k))
  obtain ⟨d, hd⟩ := gw 0 _ (w0 _ (sub_mem ((wa p Y S O hh x fr ch).1 (x i₀)) (one_mem _)))
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [(ri4 i₀).1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o v => x0 ((ow z o).2 _ (xO i₀) (sub_eq_zero.1 v))
  have kk := fun z => koszulCocycle_isCocycle_and_comp_eq_koszulVector x i₀ qe3 (Ψ z).2.1
  have t0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, T ((Ψ z).1 - 1) u = 0 := fun z o u m => by rw [hT.ex l ζ z _ hl ⟨μ, tζ⟩ o (hΨ z o) u m, kl u m, mul_zero]
  have F := fun z o i => isLinearForm_eval_and_eval_comp A fr.1 ch (bz z o i) (Ψ z).2.1 hT (t0 z o)
  have sm := fun z (w : Fin r → ℂ_[p]) => cocycle_sum_and_linearForm_map_sum Finset.univ w (Ψ z).2.1 fun j => (kk z (η j)).1
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => π z0 (R i (η j))) fun w o => by
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) (sm z0 w).1 fun i => ((sm z0 w).2 _ (F z0 z2 i).1).trans (by
      simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, hR, Pi.zero_apply] using congrFun o i)
    refine q2_inj en (d := (Ψ z0).1 ∘ x - 1) (d0 z0 z2) b (funext fun k => .trans ?_ (e _ (xO k)))
    simp only [← fun j => (kk z0 j).2, Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  let P : Matrix (Fin r) (Fin r) 𝒮 := .of fun i j => R (ι i) (η j)
  let M : Matrix (Fin r) (Fin r) 𝒮 := .of fun i j => sy (R (ι i)) (G j)
  have D0 : P.det.1.1 ≠ 0 := fun e => hι (((π z0).map_det P).symm.trans (π0 _ e z0 z2))
  have hM : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i j, π z (M i j) = π z d * A.bz (Ψ z).1 (T (kc O x i₀ (Ψ z).1 (η j))) (V (ι i)) := fun z o i j => by
    rw [hd]
    refine Eq.trans ?_ (ri2 _ _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT (kk z _).1 (t0 z o)) (bz z o _)).symm
    simp only [M, Matrix.of_apply, sy, map_sum, map_sub, map_mul, hR, hG, Function.comp_apply]
  have xp : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ c (w : Fin r → ℂ_[p]), (∀ Λ, p3F O (Ψ z).1 Λ → Λ c = ∑ j, Λ (kc O x i₀ (Ψ z).1 (η j)) * w j) → ∀ i, A.bz (Ψ z).1 c (V (ι i)) = ∑ j, π z (P i j) * w j ∧
      π z d * A.bz (Ψ z).1 (T c) (V (ι i)) = ∑ j, π z (M i j) * w j := fun z o c w e i =>
    ⟨(e _ (F z o _).1).trans (by simp only [P, Matrix.of_apply, hR]), by simp only [e _ (F z o _).2, hM z o, Finset.mul_sum, mul_assoc]⟩
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tζ
  obtain ⟨n1, -, n2⟩ := (gl p X hp Y.Q A tg).2.2.1 N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have off : ∀ b ≠ a, ((M * P.adjugate) a b).1.1 = 0 := fun b ab => by_contra fun f0 => by
    refine (k2_ind l1 hp (V (ι a)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1)
      (mul_mem (Subring.subset_closure fun ρ => ⟨1, fun _ => ⟨0, L.zero_mem⟩, fun _ => .X, |ρ|, fun _ k => by
        rw [coeff_X]; split_ifs with o <;> simp [o, le_abs_self], by simp [expSeries_zero₃]⟩ : PowerSeries.X ∈ _) ((M * P.adjugate) a b).2.2) (P.det * d).2.2 (mul_ne_zero X_ne_zero f0)
      (mul_ne_zero D0 fun e => d0 z0 z2 ((hd z0).symm.trans (π0 _ e z0 z2))) (fun s => l (q s (ι a)) + -l (q s (ι b)))
      (nearOne_mono (nearOne_and (nearOne_and (nearOne_and n0 n1) (nearOne_and wv.2 (k2_root X μ))) (nearOne_and ei (nearOne_forall fun i => n2 (V i)))) ?_)).elim fun c ⟨o, e⟩ => ?_
    swap
    · refine ab ((lf.key (ι ∘ ![a, b, a, a]) c o (nearOne_mono e fun s y g v => ?_)).elim (fun a => (iι a.1).symm) fun a => iι a.2)
      rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, ← sub_eq_add_neg]
      exact sub_add_cancel _ _
    rintro s ⟨⟨⟨st, κ, Γ, a1⟩, a2, a3⟩, a4, a5⟩
    replace a2 : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [a2 κ Γ u o, pow_one]; rfl
    have kO := ch κ Γ.1
    have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) Γ.1
    choose g g1 g2 using a5
    have g3 : ∀ i, g i ∈ A.LayerAutomorphismSet O := fun i => ⟨(g1 i).1, NO (g1 i).2⟩
    have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι b))))) (galoisSeries_mem_seriesOnDisc (X.res s) ((M * P.adjugate) a b).2.1)) (P.det * d).2.1)
      (mul_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι a)))) ((M * P.adjugate) a b).2.1) (galoisSeries_mem_seriesOnDisc (X.res s) (P.det * d).2.1)) fun z o => by
        obtain ⟨z', hz⟩ : ∃ z', z' = (X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z) := ⟨_, rfl⟩
        have o' : ‖z'‖ < (p : ℝ)⁻¹ := by rwa [hz, norm_inv_smul_cyclotomicScalar_mul]
        have key : ∀ u ∈ O, (Ψ z).1 (κ u) = X.res s • (Ψ z').1 u := fun u v => by
          rw [hΨ z o _ ((kO u).2 v), hΨ _ o' u v, k2_m, hz, k2_exp, a2 u v, a3 _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a1 u))).1, ζN _ (a1 u), mul_one]
        obtain ⟨c1, c2⟩ := sm z' fun j => π z' (P.adjugate j b)
        generalize ∑ j, π z' (P.adjugate j b) • kc O x i₀ (Ψ z').1 (η j) = c at c1 c2
        replace c2 := xp z' o' c _ c2
        simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, Matrix.mul_adjugate] at c2
        have c3 : NodalCurveWithGroup.IsCharacterCocyclePair O (Ψ z).1 ((galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm) := d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion c1 _) _ ci (ch _ ci)) fun u m => by
          exact (congrArg (Ψ z).1 (κ.apply_symm_apply u)).symm.trans (key _ ((ch _ ci u).2 m))
        have c4 : ∀ u, ((galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm) (κ u) = X.res s • c u := fun u => by simp; rfl
        generalize (galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm = c' at c3 c4
        obtain ⟨α, β, c5⟩ := a4 κ Γ (Ψ z) _ c c' ⟨z, hΨ z o⟩ c1 c3 fun u _ => c4 u
        have k0 : ∀ i, (Ψ z).1 (A.π (g i)) = NormedSpace.exp (z * l (q s i)) := fun i => by rw [hΨ z o _ (g3 i).2, ζN _ (g1 i).2, one_mul, hq s _ _ (g3 i) (g2 i)]
        have k1 := fun i => form_galois_equivariant_cyclotomicScalar A hp fr.1 Γ st (V (ι i)) (g3 _) (g2 _) c1 c3 (fun u m => ⟨key u ((kO u).1 m), c4 u⟩) (bz z o _)
        have k2 : ∀ i ≠ b, A.bz (Ψ z).1 c' (V (ι i)) = 0 := fun i m => (mul_eq_zero.1 ((k1 i).trans (by
          rw [(c2 i).1, Matrix.smul_apply, Matrix.one_apply_ne m, smul_zero, map_zero]; exact map_zero (galoisExtendCompletion _)))).resolve_left
            (mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv c3 (g3 _).2).1))
        have z3 := d1_lin β (cocycle_character_sub_one₂ c3) (Ψ z).2.1
        have k3 := form_galois_equivariant_cyclotomicScalar A hp fr.1 Γ st (V (ι a)) (g3 _) (g2 _) (cocycle_map_of_map_character_sub_one_eq_zero hT c1 (t0 z' o')) (d1_lin _ (cocycle_map_of_map_character_sub_one_eq_zero hT c3 (t0 z o)) (d1_lin α c3 z3))
          (fun u m => ⟨key u ((kO u).1 m), c5 u ((kO u).1 m)⟩) (bz z o _)
        have f := (F z o (ι a)).1
        have f1 := f.2.1 (cyclotomicScalar (X.res s))⁻¹ _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT c3 (t0 z o)) (d1_lin α c3 z3)
        have f2 := f.2.1 α _ _ c3 z3
        have f3 := f.2.1 β _ _ (cocycle_character_sub_one₂ c3) (Ψ z).2.1
        have f4 := f.2.1 1 _ _ (Ψ z).2.1 (Ψ z).2.1
        beta_reduce at f1 f2 f3 f4
        rw [one_smul, add_zero, one_mul, left_eq_add] at f4
        rw [f1, f2, f3, f4, bz z o, k2 a ab.symm, k0, mul_zero, mul_zero, add_zero, add_zero, add_zero] at k3
        obtain ⟨w, hw⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk z) (d0 z o) c3
        replace hw := xp z o _ w hw
        have k4 := p3_mat (M.map (π z)) (P.map (π z)) w a
        rw [Finset.sum_eq_single b (fun i _ m => mul_eq_zero_of_right _ (show (P.map (π z) *ᵥ w) i = 0 from (hw i).1.symm.trans (k2 i m))) (by simp), show (P.map (π z) *ᵥ w) b = _ from (hw b).1.symm,
          show (M.map (π z) *ᵥ w) a = _ from (hw a).2.symm, show (P.map (π z)).det = _ from ((π z).map_det P).symm,
          show (P.map (π z)).adjugate = _ from ((π z).map_adjugate P).symm, RingHom.mapMatrix_apply, ← Matrix.map_mul, Matrix.map_apply] at k4
        have k5 := k1 b
        rw [(c2 b).1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, k0] at k5
        have k6 := congrArg (X.res s • ·) (c2 a).2
        simp only [k2_m] at k6
        have k7 := mul_inv_cancel₀ (cyclotomicScalar_ne_zero (X.res s))
        change cyclotomicScalar (X.res s) * NormedSpace.exp _ * X.res s • π _ _ * π z (P.det * d) = NormedSpace.exp _ * π z _ * X.res s • π _ (P.det * d)
        rw [← hz, map_mul, map_mul, k2_m, ← k6, ← k5, ← k3]
        generalize X.res s • π z' d = t
        linear_combination (-cyclotomicScalar (X.res s) * NormedSpace.exp (z * l (q s (ι a))) * NormedSpace.exp (z * l (q s (ι b))) * t) * k4 +
          (cyclotomicScalar (X.res s) * NormedSpace.exp (z * l (q s (ι a))) * NormedSpace.exp (z * l (q s (ι b))) * t * π z P.det * π z d * A.bz (Ψ z).1 (T c') (V (ι a))) * k7
    have gX : ga (X.res s) PowerSeries.X = C (cyclotomicScalar (X.res s)) * PowerSeries.X := by rw [k2_gh, RingHom.comp_apply, map_X, rescale_X]
    have he := expSeries_neg_mul (l (q s (ι b)))
    simp only [Prod.fst_mul] at y
    rw [show ∀ f, ga (X.res s) (PowerSeries.X * f) = ga (X.res s) PowerSeries.X * ga (X.res s) f from map_mul (seriesGaloisRingEquiv _) _, gX, expSeries_add₂]
    change _ * ga _ ((M * P.adjugate) a b).1.1 * (P.det * d).1.1 = _ * (_ * ((M * P.adjugate) a b).1.1) * ga _ (P.det * d).1.1
    linear_combination PowerSeries.X * ex (-l (q s (ι b))) * y - (C (cyclotomicScalar (X.res s)) * PowerSeries.X * ga (X.res s) ((M * P.adjugate) a b).1.1 * (P.det * d).1.1) * he
  have o : ‖(0 : ℂ_[p])‖ < (p : ℝ)⁻¹ := by simpa using k2_p0 (p := p)
  have mi : ∀ j k, π 0 (M a j) * π 0 (P a k) = π 0 (M a k) * π 0 (P a j) := fun j k => by
    let φ : 𝒮 →+* ℂ_[p]⟦X⟧ := (RingHom.fst _ _).comp 𝒮.subtype
    have e : ∀ j, φ ((M * P.adjugate) a a) * φ (P a j) = φ P.det * φ (M a j) := fun j => by
      have := congrArg φ (p3_mat M P (Pi.single j 1) a)
      rwa [map_sum, Finset.sum_eq_single a (fun i _ m => by rw [map_mul]; exact mul_eq_zero_of_left (off i m) _) (by simp), map_mul, map_mul, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    refine π0 _ (mul_left_cancel₀ D0 (?_ : φ _ * φ _ = _)) 0 o
    rw [map_sub, map_mul, map_mul]
    linear_combination φ (P a j) * e k - φ (P a k) * e j
  rw [← Ψ0 0 rfl] at zc bc ⊢
  obtain ⟨w, hw⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk 0) (d0 0 o) zc
  obtain ⟨w', hw'⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk 0) (d0 0 o) (cocycle_map_of_map_character_sub_one_eq_zero hT zc (t0 0 o))
  replace hw := xp 0 o _ w hw a
  replace hw' := xp 0 o _ w' hw' a
  refine ⟨ι a, mul_self_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (hd 0 ▸ d0 0 o : π 0 d ≠ 0))⟩
  rw [← mul_assoc, hw.2, hw'.1]
  refine Eq.trans ?_ (mul_eq_zero_of_right (∑ j, π 0 (M a j) * w' j) (hw.1.symm.trans (congrFun bc _)))
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by linear_combination w j * w' k * mi j k
end ProPGrothendieck.HyperbolicCurves

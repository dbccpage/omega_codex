import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.LogarithmEstimates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
set_option maxHeartbeats 800000 in
theorem d4_leaf (wa : AnalyticFunctionConvergence) (gl : GaloisActionAndLayers) (l1 : L1) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} (S : Unit) {O : Subgroup Y.Q} {r : ℕ} {x : GeneratorIndex₄ r → Y.Q}
    (fr : Y.IsOpenFreeProPBasis O x) (ch : SubgroupLayerCondition O) (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) {i₀ : GeneratorIndex₄ r} (a : Fin r) (ζ : CharacterSpace₂ p O) {μ : ℕ} (tζ : ∀ u ∈ O, ζ.1 u ^ p ^ μ = 1) (x0 : ζ.1 (x i₀) ≠ 1)
    {l : Y.Q → ℂ_[p]} {n : ℕ} {V : Fin n → A.P} (lf : A.StableLineWithZeros O l V) {T} (hT : p3O O T) (gj : ∀ j, ∀ u ∈ O, ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ => T (kc O x i₀ ψ.1 j) u) f) (kl : ∀ u ∈ O, T l u = 0)
    (ei : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ (ψ' : CharacterSpace₂ p O) ψ c c', (∃ z, ∀ u ∈ O, ψ'.1 u = ζ.1 u * NormedSpace.exp (z * l u)) → NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → NodalCurveWithGroup.IsCharacterCocyclePair O ψ'.1 c' → (∀ u ∈ O, c' (κ u) = X.res s • c u) →
      ∃ α β : ℂ_[p], ∀ u ∈ O, ((cyclotomicScalar (X.res s))⁻¹ • T c' + (α • c' + (β • (ψ'.1 - 1) + 0))) (κ u) = X.res s • T c u)
    {c : Y.Q → ℂ_[p]} (zc : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) (bc : A.bz ζ.1 c = 0) : ∃ k, A.bz ζ.1 (T c) (V k) = 0 := by
  have hp := Y.odd
  obtain ⟨η, hη⟩ : ∃ η, η = i₀.succAbove := ⟨_, rfl⟩
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Y S O r x fr ch).2 l hl
  have ri2 := (rowsStatement_holds p X hp _ A O r x (syF fr).1 (syF fr).2).2.1
  have ri4 := (rowsStatement_holds p X hp _ A O r x (syF fr).1 (syF fr).2).2.2.2 l hl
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
  choose R hR using fun i j => gw _ (fun ψ => A.bz ψ.1 (kc O x i₀ ψ.1 j) (V i)) (ri4.2 (V i) 1 j one_pos (zo i))
  choose G hG using fun j k => gm _ (gj (η j) _ (xO k))
  obtain ⟨d, hd⟩ := gw 0 _ (w0 _ (sub_mem ((wa p Y S O r x fr ch).1 (x i₀)) (one_mem _)))
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [ri4.1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o v => x0 ((ow z o).2 _ (xO i₀) (sub_eq_zero.1 v))
  have kk : ∀ z j, NodalCurveWithGroup.IsCharacterCocyclePair O (Ψ z).1 (kc O x i₀ (Ψ z).1 j) ∧ kc O x i₀ (Ψ z).1 j ∘ x = Pi.single j 1 := fun z j => cocycle_extension_spec (syF fr).2 (Ψ z).2.1 _
  have t0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, T ((Ψ z).1 - 1) u = 0 := fun z o u m => by rw [hT.ex l ζ z _ hl ⟨μ, tζ⟩ o (hΨ z o) u m, kl u m, mul_zero]
  have F := fun z o i => formValue_functional_of_formValue_eq_zero A fr.1 ch (bz z o i) (Ψ z).2.1 hT (t0 z o)
  have sm := fun z (w : Fin r → ℂ_[p]) => cocycle_sum_smul_and_functional_sum Finset.univ w (Ψ z).2.1 fun j => (kk z (η j)).1
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => π z0 (R i (η j))) fun w o => by
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) (sm z0 w).1 fun i => ((sm z0 w).2 _ (F z0 z2 i).1).trans (by
      simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, hR, Pi.zero_apply] using congrFun o i)
    have q : ∀ j k, kc O x i₀ (Ψ z0).1 j (x k) = Pi.single (M := fun _ => ℂ_[p]) j 1 k := fun j => congrFun (kk z0 j).2
    have b0 : b = 0 := by simpa [q, hη, Pi.single_apply, d0 z0 z2] using e _ (xO i₀)
    exact funext fun k => by simpa [q, hη, Pi.single_apply, b0] using e _ (xO (η k))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  let P : Matrix (Fin r) (Fin r) 𝒮 := .of fun i j => R (ι i) (η j)
  let M : Matrix (Fin r) (Fin r) 𝒮 := .of fun i j => d * (R (ι i) ⬝ᵥ G j)
  have D0 : P.det.1.1 ≠ 0 := fun e => hι (((π z0).map_det P).symm.trans (π0 _ e z0 z2))
  have hM : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i j, π z (M i j) = π z d * A.bz (Ψ z).1 (T (kc O x i₀ (Ψ z).1 (η j))) (V (ι i)) := fun z o i j => by
    rw [ri2 _ _ _ (cocycle_map_of_map_character_sub_one_eq_zero hT (kk z _).1 (t0 z o))]
    simp only [M, Matrix.of_apply, dotProduct, map_sum, map_mul, hR, hG, Function.comp_apply]
    rfl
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
        obtain ⟨w, hw⟩ := hη ▸ exists_functional_eq_sum_basis_cocycles fr (kk z) (d0 z o) c3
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
  obtain ⟨w, hw⟩ := hη ▸ exists_functional_eq_sum_basis_cocycles fr (kk 0) (d0 0 o) zc
  obtain ⟨w', hw'⟩ := hη ▸ exists_functional_eq_sum_basis_cocycles fr (kk 0) (d0 0 o) (cocycle_map_of_map_character_sub_one_eq_zero hT zc (t0 0 o))
  replace hw := xp 0 o _ w hw a
  replace hw' := xp 0 o _ w' hw' a
  refine ⟨ι a, mul_self_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (hd 0 ▸ d0 0 o : π 0 d ≠ 0))⟩
  rw [← mul_assoc, hw.2, hw'.1]
  refine Eq.trans ?_ (mul_eq_zero_of_right (∑ j, π 0 (M a j) * w' j) (hw.1.symm.trans (congrFun bc _)))
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by linear_combination w j * w' k * mi j k
theorem cf {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {O h x} (fr : Y.IsOpenFreeProPBasis O (h := h) x) (A : Cu X Y.Q) {ζ : CharacterSpace₂ p O} (t : Tr ζ) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) : IsSumOfFunctionValues _ A.t A.B (A.bz ζ.1 c) := by
  obtain ⟨-, r2, r3, -⟩ := rowsStatement_holds p X Y.odd _ A O h x (syF fr).1 (syF fr).2
  choose n a G H using fun j => r3 ζ j t
  refine isValueCombination_of_sum_eval (I := Σ j, Fin (n j)) (fun i => c (x i.1) * a i.1 i.2) (fun i => G i.1 i.2) fun V => ⟨fun i => (H _ V).1 _, ?_⟩
  rw [r2 _ _ V z, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => by rw [show A.yv O x ζ.1 V j = _ from (H j V).2, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Function.comp_apply]; ring
theorem d4_p3 {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : rfG p} (St' : Unit) (St₀ : Unit) {O h x} (fr : Y.IsOpenFreeProPBasis O (h := h) x) (ch : SubgroupLayerCondition O) {O₀ h₀ x₀} (fr₀ : Y₀.IsOpenFreeProPBasis O₀ (h := h₀) x₀) (ch₀ : SubgroupLayerCondition O₀)
    (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (A₀ : Cu X Y₀.Q) (tg₀ : A₀.IsProPGroupOfCurve₂) (ky : CurveLayerCondition A O) {D : CharacterSpace₂ p O → Prop} (hD : ∀ ζ ψ l z, D ζ → A.HasWeight₂ O 1 l → (∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u)) → D ψ)
    {S₀ : Set X.Ω} (f₀ : S₀.Finite) (sm : ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∃ μ κ, A₀.IsCompatibleAutomorphismPair s μ ∧ A.IsCompatibleAutomorphismPair s κ ∧ ActsTriviallyOnFrattiniQuotient p O₀ μ ∧ ActsTriviallyOnFrattiniQuotient p O κ) (sc : ∀ θ : MulAut Y₀.Q × MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ θ.support, ∃ s ∈ X.PointwiseFixingSubgroup S₀, A₀.IsCompatibleAutomorphismPair s k.1 ∧ A.IsCompatibleAutomorphismPair s k.2) →
      (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O₀ 1 l → ∀ u ∈ O₀, lw (θ.mapDomain Prod.fst) l u = 0) → ∀ ψ, D ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (lw (θ.mapDomain Prod.snd) c - a • c)) :
    ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ (ζ : CharacterSpace₂ p O) c, D ζ → IsNontrivialFiniteOrder ζ → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (lg κ c) ∧ A.bz ζ.1 (lg κ c) = 0 := by
  classical
  obtain ⟨-, -, -, -, tt, -, ga, we⟩ := j_B
  have qe := characterDiscCoordinates_holds
  have wa := analyticFunctionConvergence_holds
  have p1 := j_p1
  have hp := Y.odd
  obtain ⟨-, uq, gN, -⟩ := ga p X hp Y.Q A tg
  obtain ⟨-, uq₀, -⟩ := ga p X hp Y₀.Q A₀ tg₀
  let 𝒦 : Set (MulAut Y₀.Q × MulAut Y.Q) := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S₀, A₀.IsCompatibleAutomorphismPair s κ.1 ∧ A.IsCompatibleAutomorphismPair s κ.2}
  have sK : ∀ κ ∈ 𝒦, ActsTriviallyOnFrattiniQuotient p O₀ κ.1 ∧ ActsTriviallyOnFrattiniQuotient p O κ.2 := fun κ ⟨s, m, g⟩ => let ⟨_, _, a, b, c, d⟩ := sm s m; ⟨uq₀ _ _ _ a g.1 ▸ c, uq _ _ _ b g.2 ▸ d⟩
  have cK := fun κ m => And.intro (quotientsConvergeUniformly_of_small₂ qe p1 St₀ fr₀ ch₀ (sK κ m).1) (quotientsConvergeUniformly_of_small₂ qe p1 St' fr ch (sK κ m).2)
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = Submodule.span ℂ_[p] (Prod.map (lg (p := p)) (lg (p := p)) '' 𝒦) := ⟨_, rfl⟩
  have pj := fun T (m : T ∈ 𝒮) => Submodule.apply_mem_span_image_of_mem_span (LinearMap.snd ℂ_[p] _ _) (h𝒮 ▸ m)
  have op : ∀ T ∈ 𝒮, p3O O T.2 := fun T m => condition_of_mem_span_operators (by rintro _ ⟨_, ⟨κ, m, rfl⟩, rfl⟩; exact p3_op hp ch (cK κ m).2) _ (pj T m)
  have op₀ : ∀ T ∈ 𝒮, p3O O₀ T.1 := fun T m => condition_of_mem_span_operators (by rintro _ ⟨_, ⟨κ, m, rfl⟩, rfl⟩; exact p3_op hp ch₀ (cK κ m).1) _
    (Submodule.apply_mem_span_image_of_mem_span (LinearMap.fst ℂ_[p] _ _) (h𝒮 ▸ m))
  have cj : ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ T ∈ 𝒮, ∃ T' ∈ 𝒮, (∃ ν, A₀.IsCompatibleAutomorphismPair s ν ∧ isConjugateOperator O₀ ν (X.res s) T.1 T'.1) ∧ isConjugateOperator O κ (X.res s) T.2 T'.2 := fun s m κ g T n => by
    obtain ⟨ν, -, g', -⟩ := sm s m
    obtain ⟨T', n', a, b⟩ := exists_isConjugateOperator_mem_span (κ := (ν, κ)) (K := 𝒦) ch₀ ch (fun μ n => ⟨(cK μ n).1, (cK μ n).2, let ⟨_, a, b⟩ := n
      ⟨_, mul_mem (mul_mem m a) (inv_mem m), galois_action_graph_mul (galois_action_graph_mul g' b.1) (galois_action_graph_inv g'), galois_action_graph_mul (galois_action_graph_mul g b.2) (galois_action_graph_inv g)⟩⟩) (X.res s) T (h𝒮 ▸ n)
    exact ⟨T', h𝒮 ▸ n', ⟨ν, g', a⟩, b⟩
  replace sc : ∀ T ∈ 𝒮, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O₀ 1 l → ∀ u ∈ O₀, T.1 l u = 0) → ∀ ψ, D ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (T.2 c - a • c) := fun T m => by
    obtain ⟨θ, n, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (h𝒮 ▸ m)
    have e : ∀ {Q : Type} [Group Q] (θ : MulAut Q →₀ ℂ_[p]), Finsupp.linearCombination ℂ_[p] lg θ = lw θ := fun θ => funext fun f => by simp [Finsupp.linearCombination_apply, lw, Finsupp.sum]
    have := sc θ n
    rw [← e, ← e, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain] at this
    rw [show (Finsupp.linearCombination ℂ_[p] (Prod.map lg lg) θ).1 = _ from Finsupp.apply_linearCombination _ (LinearMap.fst _ _ _) _ θ,
      show (Finsupp.linearCombination ℂ_[p] (Prod.map lg lg) θ).2 = _ from Finsupp.apply_linearCombination _ (LinearMap.snd _ _ _) _ θ]
    exact this
  intro s₀ m₀ κ₀ g₀ ζ c₀ dζ ⟨⟨μ, tr⟩, u₀, mu, nu⟩ z₀ b₀
  obtain ⟨T₁, T₀, e₀⟩ : ∃ T ∈ 𝒮, T.2 = lg κ₀ := let ⟨ν, _, g, _⟩ := sm s₀ m₀; ⟨_, h𝒮.ge <| Submodule.subset_span ⟨(ν, κ₀), ⟨_, m₀, g, g₀⟩, rfl⟩, rfl⟩
  rw [← e₀]
  have zT : ∀ T ∈ 𝒮, ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (T.2 c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by
    rw [(op T m).ex 0 ζ 0 _ ⟨d1_zero O, by simp⟩ ⟨μ, tr⟩ (by simpa using k2_p0 (p := p)) (by simp) u n, mul_zero, zero_mul]
  have z1 : ∀ T ∈ 𝒮, ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → NodalCurveWithGroup.IsCharacterCocyclePair O 1 (T.2 c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by rw [sub_self, p3_z0 (op T m) n]
  refine ⟨zT _ T₀ z₀, ?_⟩
  obtain ⟨i₀, x0⟩ : ∃ i, ζ.1 (x i) ≠ 1 := Function.ne_iff.1 fun e => nu ((uqS fr _ _ _ _ ζ.2.1 (d1_zero O) e).1 mu)
  let a₀ : Fin h := ⟨0, (syF fr).1⟩
  have sy : ∀ {κ : MulAut Y.Q}, Continuous κ → Continuous κ.symm := fun {κ} h => h.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tr
  obtain ⟨K, le, chK⟩ := (gN N).2.1
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => ⟨NO (le h), ζN u (le h)⟩
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  obtain ⟨I, _, k, E, hk, E1, E2, E3, E4, -⟩ := exists_weight_basis co_holds we hp A tg ⟨⟨O, fr.1⟩, normal_of_ch ch⟩
  obtain ⟨J, _, k', F, hk', -, F2, -, F4, F5⟩ := exists_weight_basis co_holds we hp A tg ⟨K, normal_of_ch chK⟩
  obtain ⟨I₀, _, k₀, G, -, G1, G2, -, G4, -⟩ := exists_weight_basis co_holds we hp A₀ tg₀ ⟨⟨O₀, fr₀.1⟩, normal_of_ch ch₀⟩
  replace F5 := fun c a => F5 ζ.1 c a fun u h => (hK u h).2
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and E4 G4) F4) (gN N).1) (nearOne_and (k2_root X μ) ⟨S₀, f₀, fun _ m => m⟩)
  obtain ⟨U, hU⟩ := p3_op' hp A.mp.rc.1 fS
  have z0 : ∀ σ : padicAbsGaloisGroup p, σ • (0 : ℂ_[p]) = 0 := fun σ => map_zero (galoisExtendCompletion σ)
  have ex := fun T m => d4_ex ch E1 (op T m)
  obtain ⟨a, ha⟩ := F2 _ (zK z₀)
  refine (weightedGaloisAction_eigenvector_induction tt hp U k' (W := fun a => (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, F a u = c u) ∧ ∀ j, k' j ≠ 0 → a j = 0)
    (Φ := fun a => ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ (∀ u ∈ K, F a u = c u) ∧ ∀ b, (∀ u ∈ K, F b u = T₁.2 c u) → ∀ j, k' j ≠ 0 → b j = 0)
    (fun t v v' ⟨⟨c, z, e⟩, o⟩ ⟨⟨c', z', e'⟩, o'⟩ => ⟨⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m]⟩, fun j n => by simp [o j n, o' j n]⟩) ?_
    ⟨0, ζ.2.1, by simp, fun b e => (F5 _ b e).1 ((F5 _ 0 fun u m => by simp [p3_z0 (op _ T₀) (hK u m).1]).2 fun _ _ => rfl)⟩ ?_ ?_ a ⟨⟨_, z₀, ha⟩, (F5 _ _ ha).1 b₀⟩).elim fun c ⟨z, e, b⟩ => ?_
  rotate_right
  · obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z₀))
    exact (F5 _ _ hd).2 (b d fun u m => (hd u m).trans ((op _ T₀).cg _ chK _ _ (fun u m => (ha u m).symm.trans (e u m)) m))
  · rintro σ m' v ⟨⟨c, z, e⟩, o⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨⟨-, a⟩, κ, g, b⟩, d, -⟩ := hS s m
    refine ⟨⟨_, d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z (X.res s)) _ (sy g.1) (ch _ (sy g.1))) fun u n => ?_, fun u n => ?_⟩, fun j n => by rw [weightedGaloisAction, o j n, z0, mul_zero]⟩
    · have n' := (ch _ (sy g.1) u).2 n
      have := (ζ.2.1.2.2.2 _ n' _ (NO (b (κ.symm u)))).1
      rw [ζN _ (b _), mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      exact this.trans (d _ (tr _ n')).symm
    · have n' := (chK _ (sy g.1) u).2 n
      have := a κ g v _ n'
      rwa [κ.apply_symm_apply, e _ n'] at this
  · rintro t v v' ⟨c, z, e, o⟩ ⟨c', z', e', o'⟩
    refine ⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m], fun b q => (F5 _ b q).1 ?_⟩
    obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z))
    obtain ⟨d', hd'⟩ := F2 _ (zK (zT _ T₀ z'))
    exact (F5 _ (t • d + d') fun u m => by simp [hd u m, hd' u m, (op _ T₀).lin _ _ _ t z z' u (hK u m).1]).2 fun j n => by simp [o d hd j n, o' d' hd' j n]
  rintro a j ⟨⟨c, z, e⟩, o⟩ a1 ei -
  rw [show k' j = 0 from by_contra fun n => one_ne_zero (a1.symm.trans (o j n))] at ei
  refine ⟨c, z, e, fun b hb => ?_⟩
  let w : ((I × I) ⊕ (I₀ × I₀)) ⊕ J → ℤ := Sum.elim (Sum.elim (fun i => k i.2 - k i.1) fun i => k₀ i.2 - k₀ i.1) k'
  let Rp := fun (v : ((I × I) ⊕ (I₀ × I₀)) ⊕ J → ℂ_[p]) (T : ((Y₀.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]) × ((Y.Q → ℂ_[p]) → Y.Q → ℂ_[p])) => ((∀ i, ∀ u ∈ O, E (fun i' => v (.inl (.inl (i, i')))) u = T.2 (E (Pi.single i 1)) u) ∧
    ∀ i, ∀ u ∈ O₀, G (fun i' => v (.inl (.inr (i, i')))) u = T.1 (G (Pi.single i 1)) u) ∧ ∀ u ∈ K, F (fun j => v (.inr j)) u = T.2 c u
  have st : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ v T, ∀ T' ∈ 𝒮, Rp v T → (∃ ν, A₀.IsCompatibleAutomorphismPair s ν ∧ isConjugateOperator O₀ ν (X.res s) T.1 T'.1) ∧ isConjugateOperator O κ (X.res s) T.2 T'.2 → Rp (weightedGaloisAction w (X.res s) v) T' := fun s m κ g v T T' n q ⟨⟨ν, g', H'⟩, H⟩ => by
    obtain ⟨⟨⟨⟨a1, a0⟩, a2⟩, -⟩, -⟩ := hS s m
    refine ⟨⟨weightedGaloisAction_row_eq_of_isConjugateOperator ch E1 (op _ n) (sy g.1) (a1 κ g) (v := fun i => v (.inl (.inl i))) q.1.1 H,
      weightedGaloisAction_row_eq_of_isConjugateOperator ch₀ G1 (op₀ _ n) (galois_action_graph_inv g').1 (a0 ν g') (v := fun i => v (.inl (.inr i))) q.1.2 H'⟩, fun u o => ?_⟩
    · have o' := (chK _ (sy g.1) u).2 o
      have := H _ _ (fun u => X.res s • c (κ.symm u)) z (fun u _ => by rw [κ.symm_apply_apply]) _ (hK _ o').1
      rw [← q.2 _ o', ← a2 κ g _ _ o', κ.apply_symm_apply] at this
      refine this.symm.trans ((op _ n).cg _ chK _ _ (fun u o => ?_) o)
      have o' := (chK _ (sy g.1) u).2 o
      rw [← e _ o', ← a2 κ g _ _ o', κ.apply_symm_apply, ei _ ((hU _).2 ⟨s, m, rfl⟩), zpow_zero, one_smul, e u o]
  have ln : ∀ (t : ℂ_[p]) v v' T T', Rp v T → Rp v' T' → Rp (t • v + v') (t • T + T') := fun t v v' T T' q q' =>
    ⟨⟨fun i u m => (congrFun ((E.map_add (t • _) _).trans (congrArg (· + _) (E.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.1.1 i u m) (q'.1.1 i u m)),
      fun i u m => (congrFun ((G.map_add (t • _) _).trans (congrArg (· + _) (G.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.1.2 i u m) (q'.1.2 i u m))⟩,
      fun u m => (congrFun ((F.map_add (t • _) _).trans (congrArg (· + _) (F.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.2 u m) (q'.2 u m))⟩
  choose M hM using fun i => E2 _ (z1 _ T₀ (E1 (Pi.single i 1)))
  choose M₀ hM₀ using fun i => G2 _ (cocycle_map_of_map_character_sub_one_eq_zero (op₀ _ T₀) (G1 (Pi.single i 1)) fun u n => by rw [sub_self, p3_z0 (op₀ _ T₀) n])
  refine weightedGaloisAction_eigenvector_induction tt hp U w (W := fun v => ∃ T ∈ 𝒮, Rp v T) (Φ := fun v => ∀ j, k' j ≠ 0 → v (.inr j) = 0)
    (fun t v v' ⟨T, m, q⟩ ⟨T', m', q'⟩ => ⟨_, add_mem (Submodule.smul_mem _ t m) m', ln t _ _ _ _ q q'⟩) ?_ (fun _ _ => rfl) (fun t v v' o o' j n => by simp [o j n, o' j n]) ?_
    (Sum.elim (Sum.elim (fun i => M i.1 i.2) fun i => M₀ i.1 i.2) b) ⟨_, T₀, ⟨hM, hM₀⟩, hb⟩
  · rintro σ m' v ⟨T, n, q⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨-, κ, g, -⟩, -, d⟩ := hS s m
    obtain ⟨T', n', H⟩ := cj s d κ g T n
    exact ⟨T', n', st s m κ g v T T' n' q H⟩
  rintro v j ⟨T, n, q⟩ - ev wt
  by_cases j1 : w j = -1
  swap
  · exact fun i y => wt _ fun y' => j1 (y'.symm.trans ((hk' i).resolve_left y))
  rw [j1] at ev wt
  refine (F5 _ _ q.2).1 ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (cf fr A ⟨μ, tr⟩ (zT _ n z)) fun fi => ?_)
  obtain ⟨l, m, V, lf, hV⟩ := ky _ (preimage_mem_comap fi.compl_mem_cofinite)
  refine (d4_leaf wa ga j_l1 St' fr ch A tg a₀ ζ tr x0 lf (op T n) (fun j u o => exists_isGermAt_of_mem_span₂ lf.hb.1 ζ (fun ψ => kc O x i₀ ψ.1 j) u (by
    rintro _ ⟨_, ⟨κ, y, rfl⟩, rfl⟩
    exact (p1 p Y St' O h x fr ch κ.2 (sK κ y).2).1 l i₀ j lf.hb.1 u o ζ ⟨μ, tr⟩) _ (pj T n)) (fun u o => ?_) ⟨S, fS, fun s m κ g ψ' ψ c c' ⟨t, dψ⟩ z z' y => ?_⟩ z ((F5 _ _ e).2 o)).elim fun i hi => hV i ⟨_, hi, rfl⟩
  · obtain ⟨d, hd⟩ := E2 _ lf.hb.1.1
    obtain ⟨S', fS', hS'⟩ := nearOne_and (nearOne_and E4 (gN N).1) lf.hb.2.1.2
    obtain ⟨U', hU'⟩ := p3_op' hp A.mp.rc.1 fS'
    rw [ex T n l d hd u o]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.2 ((hk i).imp (fun y => (tt p U' _ hp).1 (-1) (fun σ m' => ?_) (by simp)) fun y => ?_)
    · obtain ⟨s, m, rfl⟩ := (hU' σ).1 m'
      obtain ⟨⟨a1, κ, g, -⟩, a2⟩ := hS' s m
      have := congrFun (E3 (cyclotomicScalar (X.res s) • weightedGaloisAction k (X.res s) d - d) fun u o => by
        have o' := (ch _ (sy g.1) u).2 o
        have b1 := a1 κ g d _ o'
        have b2 := a2 κ g _ o'
        rw [κ.apply_symm_apply] at b1 b2
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, b1, hd _ o, hd _ o', b2, pow_one]
        exact sub_self _) i
      rw [Pi.sub_apply, Pi.smul_apply, weightedGaloisAction, y, zpow_zero, one_mul, Pi.zero_apply, sub_eq_zero] at this
      rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (cyclotomicScalar_ne_zero _)]
      exact this
    · rw [← q.1.1 i u o, show (fun i' => v (.inl (.inl (i, i')))) = 0 from funext fun i' => wt _ (by rcases hk i' with t | t <;> simp [w, t, y]), map_zero]
      rfl
  · obtain ⟨T', n', H⟩ := cj s (hS s m).2.2 κ g T n
    have q' := ln (-(cyclotomicScalar (X.res s))⁻¹) _ _ _ _ q (st s m κ g v T T' n' q H)
    have n'' := add_mem (Submodule.smul_mem _ (-(cyclotomicScalar (X.res s))⁻¹) n) n'
    rw [ev _ ((hU _).2 ⟨s, m, rfl⟩), zpow_neg_one, neg_smul _ v, neg_add_cancel] at q'
    obtain ⟨α, hα⟩ := sc _ n'' (fun l y u o => by
      obtain ⟨d, hd⟩ := G2 _ y
      rw [d4_ex ch₀ G1 (op₀ _ n'') l d hd u o]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((q'.1.2 i u o).symm.trans (congrFun G.map_zero u))) ψ' (hD ζ _ l t dζ lf.hb.2.1 dψ)
    obtain ⟨β, hβ⟩ := hα c' z'
    refine ⟨α, β, fun u o => ?_⟩
    have := hβ _ ((ch κ g.1 u).2 o)
    rw [← H.2 ψ c c' z y u o]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, Prod.snd_add, Prod.smul_snd] at this ⊢
    linear_combination -this
end ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves

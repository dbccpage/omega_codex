import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.TwistedCorner

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem exists_rows_det_ne_zero_including_zero {D : Type} [CommRing D] [IsDomain D] {n r : ℕ} (R : Fin (n + 1) → Fin r → D) (ι : Fin r → Fin (n + 1)) (h : (Matrix.of fun i => R (ι i)).det ≠ 0) :
    ∃ ι : Fin r → Fin (n + 1), (Matrix.of fun i => R (ι i)).det ≠ 0 ∧ (R 0 = 0 ∨ ∃ a, ι a = 0) := by
  by_cases o : ∃ b, ((Matrix.of fun i => R (ι i)).updateRow b (R 0)).det ≠ 0
  · obtain ⟨b, o⟩ := o
    refine ⟨Function.update ι b 0, ?_, .inr ⟨b, Function.update_self ..⟩⟩
    convert o using 2
    ext i j
    by_cases e : i = b <;> simp [e]
  push Not at o
  have := (Matrix.of fun i => R (ι i))ᵀ.mulVec_cramer (R 0)
  rw [show Matrix.cramer _ (R 0) = 0 from funext fun b => (Matrix.cramer_transpose_apply ..).trans (o b), Matrix.mulVec_zero, Matrix.det_transpose] at this
  exact ⟨ι, h, .inl ((smul_eq_zero.1 this.symm).resolve_left h)⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {hh r : ℕ} {x : Ix hh → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {i₀ : Ix hh}
  {l : Y.Q → ℂ_[p]} {n : ℕ} {V : Fin (n + 1) → A.P} (lp : A.HasDistinguishingStableLine l V) {Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Y.Q)} (hΨ : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u))
theorem characteristic_top_surfaceGroup : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
theorem row_functional_of_form_coboundary_eq_zero {ψ : Y.Q → ℂ_[p]} {W : A.P} (b : A.bz ψ (ψ - 1) W = 0) : p3F ⊤ ψ (A.bz ψ · W) :=
  ⟨fun c c' _ e => by rw [show c = c' from funext fun u => e trivial], fun a _ _ z z' => twistedForm_smul_add A Y.odd W a z z', b⟩
variable (Y) in
def trivialSurfaceCharacter : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, d1_zero _, fun _ o => (o trivial).elim⟩
include hΨ in
theorem exists_series_pair_of_isGermAt {φ : CharacterSpace₂ p (⊤ : Subgroup Y.Q) → ℂ_[p]} (h : ∃ f ∈ ExponentialSumRing (l '' (⊤ : Subgroup Y.Q)), IsGermAt l (trivialSurfaceCharacter Y) φ f) : ∃ f ∈ ExponentialSumRing (Set.range l), (f, fun z => φ (Ψ z)) ∈ k2T p :=
  h.imp fun f a => ⟨by simpa using a.1, a.2.1, fun z o => (a.2.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩
include S fr tg lp hΨ
theorem coboundary_of_rows_vanish_on_line : (∀ i j, ∃ f ∈ ExponentialSumRing (Set.range l), (f, fun z => A.bz (Ψ z).1 (kc ⊤ x i₀ (Ψ z).1 j) (V i)) ∈ k2T p) ∧ ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0) ∧
    (z ≠ 0 → (l (x i₀) ≠ 0 → (Ψ z).1 (x i₀) - 1 ≠ 0) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 c → (∀ i, A.bz (Ψ z).1 c (V i) = 0) → CharacterCochainCondition ⊤ (Ψ z).1 c) := by
  obtain ⟨hl, -, ⟨G, ⟨gd, -, ze⟩, hG⟩, -⟩ := lp
  have z0 : ∀ i, X.ev (V i) G = 0 := fun i => (ze _).2 ⟨i, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  have ri := fun j => (koszulCocycleRows_holds p Y S ⊤ hh x fr characteristic_top_surfaceGroup X A i₀ j).2.2.2 l hl
  refine ⟨fun i j => exists_series_pair_of_isGermAt hΨ (φ := fun ψ => A.bz ψ.1 (kc ⊤ x i₀ ψ.1 j) (V i)) ?_, fun z o => ?_⟩
  · obtain ⟨⟨f, a, -⟩, b⟩ := (((properRingLawsAndGerms_holds p Y S ⊤ hh x fr characteristic_top_surfaceGroup).2 l hl).2 _ _ ((ri j).2 (V i) 1 _ one_pos
      (zero_order_one_of_eval_eq_zero fr gd (t := 1) (fun W => (hG W).trans (one_mul _).symm) _ (z0 i)) rfl).1).2.2 (trivialSurfaceCharacter Y) ⟨0, fun _ _ => one_pow _⟩
    exact ⟨f, (b f a).1, a⟩
  have e : ∀ W, A.bz (Ψ z).1 ((Ψ z).1 - 1) W = z * X.ev W G := fun W => by
    rw [(ri i₀).1 _ _ _ (isExponentialOnLine_and_eq_one Y.odd hl (trivialSurfaceCharacter Y) o (m := 0) (fun _ _ => one_pow _) (Ψ z) fun u _ => (hΨ z o u).trans (one_mul _).symm).1, ← hG]; rfl
  refine ⟨fun i => by simp [e, z0], fun nz => ⟨fun x0 v => ?_, fun c zc h => unramifiedParameter_statement_holds p X Y.odd Y.Q A ⊤ G _ c z tg gd nz zc e fun W w => ?_⟩⟩
  · have y := (norm_exp_sub_one_and_norm_exp_le Y.odd (norm_mul_line_le_inv hl o (u := x i₀) trivial)).1
    rw [← hΨ z o, v, norm_zero, eq_comm, norm_eq_zero] at y
    exact mul_ne_zero nz x0 y
  · obtain ⟨i, cj⟩ := (ze W).1 w
    exact form_zero_at_conjugate_place Y.odd co_holds ⊤ zc cj (h i) (by simp [e, w])
set_option maxHeartbeats 800000 in
theorem row_parallel_row_at_first_zero (x0 : l (x i₀) ≠ 0) (k : ℕ) {Λ : ℂ_[p] → (Y.Q → ℂ_[p]) → ℂ_[p]} (F0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → p3F ⊤ (Ψ z).1 (Λ z))
    (gM : ∀ j, ∃ f ∈ ExponentialSumRing (Set.range l), (f, fun z => ((Ψ z).1 (x i₀) - 1) * Λ z (kc ⊤ x i₀ (Ψ z).1 j)) ∈ k2T p)
    (ei : HoldsNearIdentity₃ X fun s => ∀ κ g z z' c c', A.IsCompatibleAutomorphismPair s κ → s A.t = A.t → g ∈ A.J → s • (V 0).1 = g • (V 0).1 → ‖z‖ < (p : ℝ)⁻¹ → ‖z'‖ < (p : ℝ)⁻¹ → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z').1 c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 c' →
      (∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ z').1 u ∧ c' (κ u) = X.res s • c u) → A.bz (Ψ z).1 c' (V 0) = 0 → cyclotomicScalar (X.res s) * (Ψ z).1 (A.π g) * Λ z c' = cyclotomicScalar (X.res s) ^ k * X.res s • Λ z' c)
    {z} (o : ‖z‖ < (p : ℝ)⁻¹) (nz : z ≠ 0) {c c'} (zc : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 c) (zc' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 c') : Λ z c * A.bz (Ψ z).1 c' (V 0) = Λ z c' * A.bz (Ψ z).1 c (V 0) := by
  have hp := Y.odd
  obtain ⟨r, η, en⟩ := exists_enumeratesComplementOfPair i₀
  obtain ⟨gR, bz⟩ := coboundary_of_rows_vanish_on_line S fr tg lp hΨ (i₀ := i₀)
  have qe3 := (characterDiscOfFreeGroup_holds p Y S ⊤ hh x fr characteristic_top_surfaceGroup).2.2
  obtain ⟨hl, wv, -, ky⟩ := lp
  let L : AddSubgroup ℂ_[p] :=
    { carrier := Set.range l
      zero_mem' := ⟨1, dp_one hl.1⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, trivial_cocycle_map_mul hl.1 trivial trivial⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨_, additive_cocycle_inv hl.1 trivial⟩ }
  let 𝒮 := k2T p ⊓ (ExponentialSumRing (Set.range l)).comap (RingHom.fst _ _)
  let π : ℂ_[p] → 𝒮 →+* ℂ_[p] := fun z => (Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp 𝒮.subtype)
  let φ : 𝒮 →+* ℂ_[p]⟦X⟧ := (RingHom.fst _ _).comp 𝒮.subtype
  have π0 : ∀ f : 𝒮, φ f = 0 → ∀ z, ‖z‖ < (p : ℝ)⁻¹ → π z f = 0 := fun f e z o => (f.2.1.2 z o).symm.trans (by rw [show f.1.1 = 0 from e, mp_zero])
  have gm : ∀ F : ℂ_[p] → ℂ_[p], (∃ f ∈ ExponentialSumRing (Set.range l), (f, F) ∈ k2T p) → ∃ f : 𝒮, ∀ z, π z f = F z := fun F ⟨f, m, a⟩ => ⟨⟨(f, F), a, m⟩, fun _ => rfl⟩
  choose R hR using fun i j => gm _ (gR i (η j))
  choose M₀ hM using fun j => gm _ (gM (η j))
  obtain ⟨d, hd⟩ := gm (fun z => (Ψ z).1 (x i₀) - 1) ⟨_, sub_mem (by simpa using exp_mul_C_mem_exponentialRing (Set.mem_range_self (f := l) (x i₀)) 1) (one_mem _),
    (sub_mem (exp_mem_seriesOnDisc (hl.2 (x i₀) trivial)) (one_mem _)).imp_right fun a z o => (a z o).trans (by simp [hΨ z o])⟩
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  replace z1 := norm_pos_iff.1 z1
  have d0 := fun z o n => ((bz z o).2 n).1 x0
  have kk := fun z => koszulCocycle_isCocycle_and_comp_eq_koszulVector x i₀ qe3 (Ψ z).2.1
  have F := fun z o i => row_functional_of_form_coboundary_eq_zero ((bz z o).1 i)
  have sm := fun z (w : Fin r → ℂ_[p]) => cocycle_sum_and_linearForm_map_sum Finset.univ w (Ψ z).2.1 fun j => (kk z (η j)).1
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => π z0 (R i j)) fun w o => by
    obtain ⟨b, e⟩ := ((bz z0 z2).2 z1).2 _ (sm z0 w).1 fun i => ((sm z0 w).2 _ (F z0 z2 i)).trans (by
      simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, hR, Pi.zero_apply] using congrFun o i)
    refine q2_inj en (d := (Ψ z0).1 ∘ x - 1) (d0 z0 z2 z1) b (funext fun k => .trans ?_ (e _ trivial))
    simp only [← fun j => (kk z0 j).2, Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
  obtain ⟨ι, D0, ι0⟩ := exists_rows_det_ne_zero_including_zero (fun i j => φ (R i j)) ι fun e => hι (((π z0).map_det (.of fun i => R (ι i))).symm.trans (π0 _ ((φ.map_det _).trans e) z0 z2))
  let P : Matrix (Fin r) (Fin r) 𝒮 := .of fun i => R (ι i)
  let M : Matrix (Fin r) (Fin r) 𝒮 := .of fun _ => M₀
  replace D0 : φ P.det ≠ 0 := (φ.map_det P).trans_ne D0
  have xp : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ c (w : Fin r → ℂ_[p]), (∀ Λ, p3F ⊤ (Ψ z).1 Λ → Λ c = ∑ j, Λ (kc ⊤ x i₀ (Ψ z).1 (η j)) * w j) → (∀ i, A.bz (Ψ z).1 c (V i) = ∑ j, π z (R i j) * w j) ∧
      π z d * Λ z c = ∑ j, π z (M₀ j) * w j := fun z o c w e =>
    ⟨fun i => (e _ (F z o _)).trans (by simp only [hR]), by simp only [e _ (F0 z o), hM, hd, Finset.mul_sum, mul_assoc]⟩
  have : ∀ (s : X.Au) i, ∃ u, ∀ g ∈ A.LayerAutomorphismSet ⊤, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet ⊤, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q hq using this
  obtain ⟨n1, -, n2⟩ := (galoisActionAndLayers_holds p X hp Y.Q A tg).2.2.1 ⊤
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have off : ∀ a b, ι b ≠ 0 → φ ((M * P.adjugate) a b) = 0 := fun a b ab => by_contra fun f0 => by
    refine (k2_ind j_l1 hp (V 0).2.1 L (isCompact_range (cocycle_continuous_and_map_mul hl.1).2.1)
      (mul_mem (pow_mem (Subring.subset_closure fun ρ => ⟨1, fun _ => ⟨0, L.zero_mem⟩, fun _ => .X, |ρ|, fun _ k => by
        rw [coeff_X]; split_ifs with o <;> simp [o, le_abs_self], by simp [expSeries_zero₃]⟩ : PowerSeries.X ∈ _) k) ((M * P.adjugate) a b).2.2) (P.det * d).2.2 (mul_ne_zero (pow_ne_zero k X_ne_zero) f0)
      (mul_ne_zero D0 fun e => d0 z0 z2 z1 ((hd z0).symm.trans (π0 _ e z0 z2))) (fun s => l (q s 0) + -l (q s (ι b)))
      (nearOne_mono (nearOne_and (nearOne_and (nearOne_and n0 n1) wv.2) (nearOne_and ei (nearOne_forall fun i => n2 (V i)))) ?_)).elim fun c ⟨o, e⟩ => ?_
    swap
    · refine ab (ky _ c o (nearOne_mono e fun s y g v => ?_))
      rw [hq s 0 _ (v 0).1 (v 0).2, hq s (ι b) _ (v 1).1 (v 1).2, hq s 0 _ (v 2).1 (v 2).2, hq s 0 _ (v 3).1 (v 3).2, ← y, ← sub_eq_add_neg]
      exact sub_add_cancel _ _
    rintro s ⟨⟨⟨st, κ, Γ, -⟩, a2⟩, a4, a5⟩
    replace a2 : ∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u => by rw [a2 κ Γ u trivial, pow_one]; rfl
    have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) Γ.1
    choose g g3 g2 using a5
    have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s) ^ k)) (exp_mem_seriesOnDisc (hl.2 (q s (ι b)) trivial))) (galoisSeries_mem_seriesOnDisc (X.res s) ((M * P.adjugate) a b).2.1)) (P.det * d).2.1)
      (mul_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 (q s 0) trivial)) ((M * P.adjugate) a b).2.1) (galoisSeries_mem_seriesOnDisc (X.res s) (P.det * d).2.1)) fun z o => by
        change cyclotomicScalar (X.res s) ^ k * NormedSpace.exp _ * X.res s • π _ _ * π z (P.det * d) = NormedSpace.exp _ * π z _ * X.res s • π _ (P.det * d)
        have s0 : ∀ σ : padicAbsGaloisGroup p, σ • (0 : ℂ_[p]) = 0 := fun σ => map_zero (galoisExtendCompletion σ)
        by_cases nz : z = 0
        · subst nz
          simp only [mul_zero, s0, map_mul, hd, hΨ 0 o, zero_mul, NormedSpace.exp_zero, sub_self]
        obtain ⟨z', hz⟩ : ∃ z', z' = (X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z) := ⟨_, rfl⟩
        have o' : ‖z'‖ < (p : ℝ)⁻¹ := by rwa [hz, norm_inv_smul_cyclotomicScalar_mul]
        have key : ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ z').1 u := fun u => by rw [hΨ z o, hΨ _ o' u, hz, k2_exp, a2 u]
        obtain ⟨c1, c2⟩ := sm z' fun j => π z' (P.adjugate j b)
        generalize ∑ j, π z' (P.adjugate j b) • kc ⊤ x i₀ (Ψ z').1 (η j) = c at c1 c2
        replace c2 : (∀ i, A.bz (Ψ z').1 c (V (ι i)) = ∑ j, π z' (P i j) * π z' (P.adjugate j b)) ∧ π z' d * Λ z' c = ∑ j, π z' (M a j) * π z' (P.adjugate j b) :=
          (xp z' o' c _ c2).imp_left fun y i => y (ι i)
        simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, Matrix.mul_adjugate] at c2
        have c3 : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ z).1 ((galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm) := d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion c1 _) _ ci (characteristic_top_surfaceGroup _ ci)) fun u m => by
          exact (congrArg (Ψ z).1 (κ.apply_symm_apply u)).symm.trans (key _)
        have c4 : ∀ u, ((galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm) (κ u) = X.res s • c u := fun u => by simp; rfl
        generalize (galoisExtendCompletion (X.res s) ∘ c) ∘ κ.symm = c' at c3 c4
        have k0 : ∀ i, (Ψ z).1 (A.π (g i)) = NormedSpace.exp (z * l (q s i)) := fun i => by rw [hΨ z o, hq s _ _ (g3 i) (g2 i)]
        have k1 := fun i => form_galois_equivariant_cyclotomicScalar A hp fr.1 Γ st (V (ι i)) (g3 _) (g2 _) c1 c3 (fun u m => ⟨key u, c4 u⟩) ((bz z o).1 _)
        have k2 : ∀ i ≠ b, A.bz (Ψ z).1 c' (V (ι i)) = 0 := fun i m => (mul_eq_zero.1 ((k1 i).trans (by
          rw [c2.1 i, Matrix.smul_apply, Matrix.one_apply_ne m, smul_zero, map_zero, s0]))).resolve_left
            (mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv c3 (g3 _).2).1))
        obtain ⟨w, hw⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk z) (d0 z o nz) c3
        replace hw := xp z o _ w hw
        have k3 := a4 κ (g 0) z z' c c' Γ st (g3 0).1 (g2 0) o o' c1 c3 (fun u => ⟨key u, c4 u⟩) (ι0.elim
          (fun e => (hw.1 0).trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (π0 _ (congrFun e j) z o) _)) fun ⟨i, e⟩ => e ▸ k2 i fun y => ab (y ▸ e))
        rw [k0] at k3
        have k4 := p3_mat (M.map (π z)) (P.map (π z)) w a
        rw [Finset.sum_eq_single b (fun i _ m => mul_eq_zero_of_right _ (show (P.map (π z) *ᵥ w) i = 0 from (hw.1 _).symm.trans (k2 i m))) (by simp), show (P.map (π z) *ᵥ w) b = _ from (hw.1 _).symm,
          show (M.map (π z) *ᵥ w) a = _ from hw.2.symm, show (P.map (π z)).det = _ from ((π z).map_det P).symm,
          show (P.map (π z)).adjugate = _ from ((π z).map_adjugate P).symm, RingHom.mapMatrix_apply, ← Matrix.map_mul, Matrix.map_apply] at k4
        have k5 := k1 b
        rw [c2.1 b, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, k0] at k5
        have k6 := congrArg (X.res s • ·) c2.2
        simp only [k2_m] at k6
        rw [← hz, map_mul, map_mul, k2_m, ← k6, ← k5]
        generalize X.res s • π z' d = t
        linear_combination (-cyclotomicScalar (X.res s) * NormedSpace.exp (z * l (q s 0)) * NormedSpace.exp (z * l (q s (ι b))) * t) * k4 -
          (NormedSpace.exp (z * l (q s (ι b))) * t * π z P.det * π z d) * k3
    have gX : seriesGaloisRingEquiv (X.res s) PowerSeries.X = C (cyclotomicScalar (X.res s)) * PowerSeries.X := (k2_gh _).trans (by rw [RingHom.comp_apply, map_X, rescale_X])
    have he := expSeries_neg_mul (l (q s (ι b)))
    simp only [Prod.fst_mul, map_pow] at y
    rw [show ∀ f, ga (X.res s) (PowerSeries.X ^ k * f) = seriesGaloisRingEquiv (X.res s) (PowerSeries.X ^ k) * ga (X.res s) f from map_mul (seriesGaloisRingEquiv _) _, map_pow, gX, expSeries_add₂, mul_pow]
    change _ * ga _ ((M * P.adjugate) a b).1.1 * (P.det * d).1.1 = _ * (_ * ((M * P.adjugate) a b).1.1) * ga _ (P.det * d).1.1
    linear_combination PowerSeries.X ^ k * ex (-l (q s (ι b))) * y - (C (cyclotomicScalar (X.res s)) ^ k * PowerSeries.X ^ k * ga (X.res s) ((M * P.adjugate) a b).1.1 * (P.det * d).1.1) * he
  have mi : ∀ j k, π z (M₀ j) * π z (R 0 k) = π z (M₀ k) * π z (R 0 j) := fun j k => by
    have e : ∀ i, ∑ b, φ ((M * P.adjugate) j b) * φ (R (ι b) i) = φ P.det * φ (M₀ i) := fun i => by
      have := congrArg φ (p3_mat M P (Pi.single i 1) j)
      rw [map_sum, map_mul, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
      simp only [map_mul] at this
      exact this
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    refine π0 _ (mul_left_cancel₀ D0 ?_) z o
    rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← e, ← e, Finset.sum_mul, Finset.sum_mul, mul_zero, sub_eq_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases y : ι b = 0
    · rw [y]; ring
    · rw [off j b y]; ring
  obtain ⟨w, hw⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk z) (d0 z o nz) zc
  obtain ⟨w', hw'⟩ := exists_linearForm_eq_sum_koszulCocycle fr en (kk z) (d0 z o nz) zc'
  replace hw := xp z o _ w hw
  replace hw' := xp z o _ w' hw'
  refine mul_left_cancel₀ (hd z ▸ d0 z o nz : π z d ≠ 0) ?_
  rw [← mul_assoc, ← mul_assoc, hw.2, hw'.2, hw.1, hw'.1, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by linear_combination w j * w' k * mi j k
end ProPGrothendieck.HyperbolicCurves

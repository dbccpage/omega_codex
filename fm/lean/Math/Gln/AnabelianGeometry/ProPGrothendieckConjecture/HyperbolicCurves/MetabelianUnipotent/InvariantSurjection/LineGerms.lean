import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.ClassCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {l : Q → ℂ_[p]} {x : Fin (r + 1) → Q}
def trivialGroupCharacter : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨1, ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩, fun _ o => (o trivial).elim⟩
theorem tr_trivialGroupCharacter : Tr (trivialGroupCharacter : CharacterSpace₂ p (⊤ : Subgroup Q)) := ⟨0, fun _ _ => one_pow _⟩
theorem z3_psi (hp : p ≠ 2) (hl : IsBoundedHom ⊤ l) : ∃ Ψ : ℂ_[p] → CharacterSpace₂ p (⊤ : Subgroup Q), (∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 u = NormedSpace.exp (z * l u)) ∧ ∀ φ f, IsGermAt l trivialGroupCharacter φ f → (f, φ ∘ Ψ) ∈ k2T p := by
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, ψ.1 u = NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl trivialGroupCharacter o).imp fun _ a _ u => (a u trivial).trans (one_mul _)
    · exact ⟨trivialGroupCharacter, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  exact ⟨Ψ, hΨ, fun φ f a => ⟨a.1, fun z o => (a.2 z _ o fun u _ => (hΨ z o u).trans (one_mul _).symm).symm⟩⟩
variable [CompactSpace Q] [T2Space Q]
theorem z3_big (H : dp_H p ⊤ x) (r2 : 2 ≤ r) {D : Type} [Group D] (κ : D →* MulAut Q) (tv : ∀ g, IsTrivialOnHoms p ⊤ (κ g)) (tr : ∀ g, ∃ ψ : CharacterSpace₂ p ⊤, (mx ⊤ x (κ g) ψ.1).trace ≠ 0)
    (sc : ∀ g ∈ commutator D, ActsByScalars p ⊤ (κ g)) (ζ : CharacterSpace₂ p ⊤) : ¬ AutomorphismSetConditionAt ⊤ x κ.range ζ := fun o => not_commute_of_span_matrix_eq_top r2 o.2 (by
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ _ ⟨_, ⟨h, rfl⟩, rfl⟩
  have := H.dm
  choose a ha using fun g => dp_mat H (tv g)
  have ev : ∀ ψ, (a g).trace.1 ψ = (mx ⊤ x (κ g) ψ.1).trace := fun ψ => by rw [← ha]; simp [Matrix.trace]
  have ec : ∀ ψ, (a g * a h - a h * a g).map (·.1 ψ) = mx ⊤ x (κ g) ψ.1 * mx ⊤ x (κ h) ψ.1 - mx ⊤ x (κ h) ψ.1 * mx ⊤ x (κ g) ψ.1 := fun ψ => by
    rw [← ha, ← ha, ← matrix_map_eval_mul, ← matrix_map_eval_mul]; rfl
  obtain ⟨ξ, t⟩ := tr g
  refine sub_eq_zero.1 ((ec ζ).symm.trans (Matrix.ext fun i j => congrFun (congrArg Subtype.val ((mul_eq_zero.1 (Subtype.ext (dp_den H ((a g).trace * (a g * a h - a h * a g) i j).2 fun ψ n => ?_))).resolve_left
    fun e => t ((ev ξ).symm.trans (congrFun (congrArg Subtype.val e) ξ)))) ζ))
  have d := sub_ne_zero.2 n
  let τ : D →* Matrix (Fin r) (Fin r) ℂ_[p] :=
    { toFun := fun g => (ψ.1 (x 0) - 1)⁻¹ • mx ⊤ x (κ g) ψ.1
      map_one' := by rw [map_one, dp_id H.U ψ.2.1, inv_smul_smul₀ d]
      map_mul' := fun a b => by
        have := dp_mul H.U H.ch (tv a).1 (tv b).1 (dp_sym (tv b).1) ψ.2.1
        rw [character_comp_of_isTrivialOnHoms H (tv a), show ψ.1 (κ a (x 0)) = _ from congrFun (character_comp_of_isTrivialOnHoms H (tv a) ψ) _] at this
        rw [smul_mul_smul_comm, this, mul_smul, inv_smul_smul₀ d, map_mul] }
  obtain ⟨s, k⟩ := sc _ (inv_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h))) ψ
  rw [map_inv] at k
  have := z3_tr τ (g := g) (h := h) (c := s) (Matrix.ext fun j i => by
    obtain ⟨b, k⟩ := k _ (H.U.2 _ (Pi.single i.succ 1) ψ.2.1).1
    have f : ∀ a, HyperbolicCurves.ec ⊤ x ψ.1 (Pi.single i.succ 1) ((κ (g * h * g⁻¹ * h⁻¹)).symm (x a)) = s * Pi.single (M := fun _ => ℂ_[p]) i.succ 1 a + b * (ψ.1 (x a) - 1) := fun a => by
      rw [← dp_val H.U ψ.2.1 (Pi.single i.succ 1) a]
      exact eq_add_of_sub_eq' (k _ trivial)
    change _ * mx ⊤ x (κ (g * h * g⁻¹ * h⁻¹)) ψ.1 j i = _
    rw [actionMatrix_apply, character_comp_of_isTrivialOnHoms H (tv _), inv_mul_eq_iff_eq_mul₀ d]
    simp only [dp_P, Function.comp_apply, f, Pi.single_apply, Matrix.one_apply, Matrix.smul_apply, Fin.succ_inj, if_neg (Fin.succ_ne_zero _).symm, smul_eq_mul]
    ring)
  simp only [τ, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, Matrix.trace_smul, smul_assoc, smul_comm (Matrix.trace _), smul_smul, smul_eq_zero, or_iff_right (by simp [d]), ← ev, ← ec] at this
  exact congrFun (congrFun this i) j)
variable [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} (A : Cu X Q) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include A hp r1 fr
theorem z3_H : dp_H p ⊤ x := dp_h exponentialLogarithm_ec_holds ringLawsAndGerms_holds proTwoSectionsEllipticCurve_holds hp (fun _ _ _ => Iff.rfl) r1 fr (rowsStatement_holds p X hp Q A ⊤ r x r1 fr).1
variable (hl : IsBoundedHom ⊤ l) (x0 : l (x 0) ≠ 0)
include hl x0
theorem z3_rows (tg : A.IsProPGroupOfCurve₂) {G} (gd : A.Gd ⊤ G) (bH : ∀ W, A.bz 1 l W = X.ev W G) : ∃ R : {W : A.P // X.ev W G = 0} → Fin r → ℂ_[p]⟦X⟧, (∀ W, R W ≠ 0 ∧ ∀ k, R W k ∈ ExponentialSumRing (Set.range l)) ∧
    (∃ ι : Fin r → _, (Matrix.of fun i => R (ι i)).det ≠ 0) ∧ ∀ s κ g W (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → s A.t = A.t → (∀ u, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u) → g ∈ A.LayerAutomorphismSet ⊤ → s • W.1.1 = g • W.1.1 →
      (∀ j k, IsGermAt l trivialGroupCharacter (fun ψ => mx ⊤ x κ ψ.1 j k) (M j k)) → ∀ k, ex (l (A.π g)) * C (cyclotomicScalar (X.res s)) * (R W ᵥ* M) k = (ex (l (x 0)) - 1) * ga (X.res s) (R W k) := by
  have zo := fun W : {W : A.P // X.ev W G = 0} => vanishingOrder_one_of_eval_eq_zero hp gd bH W.1 W.2
  have ec4 := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1
  obtain ⟨-, w1⟩ := (ringLawsAndGerms_holds p Q ⊤ r x hp r1 fr).2 l hl
  obtain ⟨-, ri2, -, ri4⟩ := rowsStatement_holds p X hp Q A ⊤ r x r1 fr
  obtain ⟨ri4, ri5⟩ := ri4 l hl
  obtain ⟨Ψ, hΨ, gj⟩ := z3_psi hp hl
  have ow := fun z o => (isExponentialOnLine_and_eq_one hp hl trivialGroupCharacter o (m := 0) (fun _ _ => one_pow _) (Ψ z) fun u _ => (hΨ z o u).trans (one_mul _).symm).1
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (Set.range l), coeff 0 f = φ trivialGroupCharacter ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 _ tr_trivialGroupCharacter
    exact ⟨f, by simpa using (b f a).1, (b f a).2.1, gj φ f a⟩
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ (ri5 _ 1 j.succ one_pos (zo i))
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  replace z1 := norm_pos_iff.1 z1
  refine ⟨R, fun W => ⟨fun o => ?_, R1 W⟩, (j1_rows (Matrix.of fun (W : {W : A.P // X.ev W G = 0}) (j : Fin r) => A.yv ⊤ x (Ψ z0).1 W j.succ) fun w o => ?_).imp fun ι hι d =>
    hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.yv ⊤ x (Ψ z).1 (ι i) j.succ) (fun i j => R3 _ j) d z0 z2), fun s κ g W M ga st b u v hM k => ?_⟩
  · obtain ⟨m, z, n⟩ := exists_form_ne_zero_at_zero_of_good_form hp gd tg W.1 W.2
    have y : ∀ j : Fin r, A.yv ⊤ x 1 W j.succ = 0 := fun j => (R2 W j).symm.trans (by simp [o])
    have := (ri2 _ _ _ hl.1).symm.trans (form_eq_zero_of_zero_order_one A (zo W))
    simp only [ri2 _ _ _ z, dotProduct, Fin.sum_univ_succ, y, zero_mul, Finset.sum_const_zero, add_zero] at this n
    exact n (mul_eq_zero_of_left ((mul_eq_zero.1 this).resolve_right x0) _)
  · have a := ec4 _ (Fin.cons 0 w) (Ψ z0).2.1
    obtain ⟨b, e⟩ := unramifiedParameter_statement_holds p X hp Q A ⊤ G _ _ z0 tg gd z1 a.1 (fun W => by rw [ri4 _ _ _ (ow z0 z2), ← bH]; rfl) fun W oW => by
      rw [ri2 _ _ _ a.1, a.2.1, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
      exact congrFun o ⟨W, oW⟩
    have b0 : b = 0 := (mul_eq_zero.1 ((e _ trivial).symm.trans (congrFun a.2.1 0))).resolve_right fun v => by
      have y := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl z2 (u := x 0) trivial) (by simp)).2.1
      rw [NormedSpace.exp_zero, ← hΨ z0 z2, v, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
      exact mul_ne_zero z1 x0 y
    funext j
    exact (congrFun a.2.1 j.succ).symm.trans ((e _ trivial).trans (by rw [b0, zero_mul]; rfl))
  · have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 (A.π g) trivial)) (C_mem_seriesOnDisc (cyclotomicScalar (X.res s)))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 W j) (gj _ _ (hM j k))))
      (mul_mem (sub_mem (exp_mem_seriesOnDisc (hl.2 (x 0) trivial)) (one_mem _)) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 W k))) fun z o => by
        have w := k2_row A hp fr.1 ga st W u v x (fun _ _ _ => Iff.rfl) ec4 ri2 (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).2.1 (Ψ z).2.1
          (fun u => by rw [hΨ z o, hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u, k2_exp, b u]) (by rw [ri4 _ _ _ (ow z o), Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]) k
        rw [hΨ z o (A.π g), hΨ z o (x 0), mul_comm (cyclotomicScalar _)] at w
        simpa only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply] using w
    simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
    exact y
theorem line_germs_det_ne_zero {H : Type} [Group H] (s : H → X.Au) (κ : H →* MulAut Q) (G : ∀ g, A.IsCompatibleAutomorphismPair (s g) (κ g))
    (σ : H → padicAbsGaloisGroup p) (w : ∀ g u, l (κ g u) = cyclotomicScalar (σ g) * σ g • l u) (D : Subgroup H) (wD : ∀ g ∈ D, ∀ u, l (κ g u) = l u) :
    ∃ (M : H → Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (F : Fin r → Q → ℂ_[p]⟦X⟧), (∀ g j k, IsGermAt l trivialGroupCharacter (fun ψ => mx ⊤ x (κ g) ψ.1 j k) (M g j k)) ∧
      (∀ L ⊇ Set.range l, ∀ R : Matrix _ _ _, (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) → R.det ≠ 0 → m4S (ExponentialSumRing L) D (fun g => seriesGaloisRingEquiv (σ g)) M R (ex (l (x 0)) - 1)) ∧
      (∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = Pi.single k.succ 1) ∧ (∀ g ∈ D, ∀ j k, M g j k = freeClassCoordinates l x (F k ∘ (κ g).symm) j) ∧ (∀ g, (∀ ψ : CharacterSpace₂ p ⊤, (mx ⊤ x (κ g) ψ.1).trace = 0) → (M g).trace = 0) ∧
      (HasMinimalKernel ⊤ l → ∀ (ψ : CharacterSpace₂ p ⊤) N (γ : Fin N → H) (c : Fin N → Fin r × Fin r), (Matrix.of fun k a => mx ⊤ x (κ (γ k)) ψ.1 (c a).1 (c a).2).det ≠ 0 → (Matrix.of fun k a => M (γ k) (c a).1 (c a).2).det ≠ 0) := by
  have Hd := z3_H A hp r1 fr
  have U := Hd.U
  have ch := Hd.ch
  have := Hd.dm
  obtain ⟨_, _, km⟩ := k1_of j_P rowsStatement_holds p X hp Q A ⊤ r x r1 fr ch
  choose a _ ha using fun g => (km ⟨(s g, κ g), G g⟩).2
  obtain ⟨w0, w1⟩ := (ringLawsAndGerms_holds p Q ⊤ r x hp r1 fr).2 l hl
  obtain ⟨Ψ, hΨ, gj⟩ := z3_psi hp hl
  have gm : ∀ φ : AnalyticFunctionAlgebra₂ p ⊤, ∃ f ∈ ExponentialSumRing (Set.range l), IsGermAt l trivialGroupCharacter φ f ∧ (f, φ.1 ∘ Ψ) ∈ k2T p := fun φ => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 _ φ (w0 _ φ.2)).2.2 _ tr_trivialGroupCharacter
    exact ⟨f, by simpa using (b f a).1, a, gj _ _ a⟩
  choose γ0 g1 g2 g3 using gm
  let γ : AnalyticFunctionAlgebra₂ p ⊤ →+* ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl }
  have ex1 := fun u => exp_mem_seriesOnDisc (hl.2 u trivial)
  have ci : ∀ g, Continuous (κ g).symm := fun g => dp_sym (G g).1
  have mu : ∀ g τ, (∀ u, l (κ g u) = cyclotomicScalar τ * τ • l u) → ∀ g', (a g).map γ * ((a g').map γ).map (seriesGaloisRingEquiv τ) = seriesGaloisRingEquiv τ (ex (l (x 0)) - 1) • (a (g * g')).map γ := fun g τ b g' => by
    ext1 j k
    have y := seriesOnDisc_fst_eq (sum_mem (t := Finset.univ) fun m _ => mul_mem (g3 (a g j m)) (galoisSeries_mem_seriesOnDisc τ (g3 (a g' m k)))) (mul_mem (sub_mem (ex1 (κ g (x 0))) (one_mem _)) (g3 (a (g * g') j k))) fun z o => by
      have key : (Ψ z).1 ∘ κ g = fun u => galoisExtendCompletion τ ((Ψ (τ⁻¹ • (cyclotomicScalar τ * z))).1 u) := funext fun u => by
        rw [Function.comp_apply, hΨ z o, hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u, b u, ← k2_exp]; rfl
      have := congrFun (congrFun (dp_mul U ch (G g).1 (G g').1 (ci g') (Ψ z).2.1) j) k
      simp only [Matrix.mul_apply, key, actionMatrix_ringHom_comp U ch (G g').1 (Ψ _).2.1 (galoisExtendCompletion_continuous τ), hΨ z o] at this
      simp only [Prod.snd_mul, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, ha, map_mul]
      exact this
    simp only [Prod.fst_mul, Prod.fst_sum, Prod.fst_sub, Prod.fst_one, b, ← galoisSeries_exp] at y
    rw [map_sub, map_one]
    exact y
  let F : Fin r → Q → ℂ_[p]⟦X⟧ := fun k u => γ0 ⟨_, Hd.R k.succ u trivial⟩
  have F3 : ∀ k u, (F k u, fun z => ec ⊤ x (Ψ z).1 (Pi.single k.succ 1) u) ∈ k2T p := fun k u => g3 _
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have ec4 := fun z (k : Fin r) => (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1 _ (Pi.single k.succ 1) (Ψ z).2.1
  refine ⟨fun g => (a g).map γ, F, fun g j k => funext (ha g · j k) ▸ g2 (a g j k), fun L o R R1 R2 => ⟨⟨fun g j k => seriesRing_mono o (g1 _), fun j k => seriesRing_mono o (R1 j k),
    sub_mem (by simpa using exp_mul_C_mem_exponentialRing (o ⟨x 0, rfl⟩) 1) (one_mem _)⟩, ⟨z3_d x0, R2⟩, ?_, fun g => mu g _ (w g), fun g o g' => ?_⟩, fun k => ⟨⟨fun n => ?_, fun u v => ?_⟩, funext fun j => ?_⟩,
    fun g o j k => ?_, fun g o => ?_, fun fe ψ N n c d q => d ?_⟩
  · ext1 j k
    refine (seriesOnDisc_fst_eq (g3 (a 1 j k)) (mul_mem (sub_mem (ex1 (x 0)) (one_mem _)) (C_mem_seriesOnDisc ((1 : Matrix _ _ ℂ_[p]) j k))) fun z o => ?_).trans ?_
    · simp [ha, dp_id U (Ψ z).2.1, hΨ z o]
    · simp [Matrix.one_apply, apply_ite C]
  · have := mu g 1 (fun u => by simp [wD g o, cyclotomicScalar, k2_1]) g'
    rwa [show ⇑(seriesGaloisRingEquiv (1 : padicAbsGaloisGroup p)) = id from funext fun _ => k2_g1, Matrix.map_id] at this
  · refine continuous_coeff_of_continuous_series_value z1 n _ 1 (fun u => mp_max (F3 k u).1.choose_spec z2 fun z o => ?_) fun z _ o => (continuousOn_univ.1 (ec4 z k).1.2.1).congr fun u => ((F3 k u).2 z (o.trans z2)).symm
    exact ((congrArg _ ((F3 k u).2 z (o.trans_lt z2))).trans_le ((ec4 z k).2.2.1 u trivial)).trans_eq ((Pi.norm_single _).trans norm_one)
  · exact seriesOnDisc_fst_eq (F3 k _) (add_mem (F3 k u) (mul_mem (ex1 u) (F3 k v))) fun z o => ((ec4 z k).1.2.2.2 u trivial v trivial).2.trans (by rw [hΨ z o]; rfl)
  · exact (seriesOnDisc_fst_eq (F3 k (x j)) (C_mem_seriesOnDisc (Pi.single (M := fun _ => ℂ_[p]) k.succ 1 j)) fun z _ => congrFun (ec4 z k).2.1 j).trans (by simp [Pi.single_apply, apply_ite C])
  · refine seriesOnDisc_fst_eq (g3 (a g j k)) (sub_mem (mul_mem (sub_mem (ex1 (x 0)) (one_mem _)) (F3 _ _)) (mul_mem (sub_mem (ex1 _) (one_mem _)) (F3 _ _))) fun z v => ?_
    have : (Ψ z).1 ∘ κ g = (Ψ z).1 := funext fun u => by rw [Function.comp_apply, hΨ z v, hΨ z v, wD g o]
    simp [ha, actionMatrix_apply, this, dp_P, hΨ z v]
  · refine (map_sum γ _ _).symm.trans ((congrArg γ (Subtype.ext (funext fun ψ => ?_))).trans γ.map_zero)
    simpa [ha, Matrix.trace] using o ψ
  · have := ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom).map_det (Matrix.of fun k b => a (n k) (c b).1 (c b).2)
    exact (congrArg _ (Matrix.ext fun k b => (ha _ ψ _ _).symm)).trans (this.symm.trans (congrFun ((proTwoSectionsEllipticCurve_holds p Q ⊤ r x hp r1 fr).2.2 l hl fe _ (Subtype.property _) _ tr_trivialGroupCharacter (((γ.map_det _).trans q) ▸ g2 _)) ψ))
end ProPGrothendieck.HyperbolicCurves

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CharacterDisc.NoOrthogonalMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ}
theorem seriesFunctionPair_sum {f : Fin r → ℂ_[p]⟦X⟧} {F : Fin r → ℂ_[p] → ℂ_[p]} (u : ∀ i, (f i, F i) ∈ k2T p) : (∑ i, f i, fun z => ∑ i, F i z) ∈ k2T p := by
  have e : ∑ i, (f i, F i) = (∑ i, f i, fun z => ∑ i, F i z) := Prod.ext Prod.fst_sum (Prod.snd_sum.trans (funext fun z => Finset.sum_apply z _ _))
  exact e ▸ sum_mem fun i _ => u i
theorem seriesFunctionPair_mul {f g φ γ} (u : (f, φ) ∈ k2T p) (v : (g, γ) ∈ k2T p) : (f * g, fun z => φ z * γ z) ∈ k2T p := by
  have := mul_mem u v
  rwa [Prod.mk_mul_mk, Pi.mul_def] at this
variable {a b : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧} {F G : ℂ_[p] → Matrix (Fin r) (Fin r) ℂ_[p]}
variable (a F) in
def IsSeriesMatrixOfFunction : Prop := ∀ j k, (a j k, fun z => F z j k) ∈ k2T p
theorem isSeriesMatrixOfFunction_mul (u : IsSeriesMatrixOfFunction a F) (v : IsSeriesMatrixOfFunction b G) : IsSeriesMatrixOfFunction (a * b) fun z => F z * G z := fun j k => by
  simp only [Matrix.mul_apply]
  exact seriesFunctionPair_sum fun i => seriesFunctionPair_mul (u j i) (v i k)
theorem isSeriesMatrixOfFunction_trace (u : IsSeriesMatrixOfFunction a F) : (a.trace, fun z => (F z).trace) ∈ k2T p := seriesFunctionPair_sum fun i => u i i
theorem isSeriesMatrixOfFunction_smul {f φ} (v : (f, φ) ∈ k2T p) (u : IsSeriesMatrixOfFunction a F) : IsSeriesMatrixOfFunction (f • a) fun z => φ z • F z := fun j k => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact seriesFunctionPair_mul v (u j k)
theorem isSeriesMatrixOfFunction_galois (σ) (u : IsSeriesMatrixOfFunction a F) : IsSeriesMatrixOfFunction (a.map (seriesGaloisRingEquiv σ)) fun z => (F (σ⁻¹ • (cyclotomicScalar σ * z))).map (σ • ·) := fun j k => galoisSeries_mem_seriesOnDisc σ (u j k)
theorem isSeriesMatrixOfFunction_unique (u : IsSeriesMatrixOfFunction a F) (v : IsSeriesMatrixOfFunction b G) (h : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → F z = G z) : a = b := Matrix.ext fun j k => seriesOnDisc_fst_eq (u j k) (v j k) fun z o => congrFun (congrFun (h z o) j) k
variable {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {hh : ℕ} {x : Ix hh → Y.Q} {i₀ : Ix hh} {η : Fin r → Ix hh} (H : analyticCocycleFamilyData p O x i₀) (en : EnumeratesComplementOfPair₂ i₀ η) {g k κ : MulAut Y.Q} (t : IsTrivialOnHoms p O g) (c : Continuous κ) (ψ : CharacterSpace₂ p O)
include H en t c
theorem actionMatrix_mul_eq_sq_smul : my O x i₀ η g ψ.1 * my O x i₀ η κ ψ.1 = (ψ.1 (x i₀) - 1) ^ 2 • my O x i₀ η (g * κ) ψ.1 := by
  have := actionMatrix_mul_eq_smul_actionMatrix H.U en H.ch t.1 c (dp_sym c) ψ.2.1
  rwa [character_comp_eq_of_tv H t, show ψ.1 (g (x i₀)) = ψ.1 (x i₀) from congrFun (character_comp_eq_of_tv H t ψ) _] at this
theorem actionMatrix_mul_map_galois_eq (t' : IsTrivialOnHoms p O k) (e : k = κ * g * κ⁻¹) (ξ : CharacterSpace₂ p O) (σ : padicAbsGaloisGroup p) (o : ∀ u, ψ.1 (κ u) = σ • ξ.1 u) :
    (ψ.1 (x i₀) - 1) ^ 2 • (my O x i₀ η κ ψ.1 * (my O x i₀ η g ξ.1).map (σ • ·)) = (σ • (ξ.1 (x i₀) - 1) ^ 2) • (my O x i₀ η k ψ.1 * my O x i₀ η κ ψ.1) := by
  have e1 : (fun u => galoisExtendCompletion σ (ξ.1 u)) = ψ.1 ∘ κ := funext fun u => (o u).symm
  have e2 : (my O x i₀ η g ξ.1).map (σ • ·) = my O x i₀ η g (ψ.1 ∘ κ) := Matrix.ext fun i j => by
    rw [← e1, actionMatrix_ringHom_comp_character H.U H.ch t.1 ξ.2.1 (galoisExtendCompletion_continuous _)]; rfl
  have e3 : σ • (ξ.1 (x i₀) - 1) ^ 2 = (ψ.1 (κ (x i₀)) - 1) ^ 2 := by
    rw [galois_smul_pow_complex, o]
    exact congrArg (· ^ 2) ((map_sub (galoisExtendCompletion _) _ _).trans (congrArg _ (map_one _)))
  rw [e2, e3, actionMatrix_mul_eq_sq_smul H en t' c, actionMatrix_mul_eq_smul_actionMatrix H.U en H.ch c t.1 (dp_sym t.1) ψ.2.1, e, inv_mul_cancel_right, smul_comm]
end
theorem t9_line {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : Cu X Y.Q} {O : Subgroup Y.Q} {hh r n : ℕ} {x : Ix hh → Y.Q} {i₀ : Ix hh} {η : Fin r → Ix hh} (fr : Y.IsSurfaceSystemOf O x) (ch : SubgroupLayerCondition O)
    (tg : A.IsProPGroupOfCurve₂) (en : EnumeratesComplementOfPair₂ i₀ η) {l} {V : Fin n → A.P} (lf : A.StableLineWithZeros O l V) (ζ : CharacterSpace₂ p O) (tr : Tr ζ) (x0 : ζ.1 (x i₀) ≠ 1) {G : Type} [Group G] (ω : G →* MulAut Y.Q) (tv : ∀ g, IsTrivialOnHoms p O (ω g))
    (q : X.Au → Fin n → Y.Q) (qO : ∀ s i, q s i ∈ O) (hq : ∀ s i, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = q s i) :
    ∃ M D P ι, ∃ Ψ : ℂ_[p] → CharacterSpace₂ p O, t9L (ExponentialSumRing (l '' O)) (nearOneAutFilter X) (fun s => seriesGaloisRingEquiv (X.res s)) (fun s i => ex (-l (q s i))) (fun s g k => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ω k = κ * ω g * κ⁻¹) M D P ι ∧
      (∀ a b, constantCoeff (P a b) = A.bz ζ.1 (kc O x i₀ ζ.1 (η b)) (V (ι a))) ∧ (∀ g, (M g).map constantCoeff = my O x i₀ η (ω g) ζ.1) ∧ constantCoeff D = (ζ.1 (x i₀) - 1) ^ 2 ∧
      (∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, (Ψ z).1 u = ζ.1 u * NormedSpace.exp (z * l u)) ∧ (∀ g, ((M g).trace, fun z => (my O x i₀ η (ω g) (Ψ z).1).trace) ∈ k2T p) ∧ (D, fun z => ((Ψ z).1 (x i₀) - 1) ^ 2) ∈ k2T p := by
  have hp := Y.odd
  obtain ⟨μ, tζ⟩ := tr
  have qe3 := (characterDiscOfFreeGroup_holds p Y S O hh x fr ch).2.2
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (properRingLawsAndGerms_holds p Y S O hh x fr ch).2 l hl
  have ri2 := (koszulCocycleRows_holds p Y S O hh x fr ch X A i₀ i₀).2.1
  have ri4 := fun j => (koszulCocycleRows_holds p Y S O hh x fr ch X A i₀ j).2.2.2 l hl
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds fr ch (fun i j => (koszulCocycleRows_holds p Y S O hh x fr ch X A i j).1) i₀
  have xO := H.U.m
  have := H.dm
  obtain ⟨_, _, km⟩ := q1_of j_B koszulCocycleRows_holds p Y S O hh x fr ch X A r i₀ η en
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (l '' O), coeff 0 f = φ ζ ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact ⟨f, (b f a).1, (b f a).2.1, a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  have mg : ∀ κ (a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O)), (∀ ψ j k, (a j k).1 ψ = my O x i₀ η κ ψ.1 j k) → ∃ M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧, (∀ j k, M j k ∈ ExponentialSumRing (l '' O)) ∧
      M.map constantCoeff = my O x i₀ η κ ζ.1 ∧ IsSeriesMatrixOfFunction M fun z => my O x i₀ η κ (Ψ z).1 := fun κ a ha => by
    choose M m1 m2 m3 using fun j k => gm 0 _ (w0 _ (a j k).2)
    exact ⟨M, m1, Matrix.ext fun j k => (coeff_zero_eq_constantCoeff_apply _).symm.trans ((m2 j k).trans (ha _ _ _)), fun j k => by simp only [← ha]; exact m3 j k⟩
  choose M M1 M2 M3 using fun g => (exists_analytic_matrix_eq_actionMatrix (e := η) H (tv g)).elim fun a ha => mg _ a fun ψ j k => congrFun (congrFun (ha ψ) j) k
  obtain ⟨D, D1, D2, D3⟩ := gm 0 _ (w0 _ (pow_mem (sub_mem (H.W (x i₀)) (one_mem _)) 2))
  replace D2 : coeff 0 D = (ζ.1 (x i₀) - 1) ^ 2 := D2
  replace D3 : (D, fun z => ((Ψ z).1 (x i₀) - 1) ^ 2) ∈ k2T p := D3
  have D0 : D ≠ 0 := fun o => pow_ne_zero 2 (sub_ne_zero.2 x0) (by rw [← D2, o, map_zero])
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ ((ri4 (η j)).2 (V i) 1 _ one_pos (zo i) rfl).1
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [(ri4 i₀).1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o v => x0 ((ow z o).2 _ (xO i₀) (sub_eq_zero.1 v))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.bz (Ψ z0).1 (kc O x i₀ (Ψ z0).1 (η j)) (V i)) fun w o => by
    obtain ⟨c, a, a', -⟩ := (qe3 _ (∑ j, w j • kv i₀ (η j) ((Ψ z0).1 ∘ x - 1)) (Ψ z0).2.1).2 (by
      rw [symplectic_sum_smul_koszulVector]; exact Finset.sum_eq_zero fun j _ => by ring)
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) a fun i => (mul_eq_zero.1 (by
      rw [ri2 _ _ _ a (bz z0 z2 i), a', symplectic_sum_smul_koszulVector, q2_y0 A (V i) x i₀ qe3 ri2 (Ψ z0).2.1 (bz z0 z2 i) (d0 z0 z2)]
      refine Eq.trans ?_ ((congrArg (((Ψ z0).1 (x i₀) - 1) * ·) (congrFun o i)).trans (mul_zero _))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ => by ring)).resolve_left (d0 z0 z2)
    exact q2_inj en (d0 z0 z2) b (a'.symm.trans (funext fun k => e _ (xO k)))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tζ
  obtain ⟨-, uq, gN, -⟩ := galoisActionAndLayers_holds p X hp Y.Q A tg
  obtain ⟨n1, -, n2⟩ := gN N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  refine ⟨M, D, .of fun i j => R (ι i) j, ι, Ψ, ⟨⟨D1, D0⟩, fun g => ⟨M1 g, fun k => isSeriesMatrixOfFunction_unique (isSeriesMatrixOfFunction_mul (M3 g) (M3 k)) (isSeriesMatrixOfFunction_smul D3 (M3 (g * k))) fun z _ => map_mul ω g k ▸ actionMatrix_mul_eq_sq_smul H en (tv g) (tv k).1 (Ψ z)⟩,
    ⟨fun i j => R1 _ j, fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.bz (Ψ z).1 (kc O x i₀ (Ψ z).1 (η j)) (V (ι i))) (fun i j => R3 _ j) d z0 z2), iι⟩, ?_⟩,
    fun a b => (coeff_zero_eq_constantCoeff_apply _).symm.trans (R2 _ b), M2,
    (coeff_zero_eq_constantCoeff_apply _).symm.trans D2, hΨ, fun g => isSeriesMatrixOfFunction_trace (M3 g), D3⟩
  refine (((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).mono ?_
  rintro s ⟨⟨⟨⟨st, κ, G, a⟩, b⟩, c⟩, d⟩
  have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
  have kO := ch κ G.1
  have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
    by_cases v : u ∈ O
    · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
    · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
  obtain ⟨m, -, -, m3⟩ := (km ⟨⟨s, κ⟩, G⟩).2.elim fun a ha => mg κ a ha.2
  refine ⟨m, C (cyclotomicScalar (X.res s))⁻¹ * D, mul_ne_zero ((map_ne_zero_iff _ C_injective).2 (inv_ne_zero (cyclotomicScalar_ne_zero _))) D0, ?_, Matrix.ext fun i k => ?_⟩
  · rintro g k ⟨κ', G', e⟩
    obtain rfl := uq s κ κ' G G'
    exact isSeriesMatrixOfFunction_unique (isSeriesMatrixOfFunction_smul D3 (isSeriesMatrixOfFunction_mul m3 (isSeriesMatrixOfFunction_galois _ (M3 g)))) (isSeriesMatrixOfFunction_smul (galoisSeries_mem_seriesOnDisc (X.res s) D3) (isSeriesMatrixOfFunction_mul (M3 k) m3)) fun z o => actionMatrix_mul_map_galois_eq H en (tv g) G.1 _ (tv k) e _ _ (key z o)
  · obtain ⟨g, u, v⟩ := d (ι i)
    have u' : g ∈ A.LayerAutomorphismSet O := ⟨u.1, NO u.2⟩
    have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι i))))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (m3 j k)))
      (mul_mem D3 (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
        have w := q2_row A (V (ι i)) x i₀ qe3 ri2 (Ψ z).2.1 (bz z o _) (d0 z o) fr G st u' v en ch (Ψ _).2.1 (key z o) k
        rw [hΨ z o _ u'.2, ζN _ u.2, one_mul, hq s _ g u' v] at w
        simpa only [Prod.snd_mul, Prod.snd_sum, Pi.mul_apply, Finset.sum_apply, Function.comp_apply] using w
    simp only [Prod.fst_mul, Prod.fst_sum] at y
    have hC : C (cyclotomicScalar (X.res s))⁻¹ * C (cyclotomicScalar (X.res s)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero _), map_one]
    rw [Matrix.smul_apply, Matrix.diagonal_mul]
    show ∑ j, R (ι i) j * m j k = _ * (ex (-l (q s (ι i))) * ga (X.res s) (R (ι i) k))
    generalize ∑ j, R (ι i) j * m j k = S at y
    linear_combination C (cyclotomicScalar (X.res s))⁻¹ * ex (-l (q s (ι i))) * y - S * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * hC - S * he (l (q s (ι i)))
end ProPGrothendieck.HyperbolicCurves

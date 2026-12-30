import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.CuspPoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.GeometricRank

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.M
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Topology Metric
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {t b : X.Ω} {V W : X.ValuationRings} {ρ : Qb p} {I : Type} [Fintype I] {e : I → X.Au → ℤ_[p]} (p2 : p ≠ 2) (c0 : V ∉ A.C)
variable (A e) in
def zlZ (w : I → ℂ_[p]) (W : X.ValuationRings) : Prop := W ∉ A.C ∧ ∀ t V ρ b (φ : I → _), V ∉ A.C → A.IsDiscSheet₂ t V ρ b → (∀ i, A.Lo t V ρ b (e i) 0 (φ i)) → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b → ∑ i, w i * dv (φ i) (X.ev W t) 0 = 0
variable (A e) in
def zlD (a : I → ℤ_[p]) (d : SheetWithZero 2 X) (μ : ℕ) : Prop := (IsPointOnSheet A d ∧ IsFormSeriesOnSheet A (∑ i, a i • e i) d d.φ ∧ FormVanishesToOrder A (∑ i, a i • e i) d μ ∧ ¬ FormVanishesToOrder A (∑ i, a i • e i) d (μ + 1)) ∧
  ∀ᶠ w in 𝓝 (zC p ∘ a), ∀ T : Finset X.ValuationRings, (∀ W ∈ T, W ∈ d.P ∧ zlZ A e w W ∧ ∀ U ∈ T, ∀ s ∈ A.J, s • W = U → W = U) → T.card ≤ μ
include p2
include c0
theorem localForm_residue_eq_zero_of_sheet {e c φ} (o : A.Lo t V ρ b e c φ) : c = 0 := (l1_z X.ep o.2).1.2 fun s m r => Hz_apply_eq_zero_of_mem_K o.2.2.1 (Subgroup.mem_sInf.2 fun H k => k.2.2 _ o.2.1.2.2.2.1.2.1.1.1 c0 s m r)
theorem exists_localForm_recentre_at_point (h : A.IsDiscSheet₂ t V ρ b) (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) {r : Qb p} (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : A.AllClassesExpandOnSheet (t - X.c (X.ev W t)) W (p ^ 2 * r) b ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev W t)) W (p ^ 2 * r) b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧
    ∀ e φ, A.Lo t V ρ b e 0 φ → ∃ ψ, A.Lo (t - X.c (X.ev W t)) W (p ^ 2 * r) b e 0 ψ ∧ ∀ z, ‖z‖ ≤ ‖p ^ 2 * r‖ → dv ψ z = dv φ (z + X.ev W t) := by
  have al := (l1_holds p X p2 A _ _ _ _ (sheet_recentre_at_place_and_places_subset p2 h c0 w r0 l).2.1).1
  have i := (sheet_recentre_at_place_and_places_subset p2 h c0 w al.1.2.2.2.1.1 (le_trans (by rw [norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) l)).2.2
  refine ⟨al, i, fun e φ o => ?_⟩
  obtain ⟨c, ψ, k⟩ := al.2 e o.2.2.1
  obtain rfl := localForm_residue_eq_zero_of_sheet p2 (sheet_recentre_at_place_and_places_subset p2 h c0 w r0 l).1 k
  exact ⟨ψ, k, fun z n => changeCentre_key p2 o (curveWithCusps_le_self A) (by rwa [Set.indicator_eq_self.2 fun s m => by_contra fun n => m (o.2.2.1.2.1 s n)]) i n⟩
theorem exists_zero_subsheet_near_value (he : ∀ i, A.IsPadicClass p (e i)) {a : I → ℤ_[p]} (nz : ¬ A.Lo t V ρ b (∑ i, a i • e i) 0 0) (al : A.AllClassesExpandOnSheet t V ρ b) {z : ℂ_[p]} (n : ‖z‖ ≤ ‖ρ‖) :
    ∃ d μ, ∃ δ > 0, zlD A e a d μ ∧ d.P ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W t - z‖ ≤ δ → W ∈ d.P := by
  have ⟨ht, hJ, v0, sh, _⟩ := al.1
  have nc : ∀ x : Qb p, ‖(x : ℂ_[p])‖ = ‖x‖ := UniformSpace.Completion.norm_coe
  choose c φ lo using fun i => al.2 _ (he i)
  replace lo := fun i => localForm_residue_eq_zero_of_sheet p2 c0 (lo i) ▸ lo i
  obtain ⟨ψ, o, q⟩ := exists_localForm_sum p2 al.1 lo a Finset.univ
  have ex := exists_formCoeff_ne_zero sh.1 o.1 n fun k => nz (k ▸ o)
  obtain ⟨δ, d0, ct⟩ := eventually_card_near_zeros_le (ρ := ρ) (by simpa using sh.1) (fun i => nc ρ ▸ (lo i).1) (nc ρ ▸ n) (a := zC p ∘ a) (fun i => (norm_padicInt_to_padicComplex₂ _).trans_le (a i).norm_le_one) (fun j l => (q z n j).symm.trans (not_not.1 (Nat.find_min ex l)))
    (q z n _ ▸ Nat.find_spec ex :)
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 (norm_pos_iff.2 sh.1))
  obtain ⟨r1, r2⟩ := lt_min_iff.1 r1
  obtain ⟨σ, hσ⟩ : ∃ σ : Qb p, p ^ 2 * r = σ := ⟨_, rfl⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 (hσ ▸ mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (norm_pos_iff.1 r0))
  have s1 : ‖σ‖ ≤ ‖r‖ := by rw [← hσ, norm_mul, ← Nat.cast_pow]; exact mul_le_of_le_one_left r0.le (IsUltrametricDist.norm_natCast_le_one _ _)
  obtain ⟨x, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (z - (σ : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have z1 : ‖z - x‖ ≤ ‖σ‖ := by simpa [nc, ha.le] using IsUltrametricDist.norm_add_le_max (z - x - σ) σ
  obtain ⟨U, u, rfl⟩ := (sh.2.2.2.1 x (by rw [v0, mem_closedBall_zero_iff, ← nc]; simpa using ultrametric_norm_sub_le₂ n (z1.trans (s1.trans r2.le)))).2.1
  obtain ⟨a1, i, k⟩ := hσ ▸ exists_localForm_recentre_at_point p2 c0 al.1 u (norm_pos_iff.1 r0) r2.le
  obtain ⟨χ, k1, k2⟩ := k _ _ o
  obtain ⟨τ, t1, t0, tm⟩ := exists_compatible_roots_all_orders (t - X.c (X.ev U t))
  have vo : ∀ μ, FormVanishesToOrder A (∑ i, a i • e i) ⟨τ, b, U, σ, 0, 0, χ, z - X.ev U t⟩ μ ↔ ∀ j < μ, dv ψ z j = 0 := fun μ => by
    rw [← sub_add_cancel z (X.ev U t), ← k2 _ z1, add_sub_cancel_right]
    exact ⟨fun h => h χ (t1 ▸ k1 :), fun h _ m => (localForm_unique p2 (t1 ▸ k1 :) m).2 ▸ h⟩
  have sp : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t - X.c (X.ev U t)) U σ b ↔ ‖X.ev W t - z‖ ≤ ‖σ‖ := fun W w => by
    rw [sheetPlaces_sub_const u.1.1 u.1.2.1]
    have : X.ev W t ∈ closedBall (X.ev U t) ‖σ‖ ↔ ‖X.ev W t - z‖ ≤ ‖σ‖ := by
      rw [mem_closedBall_iff_norm, ← nc, coe_Qb_eq_algebraMap, map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap]
      exact ⟨fun h => by simpa using ultrametric_norm_sub_le₂ h z1, fun h => by simpa using padicComplex_norm_add_le_of_le₄ h z1⟩
    exact ⟨fun h => this.1 h.1.2.2, fun h => ⟨⟨w.1.1, w.1.2.1, this.2 h⟩, w.2⟩⟩
  refine ⟨⟨τ, b, U, σ, 0, 0, χ, z - X.ev U t⟩, Nat.find ex, _, s0, ⟨⟨⟨tm, t0, rfl, rfl, (sheet_recentre_at_place_and_places_subset p2 al.1 c0 u sh.1 le_rfl).1, (t1 ▸ a1 :), z1, fun o => by simp [show z - X.ev U t = 0 from o, nc] at ha⟩, (t1 ▸ k1 :), (vo _).2 fun j l => not_not.1 (Nat.find_min ex l),
    fun h => Nat.find_spec ex ((vo _).1 h _ (Nat.lt_succ_self _))⟩, ct.mono fun w h T m => ?_⟩, (t1 ▸ i :), fun W w l => (t1 ▸ (sp W w).2 l :)⟩
  simp only [SheetWithZero.P, t1] at m
  rw [← Finset.card_image_of_injOn (f := fun W => (X.ev W t : ℂ_[p])) fun W w W' w' y => (exists_smul_eq_of_ev_eq ht sh (i (m W w).1) (i (m W' w').1) ((algebraMap (Qb p) ℂ_[p]).injective y)).elim fun s y => (m W w).2.2 W' w' s y.1 y.2]
  exact h _ (Finset.forall_mem_image.2 fun W w => ⟨((sp W (i (m W w).1)).1 (m W w).1).trans_lt (s1.trans_lt r1), (m W w).2.1.2 _ _ _ _ φ c0 al.1 lo (i (m W w).1)⟩)
omit c0
theorem zd_at {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (ft : A.J ≤ X.PointwiseFixingSubgroup {t}) (rc : IsUnramifiedContinuousRep X t B A.J (n := 0) 1) (nc : ∀ W ∈ X.PP t Bᶜ, W ∉ A.C) (w : W ∈ X.PP t Bᶜ) : ∃ σ β, A.AllClassesExpandOnSheet (t - X.c (X.ev W t)) W σ β := by
  obtain ⟨σ, β, s⟩ := exists_sheet_of_unramified p2 ht (l1_le ft) (go_geo A).2 rc.2.1 w.1 w.2.1 w.2.2 fun s a o => (rc.2.2.2.2.2.2 W w s a o).1
  exact ⟨_, β, allClassesExpand_of_sheet p2 ⟨transcendental_sub_const ht, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (l1_le ft m))).1, (ev_sub_const w.1 w.2.1).trans (sub_self _), Sh_sub_c ⟨s.1, s.2.1, s.2.2.1, fun x m => ⟨id, (s.2.2.2.1 x m).2⟩, s.2.2.2.2⟩ _,
    fun U u c => by rw [sheetPlaces_sub_const w.1 w.2.1] at u; exact (nc U ⟨u.1.1, u.1.2.1, (s.2.2.2.1 _ u.1.2.2).1⟩ c).elim⟩⟩
theorem eventually_no_zero_near_pole (he : ∀ i, A.IsPadicClass p (e i)) {a : I → ℤ_[p]} (vc : V ∈ A.C) (po : ¬ A.Z0 V (∑ i, a i • e i)) (al : A.AllClassesExpandOnSheet t V ρ b) : ∃ δ > 0, ∀ᶠ w in 𝓝 (zC p ∘ a), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W t‖ ≤ δ → ¬ zlZ A e w W := by
  have ⟨ht, ft, v0, sh, _⟩ := al.1
  have br := kummerCorner_main l1_holds
  obtain ⟨T, fT, hT⟩ := A.fin
  obtain ⟨Q, _, _, _, _, _, _, B, π, mp, tB, h⟩ := exists_proPGroupOf p2 A ht ft (fT.image (X.ev · t))
  have rc : IsUnramifiedContinuousRep X t B A.J (n := 0) 1 := mp.rc
  have le := re_le rc ft
  have nc : ∀ W ∈ X.PP t Bᶜ, W ∉ A.C := fun W w c => by
    obtain ⟨s, a, b⟩ := hT W c
    exact (smul_mem_PP_of_mem_Fx_insert_Cs (le a) w).2.2 (tB ⟨_, b, rfl⟩)
  generalize hE : (⟨t, B, A.J, π, mp⟩ : HyperbolicCurves.Cu X Q) = E at h
  choose L z q using fun i => formRoots_dn1 p2 h (he i)
  have RC : ∀ {l : Q → ℂ_[p]} {f : X.Au → ℤ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (l ∘ E.π = fun s => zC p (f s)) → IsUnramifiedContinuousRep X E.t E.B A.J fun s => !![1, zC p (f s); 0, 1] := fun {l f} z q => by
    obtain ⟨J, a, c, -⟩ := (co_holds p X p2 E.t E.B E.J Q E.π E.mp ⊤).1
    obtain rfl : A.J = J := Subgroup.ext fun s => by rw [a, h.2.1]; exact ⟨fun o => ⟨o, trivial⟩, And.left⟩
    have := continuousOn_univ.1 z.2.1
    convert c 2 (fun u => !![1, l u; 0, 1]) (Continuous.continuousOn (continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop)) (by rw [twistedCocycle_one_eq_zero z, Matrix.one_fin_two])
      fun u _ w _ => by simp [(z.2.2.2 u trivial w trivial).2, add_comm] using 2
    exact congrArg (!![1, ·; 0, 1]) (congrFun q _).symm
  subst hE
  choose c φ lo using fun i => al.2 _ (he i)
  obtain ⟨ψ, o⟩ : ∃ ψ, A.Lo t V ρ b (∑ i, a i • e i) (∑ i, a i * c i) ψ := Finset.cons_induction ⟨0, localExpansion_zero_of_sheet al.1⟩ (fun i s _ k => k.elim fun _ k => ⟨_, by rw [Finset.sum_cons, Finset.sum_cons, add_comm, add_comm (a i * c i)]; exact l2_add p2 k (lo i) (a i)⟩) Finset.univ
  have k0 : 0 < ‖∑ i, (zC p ∘ a) i * zC p (c i)‖ := by
    simp only [Function.comp, ← map_mul, ← map_sum, norm_padicInt_to_padicComplex₂]; exact norm_pos_iff.2 fun x => po ((l1_z X.ep o.2).1.1 x)
  have r0 := norm_pos_iff.2 sh.1
  obtain ⟨η, n0, hη⟩ := Metric.mem_nhds_iff.1 ((rc.2.1.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds fun x => x.2 rfl)
  refine ⟨_, lt_min (half_pos n0) (mul_pos (half_pos (half_pos k0)) r0), ?_⟩
  filter_upwards [(show ContinuousAt (fun w : I → ℂ_[p] => ‖∑ i, w i * zC p (c i)‖) _ from Continuous.continuousAt (by fun_prop)).eventually_const_lt (half_lt_self k0), eventually_all.2 fun i =>
    (show ContinuousAt (fun w : I → ℂ_[p] => ‖w i‖) (zC p ∘ a) from (continuous_apply i).norm.continuousAt).eventually_le_const (((norm_padicInt_to_padicComplex₂ _).trans_le (a i).norm_le_one).trans_lt one_lt_two)] with w w1 w2 W m l y
  have wB : X.ev W t ∉ B := fun x => hη (mem_ball_zero_iff.2 ((l.trans (min_le_left ..)).trans_lt (half_lt_self n0))) ⟨x, fun u => (exists_smul_eq_of_ev_eq ht sh sh.2.1 m (v0.trans u.symm)).elim fun s k => y.1 (k.2 ▸ (A.st V vc).2 s k.1)⟩
  obtain ⟨σ, β, a1⟩ := zd_at p2 ht ft rc nc ⟨m.1.1, m.1.2.1, wB⟩
  choose d χ u using fun i => a1.2 _ (he i)
  replace u := fun i => localForm_residue_eq_zero_of_sheet p2 y.1 (u i) ▸ u i
  have := congrArg ((X.ev W t : ℂ_[p]) * ·) (y.2 _ _ _ _ χ y.1 a1.1 u a1.1.2.2.2.1.2.1)
  have n := norm_ev_le_of_mem_sheet al.1 m
  rw [mul_zero, Finset.mul_sum, Finset.sum_congr rfl fun i _ => show _ = w i * zC p (c i) + w i * (X.ev W t * dv (φ i) (X.ev W t) 0) by
    have f := (br p X p2 A t 0 V ρ b _ _ _ B (by simpa using lo i) (RC (z i) (q i)) W (by simpa using m) wB).1
    rw [sub_zero, (br p X p2 A t _ _ _ _ _ 0 _ B (u i) (RC (z i) (q i)) W a1.1.2.2.2.1.2.1 wB).2 rfl, series_theta_eq_mul_derivCoeff (lo i).1 n] at f
    rw [← mul_add, ← f, a1.1.2.2.1, dv, ser, tsum_eq_single 0 fun n a => by simp [a]]; simp [mul_left_comm], Finset.sum_add_distrib, add_eq_zero_iff_eq_neg] at this
  refine w1.not_ge (by
    rw [this, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos k0).le fun i _ => ?_
    have g := (hasSum_taylorCoeff_mul_pow (lo i).1 n (t := ρ) (norm_coe_Qb ρ).le).2 1
    rw [norm_mul, pow_one, norm_coe_Qb] at g
    rw [dv_eq_raK_mul_succ, norm_mul, norm_mul, norm_coe_Qb, Nat.cast_zero, zero_add (1 : ℂ_[p]), mul_one]
    calc _ ≤ 2 * (_ / 2 / 2 * ‖ρ‖ * ‖raK (φ i) (X.ev W t) 1‖) := mul_le_mul (w2 i) (mul_le_mul_of_nonneg_right (l.trans (min_le_right ..)) (norm_nonneg _)) (by positivity) zero_le_two
      _ ≤ _ := by nlinarith)
end
variable {X : ClosedCurveField p} {A : CurveWithCusps X} {f : X.Ω} {ε : ℝ} (p2 : p ≠ 2) (ht : Transcendental (Qb p) f) (ft : A.J ≤ X.PointwiseFixingSubgroup {f}) (e0 : 0 < ε)
variable (A) in
def zlC (f : X.Ω) (y : ℂ_[p]) (ε : ℝ) : Prop := ∃ (κ : Type) (_ : Finite κ) (u b : κ → X.Ω) (V : κ → X.ValuationRings) (ρ : Qb p) (z : ℂ_[p]), (‖z‖ ≤ ‖ρ‖ ∧ ∀ j, V j ∈ A.C → z = 0) ∧ (∀ j, A.AllClassesExpandOnSheet (u j) (V j) ρ (b j) ∧ ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) (V j) ρ (b j),
  (f ∈ W ∧ ‖X.ev W f - y‖ ≤ ε) ∧ ∀ i, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) (V i) ρ (b i) → j = i) ∧ ∀ δ > 0, ∃ η > 0, ∀ W ∈ X.PP f Set.univ, ‖X.ev W f - y‖ < η → ∃ j, W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) (V j) ρ (b j) ∧ ‖X.ev W (u j) - z‖ ≤ δ
theorem sheet_shrink_radius {t b V} {ρ r : Qb p} (h : A.IsDiscSheet₂ t V ρ b) (r0 : r ≠ 0) (l : ‖r‖ ≤ ‖ρ‖) : A.IsDiscSheet₂ t V r b := ⟨h.1, h.2.1, h.2.2.1, (Sh_and_Sp_subset_of_norm_le h.2.2.2.1 r0 l).1, fun W w => h.2.2.2.2 W ((Sh_and_Sp_subset_of_norm_le h.2.2.2.1 r0 l).2 w)⟩
include p2 ht ft e0
theorem zeroLocus_condition_of_algebraic (c : Qb p) : zlC A f c ε := by
  have nc : ∀ x y : Qb p, ‖(x : ℂ_[p]) - y‖ = ‖x - y‖ := fun x y => (congrArg _ (map_sub (algebraMap (Qb p) ℂ_[p]) x y).symm).trans (norm_algebraMap' ..)
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht (l1_le ft) (go_geo A).2).1⟩
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) A.J
  obtain ⟨⟨V₀, v⟩, tr⟩ := ((ev_holds₂ p X p2).2 f ht).2.1 c
  let S : Setoid (X.PP f {c}) := (MulAction.orbitRel A.J X.ValuationRings).comap (·.1)
  have : Finite (Quotient S) := .of_surjective (fun q => Quotient.mk S ⟨_, smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (R.1 q)) v⟩) (Quotient.ind fun W => by
    obtain ⟨s, m, o⟩ := tr _ W.2 _ v
    obtain ⟨q, a, -⟩ := R.2 s m
    exact ⟨q, Quotient.sound ⟨⟨_, a⟩, (mul_smul _ s _).trans (congrArg _ o)⟩⟩)
  choose u ρ b sh using fun j : Quotient S => ((levelsRanksParameters_holds p X p2 A).2.2.2.1 _ j.out.2.1).1
  obtain ⟨M, g, gn, jM⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  have sep : ∀ i j : Quotient S, ∀ h ∈ M, h ∈ i.out.1 → h ∉ j.out.1 → ∀ᶠ r in 𝓝[≠] (0 : Qb p), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) i.out r (b i), W ∉ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out r (b j) := fun i j h m a n => by
    have k : 0 < ‖X.ev i.out h‖ + 2 := by positivity
    refine ((eventually_norm_ev_sub_ev_le_on_sheet p2 (sh i) (fun s o => mem_Fx_iff_forall_apply_eq.1 (jM.le o) _ m) a one_pos).and (eventually_norm_ev_sub_ev_le_on_sheet p2 (sh j) (fun s o => mem_Fx_iff_forall_apply_eq.1 (jM.le o) _ (inv_mem m)) (inv_mem_and_ev_inv_eq_zero_of_notMem j.out.2.1 n).1 (inv_pos.2 k))).mono fun r o W w w' => ?_
    have x := congrArg norm (place_ev_mul w.1.1 (o.1 W w).1 (o.2 W w').1)
    have y := (o.2 W w').2
    rw [(inv_mem_and_ev_inv_eq_zero_of_notMem j.out.2.1 n).2, sub_zero, ← one_div (_ + _), le_div_iff₀ k] at y
    rw [mul_inv_cancel₀ fun e : h = 0 => n (e ▸ zero_mem _), placeValue_one w.1.1, norm_one, norm_mul] at x
    have := mul_le_mul_of_nonneg_right ((norm_sub_norm_le _ _).trans (o.1 W w).2) (norm_nonneg (X.ev W h⁻¹))
    exact zero_ne_one ((mul_eq_zero_of_right _ (le_antisymm (by linarith) (norm_nonneg _))).symm.trans x.symm)
  obtain ⟨r, ⟨r1, r2⟩, r0⟩ := (((eventually_all.2 fun j => ((eventually_norm_lt_norm_of_ne_zero (ρ j)).filter_mono nhdsWithin_le_nhds).and (eventually_norm_ev_sub_ev_le_on_sheet p2 (sh j) (fun s o => (mem_Fx_insert_Cs_iff.1 (l1_le ft o)).1) j.out.2.2.1 e0)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    show ∀ᶠ r in 𝓝[≠] (0 : Qb p), ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u i) i.out r (b i), W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out r (b j) → i = j from (em (i = j)).elim (fun e => .of_forall fun _ _ _ _ => e) fun n => by
      obtain ⟨h, o⟩ := not_forall.1 fun o : ∀ h : M, h.1 ∈ i.out.1 ↔ h.1 ∈ j.out.1 => n (((comap_eq_comap_iff_exists_smul_eq (L := M) _ _).1 (SetLike.ext o)).elim fun s a => Quotient.out_equiv_out.1 ⟨⟨s, jM.ge a.1⟩, a.2⟩)
      by_cases a : h.1 ∈ i.out.1
      · exact (sep i j h h.2 a fun k => o (iff_of_true a k)).mono fun r k W w w' => (k W w w').elim
      exact (sep j i h h.2 (by_contra fun k => o (iff_of_false a k)) a).mono fun r k W w w' => (k W w' w).elim)).and self_mem_nhdsWithin).exists
  replace sh := fun j => sheet_shrink_radius (sh j) r0 ((r1 j).1 (sh j).2.2.2.1.1).le
  have i := fun j => (Sh_and_Sp_subset_of_norm_le (sh j).2.2.2.1 (prime_sq_mul_ne_zero_and_norm_le r0).1 (prime_sq_mul_ne_zero_and_norm_le r0).2).2
  refine ⟨Quotient S, inferInstance, u, b, (·.out), p ^ 2 * r, 0, ⟨norm_zero.trans_le (norm_nonneg _), fun _ _ => rfl⟩, fun j => ⟨(l1_holds p X p2 A _ _ _ _ (sh j)).1, fun W w => ⟨((r1 j).2 W (i j w)).imp_right fun o => by rwa [nc, ← show _ = c from j.out.2.2.2], fun k w' => r2 j k W (i j w) (i k w')⟩⟩, fun δ d => ?_⟩
  obtain ⟨σ, s0, s1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d (norm_pos_iff.2 (prime_sq_mul_ne_zero_and_norm_le r0).1))
  obtain ⟨s1, s2⟩ := lt_min_iff.1 s1
  have s3 := fun j => sheet_shrink_radius (sh j) (norm_pos_iff.1 s0) (s2.le.trans (prime_sq_mul_ne_zero_and_norm_le r0).2)
  have : Nonempty (Quotient S) := ⟨⟦⟨_, v⟩⟧⟩
  choose! q k k' using fun V (m : V ∈ X.PP f {c}) => show ∃ j, A.IsDiscSheet₂ (u j) V σ (b j) ∧ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) V σ (b j) ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X (u j) j.out σ (b j) from ⟨⟦⟨V, m⟩⟧, (S.symm (Quotient.mk_out (s := S) ⟨V, m⟩)).elim fun s o => by
    have h := s3 ⟦⟨V, m⟩⟧
    have a := sheet_smul_of_normalizes h (normalizes_of_mem_group s.2)
    have y := mem_Fx_insert_Cs_iff.1 (l1_le h.2.1 s.2)
    have z := ev_smul_apply_of_fixes_c h.2.2.2.1.2.1.1.1 y.2 h.2.2.2.1.2.1.1.2.1
    rw [y.1, res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 s.2), h.2.2.2.1.2.2.1 _ s.2, show s.1 • _ = V from o] at a
    exact ⟨a, fun W w => ⟨(a.2.2.1.trans h.2.2.1.symm ▸ w.1 :), w.2⟩⟩⟩
  obtain ⟨F, fs, -, o⟩ := nearbyFibres_holds p X p2 A f c _ _ _ ht ft k
  obtain ⟨η, n0, o⟩ := Metric.eventually_nhds_iff.1 o
  refine ⟨η, n0, fun W w l => ?_⟩
  obtain ⟨V, m, s, a, y⟩ := o (by rwa [dist_eq_norm, ← nc]) W ⟨w.1, w.2.1, rfl⟩
  replace y := smul_mem_sheetPlaces (s3 _).2.2.2.1 (l1_le (s3 _).2.1) (inv_mem a) (k' V (fs m) y)
  rw [inv_smul_smul] at y
  exact ⟨_, ⟨PP_mono (closedBall_subset_closedBall s2.le) y.1, y.2⟩, by simpa using (norm_ev_le_of_mem_sheet (s3 _) y).trans s1.le⟩
theorem zeroLocus_condition_of_stabilizer {g : X.Ω} (y1 : ∀ s ∈ A.J, s g = g) (y2 : ∀ s ∈ X.PointwiseFixingSubgroup (insert f X.ConstantField₃), s g = g → s ∈ A.J) (y : ℂ_[p]) : zlC A f y ε := by
  by_cases o : ∃ x, algebraMap (Qb p) ℂ_[p] x = y
  · exact o.elim fun c e => e ▸ zeroLocus_condition_of_algebraic p2 ht ft e0 c
  have : (A.J.subgroupOf (X.PointwiseFixingSubgroup (insert f X.ConstantField₃))).FiniteIndex := ⟨(exists_fg_intermediateField_fx_eq ev_holds₂ p2 ht (l1_le ft) (go_geo A).2).1⟩
  have := Fintype.ofFinite (X.PointwiseFixingSubgroup (insert f X.ConstantField₃) ⧸ A.J.subgroupOf _)
  have R := isCosetRepresentativeSystem_out (X.PointwiseFixingSubgroup (insert f X.ConstantField₃)) A.J
  obtain ⟨β, b1, b2⟩ := eventually_places_over_disc_of_not_algebraic p2 ht R (l1_le ft) y1 y2 (not_exists.1 o)
  obtain ⟨η, n0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 (b2.and (eventually_comap.2 (Eventually.mono (((A.fin.choose_spec.1.image fun V => algebraMap (Qb p) ℂ_[p] (X.ev V f)).isClosed.isOpen_compl).mem_nhds fun ⟨_, _, q⟩ => o ⟨_, q⟩)
    fun x n y q => show ∀ W ∈ X.PP f {y}, W ∉ A.C from fun W w c => (A.fin.choose_spec.2 W c).elim fun s k => n ⟨_, k.2, (congrArg _ (smul_mem_PP_of_mem_Fx_insert_Cs (l1_le ft k.1) w).2.2).trans q⟩))))
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min n0 e0)
  obtain ⟨s0, s1⟩ := prime_sq_mul_ne_zero_and_norm_le (norm_pos_iff.1 r0)
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt y (norm_pos_iff.2 s0)
  rw [dist_eq_norm] at ha
  have pp : ∀ W, ∀ x ≥ ‖p ^ 2 * r‖, W ∈ X.PP (f - X.c a) (closedBall 0 x) ↔ W ∈ X.PP f Set.univ ∧ ‖X.ev W f - y‖ ≤ x := fun W x l => by
    rw [mem_PP_sub_c_iff, mem_PP_iff₂, mem_PP_iff₂, Set.mem_preimage, mem_closedBall_zero_iff, ← norm_algebraMap' ℂ_[p], map_sub, coe_Qb_eq_algebraMap]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, trivial⟩, by simpa using ultrametric_norm_sub_le₂ h.2.2 (ha.le.trans l)⟩, fun h => ⟨h.1.1, h.1.2.1, by simpa using padicComplex_norm_add_le_of_le₄ h.2 (ha.le.trans l)⟩⟩
  have tr := fun W (w : W ∈ X.PP (f - X.c a) (closedBall 0 ‖r‖)) => have o := (pp W _ s1).1 w
    (hε (y := algebraMap _ _ (X.ev W f)) (dist_eq_norm _ y ▸ o.2.trans_lt (r1.trans_le (min_le_left ..))) _ rfl).imp (· W ⟨o.1.1, o.1.2.1, rfl⟩) (· W ⟨o.1.1, o.1.2.1, rfl⟩)
  have nc := fun W w => (tr W w).2
  replace tr := fun W w => (tr W w).1
  choose V v0 sh using exists_sheet_ev_eq_zero p2 (transcendental_sub_const ht) (fixing_insert_sub_const (a := a) ▸ R) b1 (norm_pos_iff.1 r0) tr
  obtain ⟨i, i1, -⟩ := R.2 1 (one_mem _)
  have un : ∀ W ∈ X.PP (f - X.c a) (closedBall 0 ‖p ^ 2 * r‖), ∃! j, ‖X.ev W (β j) - 1‖ < 1 := fun W w => by
    obtain ⟨π, u, v⟩ := tr W (PP_mono (closedBall_subset_closedBall s1) w)
    refine (existsUnique_congr fun j => ?_).1 (u.existsUnique i)
    have := (v j i).2
    rw [b1 j _ (by simpa using i1)] at this
    exact ⟨fun e => by rwa [if_pos e] at this, fun e => by_contra fun n => by simpa [n] using ultrametric_norm_sub_lt₂ this e⟩
  refine ⟨_, inferInstance, fun _ => f - X.c a, β, V, p ^ 2 * r, y - a, ⟨ha.le, fun j c => (nc _ (v0 j ▸ (sh j).2.1.1) c).elim⟩, fun j => ⟨(l1_holds p X p2 A _ _ _ _ ⟨transcendental_sub_const ht, fun s m => mem_Fx_iff_forall_apply_eq.2 fun _ o => o ▸ (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (l1_le ft m))).1, v0 j, sh j, fun W w c => (nc W (v0 j ▸ w.1) c).elim⟩).1, fun W w =>
    ⟨((pp W _ le_rfl).1 (v0 j ▸ w.1)).imp (·.2.1) (·.trans (s1.trans (r1.trans_le (min_le_right ..)).le)), fun k w' => (un W (v0 j ▸ w.1)).unique w.2 w'.2⟩⟩, fun δ d => ⟨_, lt_min d (norm_pos_iff.2 s0), fun W w l => ?_⟩⟩
  have m := (pp W _ le_rfl).2 ⟨w, (lt_min_iff.1 l).2.le⟩
  exact (un W m).imp fun j o => ⟨⟨(v0 j).symm ▸ m, o.1⟩, by rw [ev_sub_const w.1 w.2.1, coe_Qb_eq_algebraMap, map_sub]; exact (congrArg _ (sub_sub_sub_cancel_right ..)).trans_le (lt_min_iff.1 l).1.le⟩
end ProPGrothendieck.CurvesOverTowers.M

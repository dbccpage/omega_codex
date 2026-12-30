import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.RootsOfUnityAction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
theorem s3_main {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {V : X.ValuationRings} (hp : p ≠ 2) (rc : IsUnramifiedContinuousRep X t B J (n := 0) 1) (ft : J ≤ X.PointwiseFixingSubgroup {t}) {ρ : Qb p} {b y : X.Ω}
    (sh : IsSheetOverDisc X t B J V ρ b) {J' : Set X.Au} (hN : ∀ g, g ∈ J' ↔ g ∈ J ∧ g y = y) (yp : ∀ s ∈ J, s (y ^ p) = y ^ p) (yV : X.ev V y = 1)
    (ym : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), y ∈ W) (yn : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W y ^ p - 1‖ ^ (p - 1) * p ^ p < 1) {g : X.Au} (gJ : g ∈ J) (gy : g y ≠ y) :
    ∃ b', IsSheetOverDisc X t B J' V ρ b' := by
  have le := re_le rc ft
  obtain ⟨q, U, u1, hU, hw⟩ := s3_poly (by simpa using (X.ep 1).1 : IsPrimitiveRoot (X.ζ 1) p)
  obtain ⟨n, hn⟩ := s3_kill hp rc ft sh fun W m => (aeval_mem_and_ev_aeval m.1 (ym W m) q).1
  have bm : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), b ∈ W ∧ (‖X.ev W b‖ < 1 ∨ ‖X.ev W b - 1‖ < 1) := fun W m => (sh.2.2.2.1 _ m.2.2).2.2 W ⟨m.1, m.2.1, rfl⟩
  have ee : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), X.ev W (b ^ n * aeval y q) = X.ev W b ^ n * X.ev W (aeval y q) := fun W m => by
    rw [place_ev_mul m.1 (pow_mem (bm W m).1 n) (aeval_mem_and_ev_aeval m.1 (ym W m) q).1, place_ev_pow m.1 (bm W m).1]
  have hw := fun W (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) => hw _ (yn W m)
  have in1 : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, X.ev W y ∈ U → W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (b ^ n * aeval y q) := fun W m u => ⟨m.1, by
    rw [ee W m.1, (aeval_mem_and_ev_aeval m.1.1 (ym W m.1) q).2]
    refine s3_mul ?_ (hU _ u).1
    clear hn ee
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact s3_mul ih m.2⟩
  have alt : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), ‖X.ev W (b ^ n * aeval y q)‖ < 1 ∨ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ X.ev W y ∈ U := fun W m => by
    rw [ee W m]
    rcases (bm W m).2 with l | l
    · exact .inl (hn W m l)
    refine ((hw W ⟨m, l⟩).1.symm).imp (fun a => ?_) fun a => ⟨⟨m, l⟩, a⟩
    have : ‖X.ev W b‖ = 1 := by
      have := s3_both ((norm_sub_rev _ _).trans_lt l)
      rwa [sub_sub_cancel_left, norm_neg] at this
    rwa [norm_mul, norm_pow, this, one_pow, one_mul, (aeval_mem_and_ev_aeval m.1 (ym W m) q).2]
  have out : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (b ^ n * aeval y q), W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ X.ev W y ∈ U := fun W m => (alt W m.1).resolve_left fun a => m.2.ne (s3_both a)
  have mv : ∀ s ∈ J, ∀ μ, s y = X.c μ * y → ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, μ * X.ev (s • W) y = X.ev W y := fun s a μ e W m => by
    have k := (smul_mem_sp_of_sh_of_le_fx_insert sh le a m).1
    rw [← place_ev_c_mul k.1 μ (ym _ k), ← e, ev_smul_apply_of_fixes_c m.1.1 (mem_Fx_insert_Cs_iff.1 (le a)).2 (ym W m.1)]
  refine ⟨b ^ n * aeval y q, sh.1, in1 V sh.2.1 (by rw [yV]; exact u1), fun s a => ?_, fun z m => ⟨(sh.2.2.2.1 z m).1, ?_, fun W w => ?_⟩, fun s a W w w' => ?_⟩
  · obtain ⟨a, e⟩ := (hN s).1 a
    rw [map_mul, map_pow, sh.2.2.1 s a, aeval_eq_sum_range, map_sum]
    simp only [Algebra.smul_def, map_mul, map_pow, e, ← c_eq_algebraMap₂, (mem_Fx_insert_Cs_iff.1 (le a)).2]
  · obtain ⟨W, w, e⟩ := (sh.2.2.2.1 z m).2.1
    obtain ⟨μ, a, u⟩ := (hw W w).2
    obtain ⟨ν, c, k⟩ := s3_root (yp g gJ)
    obtain ⟨i, hi⟩ := exists_pow_eq_of_pow_prime_eq_one c (fun o => gy (by rw [k, o, map_one, one_mul])) (show μ⁻¹ ^ p = 1 by rw [inv_pow, a, inv_one])
    have gi : ∀ i : ℕ, (g ^ i) y = X.c (ν ^ i) * y := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, (mem_Fx_insert_Cs_iff.1 (le gJ)).2, k, pow_succ, map_mul, mul_assoc]
    have j := pow_mem gJ i
    refine ⟨g ^ i • W, in1 _ (smul_mem_sp_of_sh_of_le_fx_insert sh le j w) ?_, (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {z}) (le j) ⟨w.1.1, w.1.2.1, e⟩).2.2⟩
    rwa [← mv _ j _ (gi i) W w, hi, mul_inv_cancel_left₀ (norm_pos_iff.1 (by rw [s3_n1 a]; exact one_pos))] at u
  · have k : W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖) := PP_mono (Set.singleton_subset_iff.2 m) w
    exact ⟨mul_mem (pow_mem (bm W k).1 n) (aeval_mem_and_ev_aeval k.1 (ym W k) q).1, (alt W k).imp_right fun a => (in1 W a.1 a.2).2⟩
  · have j := sh.2.2.2.2 s a W (out W w).1 (out _ w').1
    obtain ⟨μ, c, k⟩ := s3_root (yp s j)
    have := (hU _ (out _ w').2).2 μ c (by rw [mv s j μ k W (out W w).1]; exact (out W w).2)
    exact (hN s).2 ⟨j, by rw [k, this, map_one, one_mul]⟩
theorem s3_of (hR : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine) (s0 : ProPGrothendieck.HyperbolicCurves.S0) : ProPGrothendieck.HyperbolicCurves.S3 := by
  intro p _ X hp Q _ _ _ _ _ _ A N Δ V ρ b sh _ N' y hN yp yV ym yn
  by_cases fx : ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, g y = y
  · have : A.LayerAutomorphismSet N' = A.LayerAutomorphismSet N.toSubgroup := Set.ext fun g => (hN g).trans ⟨fun a => a.1, fun a => ⟨a, fx g a⟩⟩
    exact ⟨b, by unfold Cu.LayerPlaceCondition; rw [this]; exact sh⟩
  push Not at fx
  obtain ⟨g, gJ, gy⟩ := fx
  obtain ⟨J, hJ, -, mp⟩ := (hR.1 p X hp A.t A.B A.J Q A.π A.mp N).1
  have mp := mp Q id continuousOn_id fun _ _ _ _ => rfl
  have eJ : A.LayerAutomorphismSet N.toSubgroup = J := Set.ext fun s => (hJ s).symm
  unfold Cu.LayerPlaceCondition at sh ⊢
  unfold Cu.LayerFunctionSet at yp
  rw [eJ] at sh hN gJ yp
  exact s3_main hp mp.rc mp.ft sh hN yp yV ym (fun W m => yn ⟨W, mem_pp_compl_of_mem_sp sh m⟩ m) gJ gy
end ProPGrothendieck.HyperbolicCurves

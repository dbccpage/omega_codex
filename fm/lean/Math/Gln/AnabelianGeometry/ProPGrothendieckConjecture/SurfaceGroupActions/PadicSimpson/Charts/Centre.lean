import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.ExponentialNaturality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
theorem th_eq_of_hg (hu : FirstAuxiliaryReduction) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {V} (hV : V ∈ X.PP t Bᶜ) {θ} (k : IsHiggsFieldAt X t ρ V θ) :
    th X t ρ V = θ := (hu p X hp t B J n ρ h V hV).unique (Classical.epsilon_spec ⟨θ, k⟩) k
theorem map_pow_of_rc {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {s} (hs : s ∈ J) (N : ℕ) : ρ (s ^ N) = ρ s ^ N := by
  induction N with
  | zero => simpa using h.2.2.2.1
  | succ N ih => rw [pow_succ, h.2.2.2.2.1 _ (pow_mem hs N) _ hs, ih, pow_succ]
theorem chart_centre_valuation_ev {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} {t B} {a b : Qb p} (b0 : b ≠ 0) (y : c.Y0 ⊆ X.PP t Bᶜ) {W : X.ValuationRings} (hW : W ∈ c.Y) {u u'} (h : IsParameterWithDlog t B W u u') :
    X.ev W (c.τ 0) = 0 ∧ (t = X.c a + X.c b * c.τ 0 → t ∈ W ∧ X.ev W t = a ∧ u = t - X.c a ∧ u' = u ∧ W.valuation u = W.valuation (c.τ 0) ∧ X.ev W (u' / (t - X.c a)) = 1) ∧
      (t = X.c a + X.c b / c.τ 0 → t ∉ W ∧ u = t⁻¹ ∧ u' = -t ∧ W.valuation u = W.valuation (c.τ 0) ∧ u' / (t - X.c a) ∈ W ∧ X.ev W (u' / (t - X.c a)) = -1) := by
  have z : X.ev W (c.τ 0) = 0 := by_contra fun n => by
    have := y ⟨hW.1, hW.2.1, hW.2.2, n⟩
    rcases h with h | h
    exacts [this.2.2 h.1.2.2, h.2.1 this.2.1]
  have v := hW.1
  have T0 := tower_tau_ne_zero c 0
  have cb : X.c b ≠ 0 := by simpa using b0
  have lin : ∀ a b : Qb p, X.c a + X.c b * c.τ 0 ∈ W ∧ X.ev W (X.c a + X.c b * c.τ 0) = a := fun a b => by
    have k := mul_mem (c_mem_valuationSubring v b) hW.2.1
    exact ⟨add_mem (c_mem_valuationSubring v a) k, by rw [place_ev_add v (c_mem_valuationSubring v a) k, place_ev_c_mul v b hW.2.1, placeValue_const v, z]; simp⟩
  refine ⟨z, fun e => ?_, fun e => ?_⟩
  · have m := lin a b
    rw [← e] at m
    obtain ⟨-, h1, h2⟩ := h.resolve_right fun h => h.2.1 m.1
    rw [m.2] at h1
    have e' : t - X.c a = X.c b * c.τ 0 := by rw [e]; ring
    refine ⟨m.1, m.2, h1, h2, by rw [h1, e', map_mul, valuation_c_eq_one v b0, one_mul], ?_⟩
    rw [h2, h1, div_self (by rw [e']; exact mul_ne_zero cb T0), placeValue_one v]
  · have e' : t * c.τ 0 = X.c b + X.c a * c.τ 0 := by rw [e]; field_simp; ring
    have m := lin b a
    rw [← e'] at m
    have n : t ∉ W := fun k => b0 (by rw [← m.2, place_ev_mul v k hW.2.1, z, mul_zero])
    obtain ⟨-, -, h1, h2⟩ := h.resolve_left fun h => n h.1.2.1
    have u1 := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨m.1, m.2 ▸ b0⟩
    have q : u' / (t - X.c a) = X.c (-1) + X.c (-a / b) * c.τ 0 := by
      rw [h2, e]; simp only [map_neg, map_div₀, map_one, add_sub_cancel_left]; field_simp; ring
    exact ⟨n, h1, h2, by rw [h1, map_inv₀]; rw [map_mul] at u1; exact inv_eq_of_mul_eq_one_right u1, q ▸ lin _ _⟩
theorem lp_th : W0 → KummerCocyclesFixedFields → CircleChartsWithDerivation → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerRules → FieldOnChart := by
  intro w km ck re he hu cr p _ X hp c M t B J n ρ a hρ hJ y ⟨b, hb⟩
  obtain ⟨oj, cc⟩ := ((re p X hp).2.1 t B J n ρ hρ hJ).2 c M y ⟨a, b, hb⟩
  obtain ⟨d, η, S, -, hS, -, h⟩ := he p X hp c M J n _ oj cc
  obtain ⟨D, hD⟩ := (ck p X hp t hρ.1).1
  have b0 := coeff_ne_zero_of_transcendental hρ.1 hb
  have T0 := tower_tau_ne_zero c 0
  have cb : X.c b ≠ 0 := by simpa using b0
  have Dc : ∀ a, D (X.c a) = 0 := fun a => D.map_algebraMap a
  obtain ⟨σ, s2, s1, s3, s4⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ D (c.τ 0) / c.τ 0 = σ / (t - X.c a) ∧ (∀ W ∈ c.Y0, X.ev W t - a ≠ 0) ∧
      ∀ W ∈ c.Y, ∀ u u', IsParameterWithDlog t B W u u' → W.valuation u = W.valuation (c.τ 0) ∧ X.ev W (u' / (t - X.c a)) = σ := by
    have ev : ∀ W ∈ c.Y0, X.ev W t - a = X.ev W (t - X.c a) := fun W m => by rw [place_ev_sub m.1 (y m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1]
    rcases hb with e | e
    · have e' : t - X.c a = X.c b * c.τ 0 := by rw [e]; ring
      refine ⟨1, rfl, ?_, fun W m => ?_, fun W m u u' k => by simpa using ((chart_centre_valuation_ev b0 y m k).2.1 e).2.2.2.2⟩
      · have := congrArg D e'
        simp only [map_sub, Derivation.leibniz, Dc, hD, smul_eq_mul] at this
        rw [e']; field_simp; linear_combination (exp := 1) -this
      · rw [ev W m, e', place_ev_c_mul m.1 b m.2.1]; exact mul_ne_zero b0 m.2.2.2
    · have e' : (t - X.c a) * c.τ 0 = X.c b := by rw [e]; field_simp; ring
      refine ⟨-1, rfl, ?_, fun W m z => ?_, fun W m u u' k => by have := (chart_centre_valuation_ev b0 y m k).2.2 e; simpa using ⟨this.2.2.2.1, this.2.2.2.2.2⟩⟩
      · have := congrArg D e'
        simp only [map_sub, Derivation.leibniz, Dc, hD, smul_eq_mul] at this
        have : t - X.c a ≠ 0 := fun z => cb (by rw [← e', z, zero_mul])
        push_cast; field_simp; linear_combination (exp := 1) ‹_ = (0 : X.Ω)›
      · exact b0 (by rw [← placeValue_const m.1 b, ← e', place_ev_mul m.1 (sub_mem (y m).2.1 (c_mem_valuationSubring m.1 a)) m.2.1, ← ev W m, z, zero_mul])
  have A : ∀ W : c.Y, W.1 ∈ c.Y0 → (σ • (d.1 * η * d⁻¹.1)).map (M.e W) = ((X.ev W t - a : Qb p) : ℂ_[p]) • th X t ρ W := fun W m => by
    have ev : X.ev W (t - X.c a) = X.ev W t - a := by rw [place_ev_sub m.1 (y m).2.1 (c_mem_valuationSubring m.1 a), placeValue_const m.1]
    have q : X.ev W (D (c.τ 0) / c.τ 0) = σ / (X.ev W t - a) := by
      rw [s1, ← map_intCast X.c, (div_mem_and_ev_div m.1 (c_mem_valuationSubring m.1 _) (sub_mem (y m).2.1 (c_mem_valuationSubring m.1 a)) (ev ▸ s3 W m)).2, placeValue_const m.1, ev]
    rw [th_eq_of_hg hu hp hρ (y m) (θ := ((X.ev W (D (c.τ 0) / c.τ 0) : Qb p) : ℂ_[p]) • (d.1 * η * d⁻¹.1).map (M.e W)) ⟨c, M, W, S, d, η, D, rfl, m, hS.1, hD, ⟨a, b, hb⟩,
      ((Matrix.isUnit_iff_isUnit_det _).1 (d.isUnit.map (M.e W).mapMatrix)).ne_zero, by rw [smul_mul_assoc, ← Matrix.map_mul]; simp, fun s hs => (h s hs).2⟩, smul_smul, q]
    have : ((X.ev W t - a : Qb p) : ℂ_[p]) * ((σ / (X.ev W t - a) : Qb p) : ℂ_[p]) = σ := by
      rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_mul, mul_div_cancel₀ _ (s3 W m), map_intCast]
    rw [this, Int.cast_smul_eq_zsmul]
    exact map_zsmul (M.e W).mapMatrix _ _
  refine ⟨σ • (d.1 * η * d⁻¹.1), A, fun s hs => ?_, fun W r u' hP hr s hs x hW hx => ?_⟩
  · generalize σ • (d.1 * η * d⁻¹.1) = Θ at A
    have g := hρ.2.2.1 hs
    have st : s.1 t = t := mem_Fx_iff_forall_apply_eq.1 (hJ hs) t rfl
    suffices H : ∀ W : c.Y, W.1 ∈ c.Y0 → ((ρ s).map M.k * Θ.map (s • ·)).map (M.e W) = (Θ * (ρ s).map M.k).map (M.e W) from
      Matrix.ext fun i j => eq_of_forall_Y0_e_eq w hp M fun W m => congrFun (congrFun (H W m) i) j
    intro W m
    have m' := smul_mem_Y0_of_mem_G (inv_mem s.2) m
    let V : c.Y := ⟨_, Y0_subset_Y m'⟩
    have e : W.1 = s.1 • V.1 := by simp [V]
    have k : ((ρ s).map M.k).map (M.e W) = ρ s := Matrix.ext fun i j => M.ek _ _
    have l : (Θ.map (s • ·)).map (M.e W) = Θ.map (M.e V) := Matrix.ext fun i j => e_smul_eq_of_mem_fx_Cs M g V W e _
    have et : X.ev W t = X.ev V t := by rw [e, ← ev_smul_apply_of_fixes_c V.2.1 (fun a => mem_Fx_iff_forall_apply_eq.1 g _ ⟨a, rfl⟩) (y m').2.1, st]
    rw [Matrix.map_mul, Matrix.map_mul, k, l, A W m, A V m', et, mul_smul_comm, smul_mul_assoc, e, ((cr p X hp t B J V (y m')).1 n ρ ρ).2 hρ s hs st]
  · have fi := finiteIndex_Fx_subgroupOf w.ev hp hρ.1 hJ hS.1
    obtain ⟨N, N0, -, hN⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero (⟨s, hs⟩ : J)
    refine ⟨N, N0.ne', ?_⟩
    have sJ := pow_mem hs N
    let s' : c.G := ⟨s ^ N, (oj.1 sJ).1⟩
    have g : s ^ N ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := hρ.2.2.1 sJ
    obtain ⟨-, -, h2, h3⟩ := h s' (by rw [Fx_union_eq_inf]; exact ⟨hN, g⟩)
    have W' : s ^ N • W.1 = W.1 := (MulAction.stabilizer X.Au W.1).pow_mem hW N
    obtain ⟨v1, v2⟩ := s4 W W.2 _ _ hP
    have r0 : r 0 ≠ 0 := fun z => T0 (by rwa [z, map_zero, eq_comm, Valuation.zero_iff] at v1)
    have fr : ∀ s ∈ J, s ∈ X.PointwiseFixingSubgroup (insert (r 0) X.ConstantField₃) := fun s hs => by
      have st : s t = t := mem_Fx_iff_forall_apply_eq.1 (hJ hs) t rfl
      have sc : ∀ a, s (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 (hρ.2.2.1 hs) _ ⟨a, rfl⟩
      refine mem_Fx_insert_Cs_iff.2 ⟨?_, sc⟩
      rcases hP with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> simp [e, st, sc]
    have kx : c.κ (s ^ N) = N * x := by
      have k1 := ((km p X hp).2.1 c.τ T0 c.rt _ (mem_fx_insert_tau_iff.2 ⟨s'.2, g⟩)).2.2.2 r W 1 _ hr (mem_Fx_insert_Cs_iff.1 (fr _ sJ)).1 W.2.1 W' (by simpa using v1) ((w.ku p X hp c).1 _ s'.2).1
      have k2 := ((km p X hp).2.1 r r0 hr _ (fr _ hs)).2.2.1 x N hx
      simpa using ((km p X hp).2.1 r r0 hr _ (fr _ sJ)).1.unique k1 k2
    let dW := Units.map (M.e W).mapMatrix.toMonoidHom d
    let f : Mx (Fin n) M.A →+* Matrix (Fin n) (Fin n) ℂ_[p] := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct dW)).comp (M.e W).mapMatrix
    have fa : ∀ y : Matrix (Fin n) (Fin n) M.A, f y = (d.1 * y * d⁻¹.1).map (M.e W) := fun y => by rw [Matrix.map_mul, Matrix.map_mul]; rfl
    have fq : ∀ (a : ℚ_[p]) (y : Matrix (Fin n) (Fin n) M.A), f (a • y) = a • f y := fun a y => by
      rw [fa, fa, mul_smul_comm, smul_mul_assoc]; exact Matrix.ext fun i j => eval_padic_smul M W a _
    have fc : Continuous f := by
      have : Continuous fun y : Matrix (Fin n) (Fin n) M.A => (d.1 * y * d⁻¹.1).map (M.e W) := Continuous.matrix_map (by fun_prop) (continuous_e₂ M W)
      exact this.congr fun y => (fa y).symm
    have E : (d.1 * exp ((c.κ s' : ℚ_[p]) • η) * d⁻¹.1).map (M.e W) = exp (f ((c.κ s' : ℚ_[p]) • η)) := (fa _).symm.trans <|
      map_exp_of_norm_le_inv_prime w.ex hp (E := Mx (Fin n) M.A) (Mx.one_le (norm_one_completion M).le) f fc fq ((Mx.le_iff _ (by positivity)).2 h2)
    have k : ((ρ s').map M.k).map (M.e W) = ρ s' := Matrix.ext fun i j => M.ek _ _
    have l : (d.1.map (s' • ·)).map (M.e W) = d.1.map (M.e W) := Matrix.ext fun i j => e_smul_eq_of_mem_fx_Cs M g W W W'.symm _
    rw [← h3, Matrix.map_mul, Matrix.map_mul, k, l, mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one, fq, fa] at E
    rw [← map_pow_of_rc hρ hs]
    refine E.trans (congrArg exp ?_)
    have z : (σ • (d.1 * η * d⁻¹.1)).map (M.e W) = σ • (d.1 * η * d⁻¹.1).map (M.e W) := map_zsmul (M.e W).mapMatrix _ _
    rw [z, v2, ← Int.cast_smul_eq_zsmul ℂ_[p], smul_smul, PadicComplex.coe_eq, map_intCast, mul_assoc _ (σ : ℂ_[p]), ← Int.cast_mul, s2, Int.cast_one, mul_one, ← map_natCast (zC p), ← map_mul, ← kx]
    exact (algebraMap_smul ℂ_[p] _ _).symm
end ProPGrothendieck.PadicSimpsonCocycles

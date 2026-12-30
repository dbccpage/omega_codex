import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.PowerSeriesConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCoverCoordinates
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (s : Bool) {f g : ℂ_[p]⟦X⟧} {C : ℝ}

theorem Cv.ev_hondaLog {x : ℂ_[p]} (h : ‖x‖ < 1) : ev (HondaQuasiLog₂ p 0) x = P.Honda.lg p 2 x := (hasSum_coeff_Lg 0 h).tsum_eq.trans (by simp)

theorem Cv.norm_lg_sub_lg {x y : ℂ_[p]} (hy : ‖y‖ < 1) (e : ‖x - y‖ ≤ ‖(p : ℂ_[p])‖) : ‖P.Honda.lg p 2 x - P.Honda.lg p 2 y‖ = ‖x - y‖ := by
  by_cases h : x = y; · simp [h]
  exact EllipticFunctions.Ser.norm_eq (((mixed p).norm_hondaLog_sub_sub_le ((mixed p).near_lt hy e) hy e).trans_lt (mul_lt_of_lt_one_left (norm_sub_pos_iff.2 h) (mixed p).lt))

theorem Cv.lev_eq {x : 𝔈.X} {t} (lt : ‖t‖ < 1) (h : ‖t - 𝔈.D.T x () (ppow p (rot s))‖ ≤ (p : ℝ)⁻¹) (e : P.Honda.lg p 2 t = 𝔈.q s x) :
    lev 𝔈 s x = t := by
  obtain ⟨a, b⟩ := Classical.epsilon_spec (p := fun t => ‖t - 𝔈.D.T x () (ppow p (rot s))‖ ≤ (p : ℝ)⁻¹ ∧ ev (HondaQuasiLog₂ p 0) t = 𝔈.q s x)
    ⟨t, h, (ev_hondaLog lt).trans e⟩
  have d := (EllipticFunctions.Ser.sub_le a h).trans Std.np.ge
  rw [sub_sub_sub_cancel_right] at d
  rw [← norm_sub_eq_zero_iff, lev, ← norm_lg_sub_lg lt d, ← ev_hondaLog ((mixed p).near_lt lt d), b, e, sub_self, norm_zero]

theorem Cv.isHonda : 𝔈.IsHondaProjection s (lev 𝔈 s) := by
  obtain ⟨y, h⟩ := 𝔈.exists_isHonda s
  rwa [show lev 𝔈 s = y from funext fun x => lev_eq 𝔈 s (h.range.le ⟨x, rfl⟩) (h.near x) (by
    rw [← (h.log x).tsum_eq]; simp only [P.Honda.lg, pow_mul])]

theorem range_lev : Set.range (lev 𝔈 s) = {t | ‖t‖ < 1} := (Cv.isHonda 𝔈 s).range

theorem Cv.lev_lt (x) : ‖lev 𝔈 s x‖ < 1 := (range_lev 𝔈 s).le ⟨x, rfl⟩

theorem Cv.hondaLog_levelPoint (x) : P.Honda.lg p 2 (lev 𝔈 s x) = 𝔈.q s x := by
  rw [← ((isHonda 𝔈 s).log x).tsum_eq]; simp only [P.Honda.lg, pow_mul]

theorem lev_spec (x : 𝔈.X) : ‖lev 𝔈 s x - 𝔈.D.T x () (ppow p (rot s))‖ ≤ (p : ℝ)⁻¹ ∧ ev (HondaQuasiLog₂ p 0) (lev 𝔈 s x) = 𝔈.q s x :=
  ⟨(Cv.isHonda 𝔈 s).near x, (Cv.ev_hondaLog (Cv.lev_lt 𝔈 s x)).trans (Cv.hondaLog_levelPoint 𝔈 s x)⟩

theorem lev_eq_iff (x y : 𝔈.X) : lev 𝔈 s x = lev 𝔈 s y ↔ ∃ a : Q2 p, ‖a‖ ≤ 1 ∧ x = y + a • 𝔈.ξ s := (Cv.isHonda 𝔈 s).eq_iff x y

theorem Cv.cg (x) : Tower₄.CongruentModP (P.Phase.frobeniusZPow p (rot s) (𝔈.toPt x).c) (lev 𝔈 s x) :=
  ⟨Tower₄.norm_frobenius_le_one (𝔈.toPt x).lt.le _, by rw [𝔈.c_toPt, ← Tower₄.T_eq, norm_sub_rev, Std.np]; exact (lev_spec 𝔈 s x).1⟩

theorem Cv.lev_law (a : Z2 p) (x y) : lev 𝔈 s (Std.zq a • x + y) = (Std.PadicComplexEvaluation p s).law a (lev 𝔈 s x) (lev 𝔈 s y) := by
  have l := lev_lt 𝔈 s
  have h := Std.cg_law (s := s) (i := 0) a (x := 𝔈.toPt x) (y := 𝔈.toPt y) (u := ⟨_, l x⟩) (v := ⟨_, l y⟩)
  rw [mul_zero, add_zero, ← Std.cast_smul_compat, ← 𝔈.toPt.map_smul, ← map_add, 𝔈.c_toPt (_ + _), P.Honda.IntegralType.Pt.c_op] at h
  refine lev_eq 𝔈 s ((Std.PadicComplexEvaluation p s).law_lt a (l x) (l y)) ?_ ?_
  · rw [Tower₄.T_eq, norm_sub_rev, ← Std.np]; exact (h (cg 𝔈 s x) (cg 𝔈 s y)).2
  · rw [(mixed p).hondaLog_law _ a (l x) (l y), hondaLog_levelPoint, hondaLog_levelPoint, map_add, 𝔈.q_smul]; rfl

def Cv.proj : 𝔈.X →+ (Std.PadicComplexEvaluation p s).Pt := .mk' (fun x => ⟨_, lev_lt 𝔈 s x⟩) fun x y => P.Honda.IntegralType.Pt.ext (by
  simpa only [map_one, one_smul, P.Honda.IntegralType.Pt.c_add] using lev_law 𝔈 s 1 x y)

theorem lev_zero : lev 𝔈 s 0 = 0 := congrArg P.Honda.IntegralType.Pt.c (Cv.proj 𝔈 s).map_zero

theorem exists_law {a : Q2 p} (ha : ‖a‖ ≤ 1) (hf : SeriesBoundedBy f 1) (hg : SeriesBoundedBy g 1) (f0 : ‖constantCoeff f‖ < 1) (g0 : ‖constantCoeff g‖ < 1) :
    ∃ h, SeriesBoundedBy h 1 ∧ ‖constantCoeff h‖ < 1 ∧
      ∀ x y t, ‖t‖ < 1 → lev 𝔈 s x = ev f t → lev 𝔈 s y = ev g t → lev 𝔈 s (a • x + y) = ev h t := by
  obtain ⟨a, rfl⟩ := Std.exists_zq_eq_of_norm_le_one ha
  have : ∀ U, ∃ h, SeriesBoundedBy h 1 ∧ ∀ t, ‖t‖ < 1 → ev h t = (Std.PadicComplexEvaluation p s).ev ![ev f t, ev g t] U := fun U => by
    refine MvPolynomial.induction_on U (motive := fun U => ∃ h, SeriesBoundedBy h 1 ∧ ∀ t, ‖t‖ < 1 → ev h t = (Std.PadicComplexEvaluation p s).ev ![ev f t, ev g t] U)
      (fun a => ⟨_, EllipticFunctions.Ser.CoeffsBoundedBy₂.C ((Std.PadicComplexEvaluation p s).le a), by simp [Cv.ev_C]⟩)
      (fun _ _ ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨_, a.add c, fun t h => by rw [ev_add a.conv c.conv h, map_add, b t h, d t h]⟩) fun _ i ⟨u, a, b⟩ => ?_
    have c : SeriesBoundedBy (![f, g] i) 1 := by fin_cases i <;> assumption
    exact ⟨_, (EllipticFunctions.Ser.IntegralSeries₂ _).mul_mem a c, fun t h => by rw [ev_mul a.conv c.conv h, map_mul, b t h]; fin_cases i <;> simp⟩
  choose u hu e using this
  obtain ⟨h, l, e⟩ := Cv.exists_lim (F := fun t => (Std.PadicComplexEvaluation p s).law a (ev f t) (ev g t)) (fun n => hu (P.Honda.pol p 2 a n)) (by
    filter_upwards [Cv.near_one f0, Cv.near_one g0] with r ⟨r0, fr, r1⟩ ⟨_, gr, _⟩ n x hx
    rw [e _ x (hx.trans_lt r1), norm_sub_rev]
    exact (((Std.PadicComplexEvaluation p s).law_spec a r1 (Cv.ev_le_self hf fr.le r1 hx) (Cv.ev_le_self hg gr.le r1 hx)).2 n).trans
      (pow_le_pow_of_le_one r0.le r1.le (by omega)))
  refine ⟨h, l, ?_, fun x y t ht a b => by rw [Cv.lev_law, a, b, e t ht]⟩
  rw [← Cv.ev_zero, e 0 (by simp), Cv.ev_zero, Cv.ev_zero]; exact (Std.PadicComplexEvaluation p s).law_lt a f0 g0

theorem Cv.const_dLg : constantCoeff (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]; simpa using coeff_pow_Lg (p := p) 0 0

theorem Cv.le_inv : SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))⁻¹ 1 := .inv (by simpa using derivative_hondaLog_bound (p := p) 0) (by simp [const_dLg])

theorem Cv.derivative_eq (g) : CompatibilityTheory.PowerSeries.derivative ℂ_[p] g = 𝔈.per s s • (der 𝔈 s g * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)) := by
  rw [der, smul_mul_assoc, smul_inv_smul₀ (𝔈.per_ne_zero s s), mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [const_dLg]), mul_one]

theorem Conv.der (h : Conv g) : Conv (der 𝔈 s g) := ((conv_derivative.2 h).mul Cv.le_inv.conv).smul _

theorem le_der_iff : SeriesBoundedBy (der 𝔈 s g) C ↔ SeriesBoundedBy (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g) (‖𝔈.per s s‖ * C) :=
  ⟨fun h => by simpa [← Cv.derivative_eq] using (h.mul (derivative_hondaLog_bound 0)).smul (𝔈.per s s),
    fun h => by simpa [der, 𝔈.per_ne_zero] using (h.mul Cv.le_inv).smul (𝔈.per s s)⁻¹⟩

theorem derivation_hondaLog : der 𝔈 s (HondaQuasiLog₂ p 0) = (𝔈.per s s)⁻¹ • 1 := by rw [der, PowerSeries.mul_inv_cancel _ (by simp [Cv.const_dLg])]

theorem exists_affine (h : Conv g) {a : Q2 p} (ha : ‖a‖ ≤ 1) (y : 𝔈.X) : ∃ G, Conv G ∧
    ∀ x r, ev ((der 𝔈 s)^[r] G) (lev 𝔈 s x) = e2 s a ^ r * ev ((der 𝔈 s)^[r] g) (lev 𝔈 s (a • x + y)) := by
  have l := Cv.lev_lt 𝔈 s
  obtain ⟨f, hf, f0, e⟩ := exists_law 𝔈 s ha EllipticFunctions.Ser.X_mem (EllipticFunctions.Ser.CoeffsBoundedBy₂.C (l y).le) (by simp) (by simpa using l y)
  have e := fun x => e x y _ (l x) (Cv.ev_X _).symm (Cv.ev_C _ _).symm
  have chain : ∀ {G g c d}, Conv G → Conv g → (∀ x, ev G (lev 𝔈 s x) + d = c * ev g (lev 𝔈 s (a • x + y))) → ∀ x,
      ev (CompatibilityTheory.PowerSeries.derivative _ G) (lev 𝔈 s x) = c * (ev (CompatibilityTheory.PowerSeries.derivative _ g) (lev 𝔈 s (a • x + y)) * ev (CompatibilityTheory.PowerSeries.derivative _ f) (lev 𝔈 s x)) := by
    intro G g c d hG hg k x
    refine ((hG.hasDerivAt (l x)).add_const d).unique
      ((((hg.hasDerivAt (l _)).comp_of_eq _ (hf.conv.hasDerivAt (l x)) (e x)).const_mul c).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_norm.tendsto _).eventually_lt_const (l x)] with t ht
    obtain ⟨x, rfl⟩ := (range_lev 𝔈 s).ge ht
    rw [k, e]; rfl
  obtain ⟨G, hG, -, eG⟩ := h.exists_comp hf f0
  refine ⟨G, hG, fun x r => ?_⟩
  induction r generalizing x with
  | zero => simp [eG _ (l x), e]
  | succ r ih =>
    have it : ∀ {g}, Conv g → Conv ((der 𝔈 s)^[r] g) := fun h => Set.MapsTo.iterate (s := {g | Conv g}) (fun _ => Conv.der 𝔈 s) r h
    have A := chain (it hG) (it h) (fun x => (add_zero _).trans (ih x)) x
    have B := chain (c := 1) (d := 𝔈.q s y) ((converges_hondaLog 0).smul (e2 s a)) (converges_hondaLog 0)
      (fun x => by simp only [ev_smul, (lev_spec 𝔈 s _).2, map_add, 𝔈.q_smul, one_mul]) x
    have d := (derivative_hondaLog_bound (p := p) 0)
    rw [Derivation.map_smul, ev_smul] at B
    rw [Cv.derivative_eq 𝔈 s (_^[r] G), Cv.derivative_eq 𝔈 s (_^[r] g), ev_smul, ev_smul, ev_mul ((it hG).der 𝔈 s) d.conv (l _),
      ev_mul ((it h).der 𝔈 s) d.conv (l _)] at A
    rw [pow_zero] at d
    simp only [Function.iterate_succ_apply']
    refine mul_left_cancel₀ (mul_ne_zero (𝔈.per_ne_zero s s)
      (norm_ne_zero_iff.1 (((Cv.val d (l x)).norm_eq d (by simp [Cv.const_dLg])).trans_ne one_ne_zero))) ?_
    linear_combination A - 𝔈.per s s * e2 s a ^ r * ev (der 𝔈 s ((der 𝔈 s)^[r] g)) (lev 𝔈 s (a • x + y)) * B

theorem norm_ev_Lg_one_sub_le (x : 𝔈.X) : ‖ev (HondaQuasiLog₂ p 1) (lev 𝔈 s x) - p ^ rot s * 𝔈.q (!s) x‖ ≤ (p : ℝ)⁻¹ := by
  rw [ev, (Cv.hasSum_coeff_Lg 1 (Cv.lev_lt 𝔈 s x)).tsum_eq, norm_sub_rev, ← Std.np, 𝔈.quasiLog_eq_hondaQuasiLog, ← zpow_natCast, ← Std.Lg_frobenius_even, P.Phase.frobenius_frobenius]
  have := (Cv.cg 𝔈 s x).pow (p ^ 1)
  rw [P.Phase.frobenius_pow_prime_pow, 𝔈.c_toPt] at this
  exact Std.norm_Lg_sub_lg_le (Tower₄.norm_frobenius_lt_one (Tower₄.co_lt _ _ _) _) (by cases s <;> exact this)

end ArtinSoluble.L.Op.EllipticFunctions

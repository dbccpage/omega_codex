import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Pointwise
theorem symplectic_smul_left₂ {R : Type} [CommRing R] {h : ℕ} (a : R) (u v : Ix h → R) : sy (a • u) v = a * sy u v := by
  simp only [sy, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
section
variable {p h : ℕ} {C : Type} [NormedField C] [CharZero C] [Algebra SeriesGrowthTranscendence.Ab C] {α y : Ix h → C} {Φ : (Ix h → SeriesGrowthTranscendence.Ab) → Submodule C (Ix h → C)} {c c' : ℝ}
theorem row_mono_of_abs_le {θ : ℝ} {F} (H : Row p α y Φ θ c F) (l : |c| ≤ c') : Row p α y Φ θ c' F := by
  refine ⟨fun i j n a k m => (H.gr i j n a k m).trans ?_, H.alt, H.ker, H.tor, H.kos, H.one⟩
  have : (0 : ℝ) ≤ p ^ (n * θ) := by positivity
  rw [one_mul, one_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_pow, abs_mul, abs_of_nonneg this]
  gcongr
theorem db_mono_of_abs_le (H : HasDoubleZeroRow p α y Φ c) (l : |c| ≤ c') : HasDoubleZeroRow p α y Φ c' := H.imp fun _ H => row_mono_of_abs_le H l
theorem gd_mono_of_abs_le {n : ℕ} {η : ℝ} (e : 0 < η) (H : Gd p α Φ n c (c / η)) (l : |c| ≤ c') : Gd p α Φ n c' (c' / η) := by
  obtain ⟨y, F, a, b, d⟩ := H
  have k : c ≤ c' := (le_abs_self c).trans l
  exact ⟨y, F, fun i => row_mono_of_abs_le (a i) l, fun i j => (b i j).trans k, fun v δ z s t i j => (d v δ z s t i j).trans (by gcongr)⟩
end
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace}
theorem ordw_eq_ord_of_unramified (x : M.x ∈ P.1) (e : CoordinatisedFunctionField.e P = 1) {f : M.F} (n : f ≠ 0) : formOrder₂ P f = ord P f := by
  have := ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨x, rfl⟩)
  have h := ordw_mul_eq_ord_add_ordw P n one_ne_zero
  rw [mul_one] at h
  omega
theorem div_sq_mem_place_of_ev_dx_eq_zero (x : M.x ∈ P.1) (e : CoordinatisedFunctionField.e P = 1) {f : M.F} (m : f ∈ P.1) (a : CoordinatisedFunctionField.ev P f = 0) (b : CoordinatisedFunctionField.ev P (dx k _ f) = 0) :
    f / (M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) ^ 2 ∈ P.1 := by
  by_cases n : f = 0
  · rw [n, zero_div]; exact zero_mem _
  have h1 := ((valuation_lt_one_iff_ord_pos₂ P f).1 ((place_ev_eq_zero_iff P m).1 a)).resolve_left n
  obtain ⟨h2, h3⟩ := ordw_dx_eq_ord_sub_one P h1.ne'
  rw [ordw_eq_ord_of_unramified x e h2] at h3
  have h4 := mt (place_ev_ne_zero_iff P (dx k _ f)).2 (not_not.2 b)
  have h5 := e_some ((xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨x, rfl⟩)
  rw [mem_iff_ord, ord_div P n (pow_ne_zero _ (x_sub_const_ne_zero _)), ord_pow, ← h5, e]
  simp only [ne_eq, h2, not_false_eq_true, true_and] at h4
  push_cast
  omega
theorem not_mem_range_node_of_off_branch {X : NodalCurve k} {B : Finset k} {h : ℕ} (H : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (o : CoordinatisedFunctionField.LiesOutside z.2 B) : z ∉ Set.range X.nd := by
  rintro ⟨η, rfl⟩
  obtain ⟨b, m, e⟩ := H.2.2.2.2.2 η
  exact o.2 (((xp_eq_some_iff_mem_and_ev_eq _ _).1 e).2 ▸ m)
theorem ev_eq_zero_of_zr_of_off_branch {X : NodalCurve k} {B : Finset k} {h : ℕ} (H : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (o : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (a : NodalCurve.NodalVanishesAt f z) : NodalCurve.ev f z = 0 := by
  by_contra n
  obtain ⟨n1, n2⟩ := (place_ev_ne_zero_iff _ _).1 n
  have := a.resolve_left n1
  rw [NodalCurve.lo, if_neg (not_mem_range_node_of_off_branch H o), ordw_eq_ord_of_unramified o.1 (H.2.2.2.2.1 _ _ o) n1] at this
  omega
end
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g : ℕ} {S : NodalCurveWithGroup p Q g} {r : Q →* G}
def vertexUnit (S : NodalCurveWithGroup p Q g) (v : Fin (S.r + 1)) : Qb p := algebraMap ℚ_[p] (Qb p) (S.u v : ℤ_[p])
theorem vertexUnit_norm (v : Fin (S.r + 1)) : ‖vertexUnit S v‖ = 1 := by
  rw [vertexUnit, norm_algebraMap', ← PadicInt.norm_def, PadicInt.norm_units]
theorem vertexUnit_ne (v : Fin (S.r + 1)) : vertexUnit S v ≠ 0 := norm_ne_zero_iff.1 (by rw [vertexUnit_norm]; exact one_ne_zero)
theorem vertexUnit_z (v : Fin (S.r + 1)) : zC p (S.u v) = algebraMap (Qb p) ℂ_[p] (vertexUnit S v) := by
  rw [vertexUnit, ← IsScalarTower.algebraMap_apply]; rfl
theorem norm_zC_u_eq_one (v : Fin (S.r + 1)) : ‖zC p (S.u v)‖ = 1 := by
  rw [vertexUnit_z, norm_algebraMap', vertexUnit_norm]
theorem zC_u_ne_zero (v : Fin (S.r + 1)) : zC p (S.u v) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_zC_u_eq_one]; exact one_ne_zero)
theorem sc_eq_vertexUnit_mul_fn (L : NodalLayer S r) (w f v) : L.sc w f v = S.X.c (vertexUnit S v) * L.fn w f v := by
  rw [NodalLayer.sc, vertexUnit, c_eq_algebraMap₂, ← IsScalarTower.algebraMap_apply]
theorem fn_mem_of_sc_mem (L : NodalLayer S r) {w f v V} (P : IsPlaceTrivialOnConstants ℚ_[p] V) (m : L.sc w f v ∈ V) : L.fn w f v ∈ V := by
  have := mul_mem (c_mem_valuationSubring P (vertexUnit S v)⁻¹) m
  rwa [sc_eq_vertexUnit_mul_fn, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (vertexUnit_ne v), map_one, one_mul] at this
theorem mem_places_compl_of_mem_sheet {O : Subgroup Q} (T : S.SheetDatum O) {W} (m : W ∈ T.P) : W ∈ S.X.PP S.t S.Bᶜ := ⟨m.1.1, m.1.2.1, (T.ok.2.2.2.1 _ m.1.2.2).1⟩
theorem valuation_sc_le_valuation_sq (L : NodalLayer S r) {w : L.X.Fn} {f v V} (P : IsPlaceTrivialOnConstants ℚ_[p] V) (a : Qb p)
    (m : w (L.pt f v V).1 / ((L.X.C _).x - (L.X.C _).κ a) ^ 2 ∈ (L.pt f v V).2.1) : V.valuation (L.sc w f v) ≤ V.valuation (S.t - S.X.c a) ^ 2 := by
  have h := (L.pl f v V P fun c => w c / ((L.X.C c).x - (L.X.C c).κ a) ^ 2).1 m
  have n : L.em f v ((L.X.C _).x - (L.X.C _).κ a) ≠ 0 := (map_ne_zero _).2 (x_sub_const_ne_zero a)
  rw [map_div₀, map_pow] at h
  rw [map_sub, L.tx, AlgHom.commutes] at h n
  rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 n)) 2)] at h
  rw [sc_eq_vertexUnit_mul_fn, map_mul, valuation_c_eq_one P (vertexUnit_ne v), one_mul]
  exact h
end
end ProPGrothendieck.NodalCurveReduction

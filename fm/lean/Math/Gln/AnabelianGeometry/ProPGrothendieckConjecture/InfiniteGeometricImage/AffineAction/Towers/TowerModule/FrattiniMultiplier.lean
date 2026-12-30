import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.UnitLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Members

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology ProPGrothendieck.MarkedExtensions₂.B Multiplicative
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem laL_mul_add {x y A B : ℚ_[p]} (a : laL p x A) (b : laL p y B) : laL p (x * y) (A + B) := by
  have t := (a.mul (tendsto_pow_prime_pow_one_of_isLog b)).add b
  rw [mul_one] at t
  refine t.congr fun k => ?_
  simp only [smul_eq_mul, mul_pow]
  ring
theorem prime_dvd_multiplier_sub_one {s : MulAut Y.Q} {u : ℤ_[p]ˣ} (hs : HasMultiplier₂ s u) (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) : (p : ℤ_[p]) ∣ u - 1 := by
  have key : ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ x, ∃ r, (l (s x)).toAdd = (l x).toAdd + p * r := fun l cl x => by
    obtain ⟨v, -, h⟩ := sm.2.2 x trivial
    have c : Continuous fun x => zC p (l x).toAdd := ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp cl)
    have := h (fun x => zC p (l x).toAdd) ⟨continuousOn_const, c.continuousOn, rfl, fun a _ b _ => ⟨by simp, by simp⟩⟩
    refine ⟨(l v).toAdd, ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) ?_⟩
    show zC p _ = zC p _
    rw [map_add, map_mul, map_natCast]
    exact this
  have g0 : 0 < Y.g := by have := Y.sf.1; omega
  obtain ⟨l, cl, la, lb⟩ := GeometricImageExamples.exists_continuous_hom_prescribed_generators Y (Pi.single ⟨0, g0⟩ 1) 0
  obtain ⟨m, cm, ma, mb⟩ := GeometricImageExamples.exists_continuous_hom_prescribed_generators Y 0 (Pi.single ⟨0, g0⟩ 1)
  have o : om p Y.a Y.b l m = 1 := by simp [om, la, lb, ma, mb, Pi.single_apply]
  have d : (p : ℤ_[p]) ∣ om p (s ∘ Y.a) (s ∘ Y.b) l m - om p Y.a Y.b l m := by
    unfold om
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨r1, e1⟩ := key l cl (Y.a i)
    obtain ⟨r2, e2⟩ := key m cm (Y.b i)
    obtain ⟨r3, e3⟩ := key l cl (Y.b i)
    obtain ⟨r4, e4⟩ := key m cm (Y.a i)
    simp only [Function.comp_apply, e1, e2, e3, e4]
    exact ⟨(l (Y.a i)).toAdd * r2 + r1 * (m (Y.b i)).toAdd + p * r1 * r2 - (l (Y.b i)).toAdd * r4 - r3 * (m (Y.a i)).toAdd - p * r3 * r4, by ring⟩
  rwa [hs.2 l m cl cm, o, mul_one] at d
theorem isOfFinOrder_multiplier_div_pow {s : MulAut Y.Q} {q u : ℤ_[p]ˣ} (hs : HasMultiplier₂ s u) (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (hq : ‖(q : ℤ_[p]) - 1‖ < 1) {k : ℕ} (e : F.lm p (zC p u) = (k + 2) * F.lm p (zC p q)) : IsOfFinOrder (u / q ^ (k + 2)) := by
  have du := prime_dvd_multiplier_sub_one hs sm
  have dq : (p : ℤ_[p]) ∣ (q : ℤ_[p]) ^ (k + 2) - 1 := ((PadicInt.norm_lt_one_iff_dvd _).1 hq).trans (by simpa using sub_dvd_pow_sub_pow (q : ℤ_[p]) 1 (k + 2))
  have uw : (u : ℤ_[p]) = ((u / q ^ (k + 2) : ℤ_[p]ˣ) : ℤ_[p]) * (q : ℤ_[p]) ^ (k + 2) := by rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, div_mul_cancel]
  have dw : (p : ℤ_[p]) ∣ ((u / q ^ (k + 2) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := ((q ^ (k + 2)).isUnit.dvd_mul_right).1 (by
    rw [Units.val_pow_eq_pow_val, sub_mul, ← uw, one_mul]
    simpa using du.sub dq)
  obtain ⟨cu, au, eu, -⟩ := fr_q ((PadicInt.norm_lt_one_iff_dvd _).2 du)
  obtain ⟨cq, aq, eq, -⟩ := fr_q hq
  obtain ⟨cw, aw, -, iw⟩ := fr_q ((PadicInt.norm_lt_one_iff_dvd _).2 dw)
  refine iw.1 ?_
  have h1 := laL_mul_add aw (isLog_pow aq (k + 2))
  rw [← PadicInt.coe_pow, ← PadicInt.coe_mul, ← uw] at h1
  have h2 := tendsto_nhds_unique au h1
  have h3 : cu = (k + 2) * cq := (algebraMap ℚ_[p] ℂ_[p]).injective (by rw [← eu, e, eq, map_mul, map_add, map_natCast, map_ofNat])
  rw [h3, nsmul_eq_mul] at h2
  push_cast at h2
  simpa using h2.symm
end ProPGrothendieck.SO.A.B

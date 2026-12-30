import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem exists_pow_succ_dvd_pow_sub_mul {m : ℕ} {y : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ^ (m + 1) ∣ y) : ∃ n : ℕ, (p : ℤ_[p]) ^ (m + 1) ∣ p ^ m - n * y := by
  have y0 : y ≠ 0 := fun q => h (q ▸ dvd_zero _)
  have sp := PadicInt.unitCoeff_spec y0
  generalize PadicInt.unitCoeff y0 = ε at sp
  generalize y.valuation = a at sp
  have am : a ≤ m := by
    by_contra q
    refine h ?_
    rw [sp]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  refine ⟨p ^ (m - a) * ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).appr 1, ⟨ε * c, ?_⟩⟩
  have e1 : (p : ℤ_[p]) ^ m = p ^ (m - a) * p ^ a := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (ε : ℤ_[p]) * ((ε⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Units.mul_inv ε
  rw [sp, pow_succ]
  push_cast
  linear_combination (1 - (p : ℤ_[p]) * ε * c) * e1 + (p : ℤ_[p]) ^ (m - a) * p ^ a * ((ε : ℤ_[p]) * hc - e2)
variable {X : ClosedCurveField p} {A U : CurveWithCusps X} {e x : X.Au → ℤ_[p]}
theorem class_apply_pow (he : A.IsPadicClass p e) {t} (tj : t ∈ A.J) (j : ℕ) : e (t ^ j) = j * e t := by
  induction j with
  | zero => simp [map_one_eq_zero_of_hom he]
  | succ j ih =>
    rw [pow_succ, he.1 _ (pow_mem tj j) _ tj, ih]
    push_cast
    ring
theorem residue_zero_of_norm_kills (p2 : p ≠ 2) (he : A.IsPadicClass p e) (le : A.IsCoveringWithSameCusps U) {m : ℕ} (eU : ∀ u, u ∈ U.J ↔ u ∈ A.J ∧ (p : ℤ_[p]) ^ (m + 1) ∣ e u) (hx : U.IsPadicClass p x) {s} (sj : s ∈ A.J) (es : e s = p ^ m)
    (f : ∑ i ∈ Finset.range p, cj ℤ_[p] (s ^ i) x = 0) {W} (v : W ∈ A.C) {t} (tj : t ∈ A.J) (tv : t • W = W) (nd : ¬ (p : ℤ_[p]) ^ (m + 1) ∣ e t) : U.Z0 W x := by
  obtain ⟨n, c, hc⟩ := exists_pow_succ_dvd_pow_sub_mul nd
  have t0 : e t ≠ 0 := fun q => nd (q ▸ dvd_zero _)
  have τj : t ^ p ^ (m + 1) ∈ U.J := (eU _).2 ⟨pow_mem tj _, by
    rw [class_apply_pow he tj]
    exact ⟨e t, by push_cast; rfl⟩⟩
  have τv : t ^ p ^ (m + 1) • W = W := pow_mem (show t ∈ MulAction.stabilizer X.Au W from tv) _
  refine (Z0_iff_apply_eq_zero levelsRanksParameters_holds l1_holds p2 (A.st W v).1 τj τv (hom_indicator_of_le he le) (by
    rw [Set.indicator_of_mem τj, class_apply_pow he tj]
    exact mul_ne_zero (by exact_mod_cast pow_ne_zero _ (NeZero.ne p)) t0) hx).2 ?_
  have key : ∀ i, x ((s ^ i)⁻¹ * t ^ p ^ (m + 1) * s ^ i) = x (t ^ p ^ (m + 1)) := fun i => by
    have uj : ((t ^ n) ^ i)⁻¹ * s ^ i ∈ U.J := (eU _).2 ⟨mul_mem (inv_mem (pow_mem (pow_mem tj _) _)) (pow_mem sj _), by
      rw [he.1 _ (inv_mem (pow_mem (pow_mem tj _) _)) _ (pow_mem sj _), vertexHom_map_inv he (pow_mem (pow_mem tj _) _), ← pow_mul, class_apply_pow he tj, class_apply_pow he sj, es]
      exact ⟨i * c, by push_cast; linear_combination (i : ℤ_[p]) * hc⟩⟩
    have cm : (t ^ n) ^ i * t ^ p ^ (m + 1) = t ^ p ^ (m + 1) * (t ^ n) ^ i := by rw [← pow_mul, ← pow_add, ← pow_add, add_comm]
    rw [← class_conj_eq hx (inv_mem uj) τj]
    congr 1
    rw [inv_inv, mul_inv_rev, inv_inv]
    simp only [mul_assoc]
    rw [← mul_assoc ((t ^ n) ^ i), cm, mul_assoc, mul_inv_cancel_left]
  have h0 := congrFun f (t ^ p ^ (m + 1))
  rw [Finset.sum_apply] at h0
  have e2 : ∑ _i ∈ Finset.range p, x (t ^ p ^ (m + 1)) = 0 := (Finset.sum_congr rfl fun i _ => (key i).symm).trans h0
  simpa [NeZero.ne p] using e2
theorem nz_ev (he : A.IsPadicClass p e) (nr : ∀ W ∈ A.C, ¬ A.Z0 W e) : ∀ᶠ m : ℕ in atTop, ∀ W ∈ A.C, ∃ t ∈ A.J, t • W = W ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ e t := by
  obtain ⟨T, fT, hT⟩ := A.fin
  have : ∀ W ∈ T, ∀ᶠ m : ℕ in atTop, W ∈ A.C → ∃ t ∈ A.J, t • W = W ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ e t := fun W _ => by
    by_cases w : W ∈ A.C
    · have := nr W w
      simp only [CurveWithCusps.Z0, not_forall] at this
      obtain ⟨t, tj, tv, t0⟩ := this
      obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (PadicInt.prime_p (p := p)).not_isUnit t0
      exact eventually_atTop.2 ⟨n, fun m l _ => ⟨t, tj, tv, fun q => hn ((pow_dvd_pow _ (by omega)).trans q)⟩⟩
    · exact .of_forall fun _ q => (w q).elim
  filter_upwards [(eventually_all_finite fT).2 this] with m hm W v
  obtain ⟨g, gj, gT⟩ := hT W v
  obtain ⟨t, tj, tv, nd⟩ := hm _ gT ((A.st W v).2 g gj)
  exact ⟨g⁻¹ * t * g⁻¹⁻¹, mul_mem (mul_mem (inv_mem gj) tj) (inv_mem (inv_mem gj)), by rw [inv_inv, mul_smul, mul_smul, tv, inv_smul_smul], by rwa [class_conj_eq he (inv_mem gj) tj]⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V

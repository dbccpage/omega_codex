import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.InverseTranspose
import Gln.GaussianModel.AllRanks.Column.Defs
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents
import Gln.GaussianModel.AllRanks.Chart.Admissible

set_option backward.isDefEq.respectTransparency false

namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles Matrix Filter Topology
open Grand.Edge (Mat)
open scoped Classical

variable {n : ℕ} [HasField n] {R S κ : Type} [CommRing R] [CommRing S]

theorem exists_covector (e : Restriction n R S) (y : Fin n → R) : ∃ x, e.vec x ᵥ* (twistIn n R).1 = y :=
  ⟨e.vec.symm (y ᵥ* (twistIn n R).1), by rw [e.vec.apply_symm_apply, vecMul_vecMul, val_twistIn_mul_self, vecMul_one]⟩

theorem covector_cols [Algebra ℚ R] (e : Restriction n R S) (x) (Y : Matrix (Fin (frank n)) κ S) (a c) :
    (e.vec x ᵥ* (twistIn n R).1 ᵥ* (multIn n R (fieldBasis n a) * e.cols Y)) c = fieldBasisSign n a * e.repr ((x ᵥ* Y) c) a := by
  rw [← e.form_mul_basis, mul_comm, ← smul_eq_mul, vecMul_apply_eq_sum x, ← dotProduct, ← dotProduct_smul, e.form_dot, ← e.scal_vec, e.scal_emb, dotProduct_mulVec]
  rfl

theorem covector_zero {R' : Type} [CommRing R'] [Algebra ℚ R] [Algebra ℚ R'] (e : Restriction n R S) (f : R →+* R') {x y} (h : e.vec x ᵥ* (twistIn n R).1 = y)
    (Y : Matrix (Fin (frank n)) κ S) (z : ∀ a, (f ∘ y) ᵥ* (multIn n R' a * (e.cols Y).map f) = 0) (c a) : f (e.repr ((x ᵥ* Y) c) a) = 0 := by
  have := congrArg f (covector_cols e x Y a c)
  rw [h, f.map_vecMul, Matrix.map_mul, map_multIn, z, eq_comm] at this
  obtain e | e := fieldBasisSign_eq n a <;> simpa [e] using this

theorem regularAt_cols {ℓ : ℕ} [Fact ℓ.Prime] {Y : Mat (frank n) (frank n) (Fld n)} (h : ∀ v : Place (Fld n), ↑ℓ ∈ v.asIdeal → ev v Y.det ≠ 0) :
    Tube.RegularAt ℓ (Column.cols n Y) := by
  refine fun y lim z => funext fun i => 𝔸.ext_ev fun p _ => ?_
  obtain rfl | other := eq_or_ne p ℓ
  · obtain ⟨x, e⟩ := exists_covector (.adele n) fun i => (0, y i)
    have kills (c) := ev_adeleCoordEquiv_eq_zero (p := p) (x := (x ᵥ* Y) c) |>.1 fun a =>
      (congrArg _ (covector_zero (.adele n) (.snd ℝ 𝔸f) e Y (by simpa [Function.comp_def, Column.cols] using z) c a)).trans (𝔸.ev p).map_zero
    have zero (j) := ev_adeleCoordEquiv_eq_zero (p := p) (x := x j) |>.2 fun v m =>
      congrFun (eq_zero_of_vecMul_eq_zero (((ev v).map_det Y).symm.trans_ne (h v m)) (funext fun c => ((ev v).map_vecMul Y x c).symm.trans (kills c v m))) j
    replace e := congr(𝔸.ev p ($e i).2)
    rw [val_twistIn, vecMul_diagonal, Prod.snd_mul, map_mul] at e
    exact e.symm.trans ((mul_eq_zero_of_left (zero ..) _).trans (map_zero _).symm)
  · have e : ‖(ℓ : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Fact.out).2 other)
    simpa [e] using (((𝔸.continuous_ev p).tendsto _).comp (tendsto_pi_nhds.1 lim i)).norm

theorem IsInside.exists_le {E : Type} [Field E] [NumberField E] {k : ℕ} {φ : RealMat k k E → ℂ} (h : IsInside φ) (g : Mat k k E) :
    ∃ C ≥ 0, ∀ Y : Mat k k E, φ (realMat (Y * g)) ≠ 0 → ∀ x, ‖x‖ ≤ C * ‖x ᵥ* Y.map arch‖ := by
  have c : Continuous fun (u : RealMat k k E) (p : Fin k × Fin k) => (g.map arch * (square u)ᵀ) p.1 p.2 :=
    continuous_pi fun _ => (continuous_const.matrix_mul (continuous_matrix fun i j => continuous_apply (j, i))).matrix_elem ..
  obtain ⟨C, le⟩ := IsCompact.exists_bound_of_continuousOn h.1 (c.comp_continuousOn fun u m => (contDiffAt_twin (h.2 u m)).continuousAt.continuousWithinAt)
  refine ⟨k * |C|, by positivity, fun Y z x => ?_⟩
  have m := subset_tsupport φ z
  have e : Y.map arch * (g.map arch * (square (twin (realMat (Y * g))))ᵀ) = 1 := by
    rw [← mul_assoc, ← Matrix.map_mul]; exact mul_nonsing_inv _ (h.2 _ m)
  conv_lhs => rw [← vecMul_one x, ← e, ← vecMul_vecMul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  exact (norm_sum_le_of_le .univ fun i _ => norm_mul_le_of_le (norm_le_pi_norm (x ᵥ* Y.map arch) i)
    ((norm_le_pi_norm _ (i, j)).trans ((le _ m).trans (le_abs_self C)))).trans_eq (by simp; ring)

theorem IsInside.spansBy {φ : RealMat (frank n) (frank n) (Fld n) → ℂ} (h : IsInside φ) (g : Mat (frank n) (frank n) (Fld n)) :
    ∃ C, ∀ Y, φ (realMat (Y * g)) ≠ 0 → Tube.SpansBy C ((Column.cols n Y).map Prod.fst) := by
  obtain ⟨C, _, le⟩ := h.exists_le g
  obtain ⟨A, _, there⟩ := (realVectorCoords n).toContinuousLinearMap.bound
  obtain ⟨B, _, back⟩ := (realVectorCoords n).symm.toContinuousLinearMap.bound
  refine ⟨A * (C * B), fun Y z y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_covector (.arch n) y
  replace le := le _ z x
  rw [Column.cols, ← RingHom.coe_fst, ← (Restriction.hom_arch n).cols]
  generalize Y.map arch = M at le ⊢
  obtain ⟨a, top⟩ := Finite.exists_max fun a => ‖(Restriction.arch n).vec x ᵥ* (twistIn n ℝ).1 ᵥ* (multIn n ℝ (fieldBasis n a) * (Restriction.arch n).cols M)‖
  have first : ‖(Restriction.arch n).vec x ᵥ* (twistIn n ℝ).1‖ ≤ A * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [val_twistIn, vecMul_diagonal, norm_mul, Real.norm_eq_abs (restrictionCoordinateSign n i), abs_restrictionCoordinateSign, mul_one]
    exact (norm_le_pi_norm _ i).trans (by simpa only [ContinuousLinearEquiv.coe_coe, realVectorCoords_eq] using there x)
  have second : ‖x ᵥ* M‖ ≤ B * ‖realVectorCoords n (x ᵥ* M)‖ := by simpa using back (realVectorCoords n (x ᵥ* M))
  use a
  grw [first, le, second, mul_assoc, mul_assoc]
  gcongr _ * (_ * (_ * ?_))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ((forall_restrictionIndexEquiv n).2 fun c b => le_trans (le_trans ?_ (norm_le_pi_norm _ c)) (top b))
  rw [covector_cols, realVectorCoords_eq, Restriction.vec_restrictionIndexEquiv]
  obtain e | e := fieldBasisSign_eq n b <;> simp [e]

end Grand.Jacquet

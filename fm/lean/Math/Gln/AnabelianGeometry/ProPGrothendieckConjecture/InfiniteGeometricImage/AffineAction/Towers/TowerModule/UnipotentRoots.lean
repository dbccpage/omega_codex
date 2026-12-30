import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LiftPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.C (IsOpenInvariant IsFrattiniTrivial)
open MulAut (conj)
open Polynomial Filter Topology
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
theorem twisted_pow_eq_conj_mul_pow {k : MulAut Y.Q} (pk : IsFrattiniTrivial p k) (w : Y.Q) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) :
    ∃ j₀, ∀ j, j₀ ≤ j → ∃ v ∈ U, (conj w * k) ^ p ^ j = conj v * k ^ p ^ j := by
  obtain ⟨N, cN, le⟩ := C.exists_Cr_subset_of_isOpen Y o (one_mem U)
  have nN := C.normal_of_Cr cN
  obtain ⟨n, -, tc, pa⟩ := C.exists_pow_trivial_on_level (p := p) (C.Ke_of_Cr cN pk.1)
  obtain ⟨a, rfl⟩ := pa (C.proP_surfaceGroup Y) pk
  obtain ⟨w', hw⟩ := SO.U.t1_c1 k w (p ^ a)
  obtain ⟨b, hb⟩ := Y.pro ⟨N, cN.1⟩
  refine ⟨a + b, fun j hj => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨c, cm, e⟩ := SO.U.t1_c2 (κ := k ^ p ^ a) tc w' (p ^ (b + d))
  refine ⟨w' ^ p ^ (b + d) * c, le (mul_mem ?_ cm), ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem (hb ▸ N.pow_index_mem w') _
  · rw [add_assoc, pow_add, pow_mul, hw, e, ← pow_mul]
theorem log_conj_mul_eq_log {k : MulAut Y.Q} (pk : IsFrattiniTrivial p k) (w : Y.Q) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) :
    lg (conj w * k) l = lg k l := funext fun y => by
  obtain ⟨j₀, H⟩ := twisted_pow_eq_conj_mul_pow pk w o
  unfold lg limUnder
  congr 1
  refine Filter.map_congr (Filter.eventually_atTop.2 ⟨j₀, fun j hj => ?_⟩)
  obtain ⟨v, hv, e⟩ := H j hj
  have := congrFun (C.form_comp_conj h hv) ((k ^ p ^ j) y)
  simp only [Function.comp_apply] at this
  simp only [e, MulAut.mul_apply, this]
theorem pullback_sub_one_pow_eq_zero_of_log_pow {W : Subgroup Y.Q} {u : MulAut Y.Q} (c : Continuous u) (e : IsOpenInvariant u W) {N} (g : IsUnipotentLogarithm W u N) (r : ℕ) (h : ∀ l, IsZeroExtendedHom W l → (N ^ r) l = 0) :
    ∀ l, IsZeroExtendedHom W l → ((pb u - 1) ^ r) l = 0 := by
  obtain ⟨m, hm, rfl⟩ := g
  rcases m with _ | m
  · intro l hl
    have : l = 0 := by simpa using hm l hl
    rw [this, map_zero]
  let ε : ℂ_[p][X] := X - 1
  let ω : ℂ_[p][X] := ∑ i ∈ Finset.range (m + 1), C ((-1) ^ i / (i + 1) : ℂ_[p]) * ε ^ i
  have aε : aeval (pb u) ε = pb u - 1 := by simp [ε]
  have aN : aeval (pb u) (ε * ω) = ∑ i ∈ Finset.range (m + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb u - 1) ^ (i + 1) := by
    simp only [ω, Finset.mul_sum, map_sum, map_mul, map_pow, aε, aeval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, pow_succ', smul_mul_assoc, one_mul, mul_smul_comm]
  obtain ⟨γ, hγ⟩ : ε ∣ ω ^ r - 1 := by
    refine Dvd.dvd.trans ?_ (by simpa using sub_dvd_pow_sub_pow ω 1 r)
    simp only [ω, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range m, C ((-1) ^ (i + 1) / ((i + 1 : ℕ) + 1) : ℂ_[p]) * ε ^ i, ?_⟩
    simp [Finset.mul_sum, pow_succ']
    exact Finset.sum_congr rfl fun i _ => by ring
  have id : ∀ d : ℕ, ε ^ d * (ε * ω) ^ r = ε ^ (r + d) + ε ^ (r + (d + 1)) * γ := fun d => by
    rw [mul_pow, show ω ^ r = 1 + ε * γ by rw [← hγ]; ring]; ring
  have S : ∀ d, d ≤ m + 1 → ∀ l, IsZeroExtendedHom W l → aeval (pb u) (ε ^ (r + (m + 1 - d))) l = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ l hl
      rw [Nat.sub_zero, pow_add, map_mul, map_pow, map_pow, aε, Module.End.mul_apply, hm l hl]
      simp
    | succ d ih =>
      intro hd l hl
      have a := congrArg (fun f => aeval (pb u) f l) (id (m + 1 - (d + 1)))
      simp only [map_mul, map_add, map_pow (aeval (pb u)) (ε * ω), aN, Module.End.mul_apply, LinearMap.add_apply, h l hl, map_zero] at a
      rw [show m + 1 - (d + 1) + 1 = m + 1 - d by omega, ih (by omega) _ (C.Ho_aeval_pb c e γ hl), add_zero] at a
      exact a.symm
  intro l hl
  simpa [aε] using S (m + 1) le_rfl l hl
theorem eq_of_pow_eq_of_unipotent {F R : Type} [Field F] [CharZero F] [Ring R] [Algebra F R] {a b b' : R} (h1 : b * b' = 1) (h2 : b' * b = 1) (na : IsNilpotent (a - 1)) (nb : IsNilpotent (b - 1))
    {M : ℕ} (M0 : M ≠ 0) (e : a ^ M = b ^ M) : a = b := by
  let T : Module.End F R := LinearMap.mulLeft F a * LinearMap.mulRight F b'
  have cm : Commute (LinearMap.mulLeft F a) (LinearMap.mulRight F b') := LinearMap.ext fun x => by simp [mul_assoc]
  have nb' : IsNilpotent (b' - 1) := by
    have : b' - 1 = -b' * (b - 1) := by rw [mul_sub, neg_mul, h2]; simp; abel
    rw [this]
    exact Commute.isNilpotent_mul_left (by simp [Commute, SemiconjBy, mul_sub, sub_mul, h1, h2]; abel) nb
  have n1 : IsNilpotent (LinearMap.mulLeft F a - 1) := by
    obtain ⟨n, hn⟩ := na
    exact ⟨n, by rw [show LinearMap.mulLeft F a - 1 = LinearMap.mulLeft F (a - 1) from LinearMap.ext fun x => by simp [sub_mul], LinearMap.pow_mulLeft, hn]; ext; simp⟩
  have n2 : IsNilpotent (LinearMap.mulRight F b' - 1) := by
    obtain ⟨n, hn⟩ := nb'
    exact ⟨n, by rw [show LinearMap.mulRight F b' - 1 = LinearMap.mulRight F (b' - 1) from LinearMap.ext fun x => by simp [mul_sub], LinearMap.pow_mulRight, hn]; ext; simp⟩
  obtain ⟨n, hn⟩ : IsNilpotent (T - 1) := by
    have : T - 1 = (LinearMap.mulLeft F a - 1) * LinearMap.mulRight F b' + (LinearMap.mulRight F b' - 1) := by simp [T, sub_mul]
    rw [this]
    have c1 : Commute (LinearMap.mulLeft F a - 1) (LinearMap.mulRight F b') := cm.sub_left (Commute.one_left _)
    exact Commute.isNilpotent_add ((c1.mul_left (Commute.refl _)).sub_right (Commute.one_right _)) (c1.isNilpotent_mul_right n1) n2
  have := SO.U.apply_eq_self_of_unipotent_of_pow T M0 n 1 (by rw [hn]; rfl) (by
    rw [cm.mul_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, one_mul, e]
    exact (Commute.mul_pow (show Commute b b' from h1.trans h2.symm) M).symm.trans (by rw [h1, one_pow]))
  have t : a * b' = 1 := by simpa [T] using this
  calc a = a * (b' * b) := by rw [h2, mul_one]
    _ = b := by rw [← mul_assoc, t, one_mul]
end ProPGrothendieck.SO.A.B

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology ProPGrothendieck.CurveTowers Multiplicative
def primeToPExponent (p k : ℕ) : ℕ := ordCompl[p] k.factorial
variable {p : ℕ} [hp : Fact p.Prime]
theorem not_dvd_primeToPExponent (k : ℕ) : ¬ p ∣ primeToPExponent p k := Nat.not_dvd_ordCompl hp.out k.factorial_ne_zero
theorem eventually_dvd_primeToPExponent {m : ℕ} (h : ¬ p ∣ m) : ∀ᶠ k in atTop, m ∣ primeToPExponent p k := (eventually_ge_atTop m).mono fun k l =>
  (((Nat.Prime.coprime_iff_not_dvd hp.out).2 h).symm.pow_right (k.factorial.factorization p)).dvd_of_dvd_mul_left
    (by rw [primeToPExponent, Nat.ordProj_mul_ordCompl_eq_self]; exact Nat.dvd_factorial (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)) l)
theorem pow_apply_mul_inv_mem_of_dvd {P : Type} [Group P] {c : MulAut P} {U : Subgroup P} {m : ℕ} (h : ∀ y, (c ^ m) y * y⁻¹ ∈ U) {n : ℕ} (d : m ∣ n) (y : P) : (c ^ n) y * y⁻¹ ∈ U := by
  obtain ⟨j, rfl⟩ := d
  induction j with
  | zero => simp
  | succ j i =>
    have := U.mul_mem (h ((c ^ (m * j)) y)) i
    rwa [mul_assoc, inv_mul_cancel_left, ← MulAut.mul_apply, ← pow_add, ← mul_one_add, add_comm 1 j] at this
variable {X : Fr p} {η θ : RingAut X.T.KK} {c : MulAut X.P}
theorem pow_mul_action_eq_action_pow_mul_pow (h : ∀ d, η * X.T.af d = X.T.af (c d) * η) (n : ℕ) : ∀ d, η ^ n * X.T.af d = X.T.af ((c ^ n) d) * η ^ n :=
  n.rec (by simp) fun n b d => by rw [pow_succ, mul_assoc, h, ← mul_assoc, b, mul_assoc, pow_succ]; rfl
theorem exists_action_mul_pow_eq_action_mul_pow (h : ∀ d, θ * X.T.af d = X.T.af (c d) * θ) (g : X.P) (n : ℕ) : ∃ y, (X.T.af g * θ) ^ n = X.T.af y * θ ^ n :=
  n.rec ⟨1, by simp⟩ fun n ⟨y, e⟩ => ⟨y * (c ^ n) g, by rw [pow_succ, e, mul_assoc, ← mul_assoc _ _ θ, pow_mul_action_eq_action_pow_mul_pow h, map_mul, pow_succ]; simp only [mul_assoc]⟩
theorem af_mul_mul_af_eq_af_conj_mul (h : ∀ d, θ * X.T.af d = X.T.af (c d) * θ) (g d : X.P) : X.T.af g * θ * X.T.af d = X.T.af ((MulAut.conj g * c) d) * (X.T.af g * θ) := by
  rw [mul_assoc, h, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]; simp only [mul_assoc, inv_mul_cancel_left]
theorem exists_coprime_action_mul_pow_apply_eq {N : Subfield X.T.KK} (ac : X.ActsWithOrderPrimeToP N θ c) {g : X.P} (pq : HasOrderPrimeToP p (MulAut.conj g * c)) (a : X.T.KK) : ∃ m, ¬ p ∣ m ∧ ((X.T.af g * θ) ^ m) a = a := by
  have hη := af_mul_mul_af_eq_af_conj_mul ac.2.2.1 g
  choose y hy using exists_action_mul_pow_eq_action_mul_pow ac.2.2.1 g
  have le : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  obtain ⟨d, -, hd⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map fun k => y (primeToPExponent p k)) (by simp)
  have A (b : X.T.KK) : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ((X.T.af g * θ) ^ primeToPExponent p k) b = X.T.af d b := by
    obtain ⟨m, m0, m1⟩ := ac.2.2.2 b
    filter_upwards [le (eventually_dvd_primeToPExponent m0), (show Tendsto (fun k => y (primeToPExponent p k)) (hyperfilter ℕ : Filter ℕ) (𝓝 d) from hd) ((isLocallyConstant_orbit_map₂ X.T.lin.2 b).eventually_eq d)] with k ⟨j, t⟩ u
    have v : (θ ^ primeToPExponent p k) b = b := by rw [t, pow_mul]; exact pow_mem (show θ ^ m ∈ MulAction.stabilizer _ b from m1) j
    rw [hy, RingAut.mul_apply, v]; exact u
  have C (z : X.P) : z * d = d * z := X.T.inj (RingEquiv.ext fun b => by
    obtain ⟨m, m0, m1⟩ := pq.2 ⟨(MulAction.stabilizer _ (X.T.af z (X.T.af d b))).comap X.T.af, X.T.lin.2 _⟩
    obtain ⟨k, k1, k2, k3⟩ := ((A b).and ((A (X.T.af z b)).and (le (eventually_dvd_primeToPExponent m0)))).exists
    have u : X.T.af (((MulAut.conj g * c) ^ primeToPExponent p k) z * z⁻¹) (X.T.af z (X.T.af d b)) = X.T.af z (X.T.af d b) := pow_apply_mul_inv_mem_of_dvd m1 k3 z
    have w : ((X.T.af g * θ) ^ primeToPExponent p k) (X.T.af z b) = X.T.af (((MulAut.conj g * c) ^ primeToPExponent p k) z) (((X.T.af g * θ) ^ primeToPExponent p k) b) := DFunLike.congr_fun (pow_mul_action_eq_action_pow_mul_pow hη (primeToPExponent p k) z) b
    rw [map_mul, map_mul]
    show X.T.af z (X.T.af d b) = X.T.af d (X.T.af z b)
    rw [← k2, w, k1]
    exact u.symm.trans (by rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel_right]))
  have d1 : d = 1 := (Subgroup.mem_bot.1 (X.sq.1 ▸ Subgroup.mem_center_iff.2 C))
  obtain ⟨k, e⟩ := (A a).exists
  exact ⟨_, not_dvd_primeToPExponent k, by rw [e, d1, map_one]; rfl⟩
theorem place_model_aux_statement_holds : PP := fun p _ X N θ c md ac => ⟨⟨ac.2.1, fun U => by
    obtain ⟨m, m0, m1⟩ := B.exists_coprime_pow_tame_map_near_one ac U (U.isOpen.mem_nhds U.one_mem)
    exact ⟨m, m0, fun y => by simpa using U.inv_mem (m1 1 y⁻¹)⟩⟩,
  fun g pq => ⟨fun a m => by
    rw [RingAut.mul_apply, ac.1 a m]
    exact (tower_mem_fixedField_top_iff X.T a).1 (md.2.2.1 ▸ IntermediateField.subset_adjoin _ _ m) g, pq.1, af_mul_mul_af_eq_af_conj_mul ac.2.2.1 g, exists_coprime_action_mul_pow_apply_eq ac pq⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.G

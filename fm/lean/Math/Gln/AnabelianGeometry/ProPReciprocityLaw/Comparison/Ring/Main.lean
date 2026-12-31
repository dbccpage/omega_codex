import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Cyclotomic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open AnabelianReciprocityLaw.DeRham (AxSenTate)

namespace BMax.LocalData
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} [Normal ℚ_[p] K]
  (S : LocalData K) {ε : ℕ → ℂ_[p]} (hε : IsRootSystem ε) {σ : ℂ_[p] ≃+* ℂ_[p]}

theorem exists_kummer (hσ : Fixes K σ) {x : S.tilt} (h0 : x.1 0 ≠ 0) (hx : σ (x.1 0) = x.1 0) (n : ℕ) :
    ∃ k, ‖S.gal σ (S.of (S.teich x)) - S.epsilon hε 0 ^ k * S.of (S.teich x)‖ ≤ ‖S.π‖ * ‖S.π‖ ^ n := by
  obtain ⟨k, -, hk⟩ := (hε (S.f * n)).1.eq_pow_of_pow_eq_one (ξ := σ (x.1 n) / x.1 n) <| by
    rw [pow_mul, ← q, div_pow, ← map_pow, tilt_pow, hx, div_self h0]
  rw [eq_div_iff (mt (S.tilt_eq_zero x n).1 h0)] at hk
  obtain ⟨y, hy, hθ, e⟩ : ∃ y ∈ S.A, S.θ y = x.1 n ∧ y ^ S.q ^ n = S.of (S.teich x) :=
    ⟨_, (Integral.teich (S.root n x)).mem, by simp, by rw [← map_pow, ← map_pow, root_pow]⟩
  have hz := mul_mem (pow_mem (S.epsilon_mem hε (S.f * n)) k) hy
  have hq : ‖(S.q : S.B)‖ ≤ ‖S.π‖ := by
    rw [← map_natCast (algebraMap K S.B), norm_algebraMap']
    exact S.norm_q
  have := norm_pow_pow_sub_le hq S.norm_lt_one.le (norm_le_one_of_mem hz)
    (norm_sub_le_of_θ (S.gal_mem hσ.fixesResidues hy).1 hz (by simp [S.θ_gal hσ, hθ, hk])) n
  rw [← map_pow, mul_pow, e, pow_right_comm _ k, q, ← pow_mul p, epsilon_pow] at this
  exact ⟨k, this⟩

theorem dvd_gal_u_sub (hσ : Fixes K σ) {m : ℕ} (h : S.u ^ m ∣ S.t hε) : S.u ^ m ∣ S.gal σ S.u - S.u := by
  conv_rhs => simp only [u, param, map_sub, map_one, sub_sub_sub_cancel_right, map_smul, ← smul_sub]
  refine dvd_smul_of_dvd _ ((S.isClosed_dvd m).closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ S.norm_lt_one
  obtain ⟨k, hk⟩ := S.exists_kummer hε hσ (S.piFlat_ne_zero 0) (hσ.2 _ (by simp)) n
  refine ⟨_, (((S.pow_dvd_t hε m).1 h).trans (sub_one_dvd_pow_sub_one _ k)).mul_right
    (S.of (S.teich S.piFlat)), ?_⟩
  rw [sub_one_mul, dist_sub_right, dist_eq_norm]
  exact (hk.trans (mul_le_of_le_one_left (by positivity) S.norm_lt_one.le)).trans_lt hn

theorem gal_leading (hσ : Fixes K σ) {v a b : S.B} {c : K} {n : ℕ} (hv : S.gal σ S.u = S.u * v)
    (hb : S.gal σ b = c • b) (e : b = S.u ^ n * a) : S.θ v ^ n * σ (S.θ a) = c * S.θ a := by
  rw [e, map_mul, map_pow, hv, mul_pow, mul_assoc, ← mul_smul_comm] at hb
  simpa [S.θ_gal hσ, Algebra.smul_def] using congrArg S.θ (cancel n hb)

variable [FiniteDimensional ℚ_[p] K] (tate : AxSenTate p)
include tate

theorem exists_t_eq : ∃ s, S.t hε = S.u * s ∧ S.θ s ≠ 0 := by
  obtain ⟨s, hs⟩ := (S.pow_dvd_t hε 1).2 (by simpa using S.u_dvd_epsilon_sub_one hε)
  refine ⟨s, by rwa [pow_one] at hs, fun h => S.t_ne_zero hε (eq_zero_of_leading fun n a e =>
    Galois.eq_zero_of_twisted (K := K) tate one_ne_zero fun σ hσ => ?_)⟩
  obtain ⟨s, rfl⟩ := θ_eq_zero.1 h
  obtain ⟨w, hw⟩ := S.dvd_gal_u_sub hε hσ (m := 2) ⟨s, by linear_combination hs⟩
  simpa using S.gal_leading hσ (v := 1 + S.u * w) (by linear_combination hw)
    (S.gal_t hε hσ.fixesResidues) e

theorem pow_notMem (m : ℕ) : S.t hε ^ m ∉ RingHom.ker S.θ ^ (m + 1) := by
  obtain ⟨s, e, hs⟩ := S.exists_t_eq hε tate
  rw [show RingHom.ker S.θ = .span {S.u} from Ideal.ext fun _ =>
    θ_eq_zero.trans Ideal.mem_span_singleton.symm, Ideal.span_singleton_pow, Ideal.mem_span_singleton, e]
  rintro ⟨a, ha⟩
  refine pow_ne_zero m hs ?_
  rw [← map_pow]
  exact θ_eq_zero.2 ⟨a, cancel m (by linear_combination ha)⟩

theorem eq_smul_pow (m : ℕ) (b : S.B)
    (hb : ∀ σ, Fixes K σ → S.gal σ b = ofInt K (cyclotomicCharacter ℂ_[p] p σ) ^ m • b) :
    ∃ c : K, b = c • S.t hε ^ m := by
  obtain ⟨s, es, hs⟩ := S.exists_t_eq hε tate
  have twist {σ} (hσ : Fixes K σ) {b a : S.B} {n : ℕ}
      (hb : S.gal σ b = ofInt K (cyclotomicCharacter ℂ_[p] p σ) ^ m • b) (e : b = S.u ^ n * a) :
      σ (S.θ a / S.θ s ^ n) =
        (ofInt K (cyclotomicCharacter ℂ_[p] p σ) : ℂ_[p]) ^ (m - n : ℤ) * (S.θ a / S.θ s ^ n) := by
    obtain ⟨v, hv⟩ : S.u ∣ S.gal σ S.u := θ_eq_zero.1 (by simp [S.θ_gal hσ])
    have hχ : (ofInt K (cyclotomicCharacter ℂ_[p] p σ) : ℂ_[p]) ≠ 0 :=
      (((Units.isUnit _).map (ofInt K)).map K.val).ne_zero
    have h₁ := S.gal_leading hσ hv (S.gal_t hε hσ.fixesResidues) (n := 1) (a := s) (by rwa [pow_one])
    rw [pow_one] at h₁
    rw [zpow_natCast_sub_natCast₀ hχ, div_mul_div_comm, ← mul_pow, ← h₁, ← IntermediateField.coe_pow,
      ← S.gal_leading hσ hv hb e, mul_pow, map_div₀, map_pow,
      mul_div_mul_left _ _ (pow_ne_zero n (left_ne_zero_of_mul (h₁.trans_ne (mul_ne_zero hχ hs))))]
  have vanish {b a n} (hn : n ≠ m) (e : b = S.u ^ n * a)
      (hb : ∀ σ, Fixes K σ → S.gal σ b = ofInt K (cyclotomicCharacter ℂ_[p] p σ) ^ m • b) : S.θ a = 0 :=
    (div_eq_zero_iff.1 (Galois.eq_zero_of_twisted (j := m - n) tate (by omega)
      fun σ hσ => twist hσ (hb σ hσ) e)).resolve_right (pow_ne_zero n hs)
  obtain ⟨a, e⟩ := pow_dvd_of_leading (m := m) fun n hn a e => vanish hn.ne e hb
  obtain ⟨c, hc⟩ : ∃ c : K, c = S.θ a / S.θ s ^ m := ⟨⟨_, Galois.mem_of_invariant tate fun σ hσ => by
    rw [twist hσ (hb σ hσ) e, sub_self, zpow_zero, one_mul]⟩, rfl⟩
  refine ⟨c, sub_eq_zero.1 (eq_zero_of_leading fun n a' e' => ?_)⟩
  rcases eq_or_ne n m with rfl | hn
  · rw [e, es, mul_pow, ← mul_smul_comm, ← mul_sub] at e'
    simp [← cancel n e', Algebra.smul_def, hc, hs]
  · refine vanish hn e' fun σ hσ => ?_
    rw [map_sub, hb σ hσ, map_smul, map_pow, S.gal_t hε hσ.fixesResidues, smul_pow, smul_comm c, smul_sub]

def periodRing : PeriodRing K ε where
  B := S.B
  radius := ‖S.π‖
  radius_mem := ⟨S.norm_pos, S.norm_lt_one⟩
  θ := S.θ
  norm_θ := S.norm_θ
  A := S.A
  isClosed := S.isClosed_A
  algebraMap_mem _ h := by simpa only [AlgHom.commutes] using (Integral.const (S := S) h).mem
  norm_le _ := norm_le_of_mem
  exists_lift _ h := (S.exists_tilt h).elim fun x hx => ⟨_, (Integral.teich x).mem, by simpa using hx⟩
  gal := S.gal
  gal_one := S.gal_one
  gal_mul _ _ hσ := S.gal_mul hσ
  norm_gal _ _ := S.norm_gal
  gal_mem _ hσ _ := S.gal_mem hσ
  θ_gal _ := S.θ_gal
  t := S.t hε
  tendsto_t a ha := by
    simpa only [Nat.cast_one, one_smul] using S.tendsto_logAt hε (k := fun _ => 1) (fun n => (ha n).1)
      (fun n => by simp [ha n]) tendsto_const_nhds
  gal_t _ := S.gal_t hε
  isRegular_t := .of_ne_zero' (S.t_ne_zero hε)
  pow_notMem := S.pow_notMem hε tate
  eq_smul_pow := S.eq_smul_pow hε tate

end BMax.LocalData

theorem periodRingExists (tate : ∀ (p : ℕ) [Fact p.Prime], AxSenTate p) : PeriodRingExists :=
  fun p _ K _ _ _ _ hε => (BMax.nonempty_localData K).map fun S => S.periodRing hε (tate p)

end MainClauses.AnabelianReciprocity.ProP.Comparison

import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DivisionByXi
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Reg
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z Polynomial
variable {p : ℕ} [Fact p.Prime]

instance instValuationRingFl : ValuationRing (Fl p) :=
  ValuationRing.iff_dvd_total.2 ⟨fun x y => (le_total (nF y) (nF x)).imp (tilt_dvd_iff_nF_le x y).2 (tilt_dvd_iff_nF_le y x).2⟩

variable (p) in
abbrev kr : Type := IsLocalRing.ResidueField (Fl p)
variable (p) in
abbrev rho : Ainf p →+* kr p := (IsLocalRing.residue (Fl p)).comp c0
variable (p) in
abbrev mA : Ainf p →+* AmaxWithCoefficients p ℤ_[p] := (aM p ℤ_[p]).comp (iR p ℤ_[p])
variable (p) in
def TeichmullerPFlatDivP : AmaxWithCoefficients p ℤ_[p] := (iM_dvd (A := ℤ_[p]) (tm_pb_mem_J0 (p := p))).choose
theorem mA_tm_pb_eq_prime_mul_Tp : mA p (tm (pb p)) = (p : AmaxWithCoefficients p ℤ_[p]) * TeichmullerPFlatDivP p :=
  (iM_dvd (A := ℤ_[p]) (tm_pb_mem_J0 (p := p))).choose_spec

theorem iR_padicInt_bijective : Function.Bijective (iR p ℤ_[p]) := BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)
theorem mem_J0_pow_of_iR_mem_JR_pow {x : Ainf p} {k : ℕ} (h : iR p ℤ_[p] x ∈ CompletedAinfIdeal p ℤ_[p] ^ k) : x ∈ J0 p ^ k := by
  rw [CompletedAinfIdeal, ← Ideal.map_pow] at h
  obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ iR_padicInt_bijective.2).1 h
  exact iR_padicInt_bijective.1 e ▸ hy
theorem mem_J0_pow_of_prime_pow_dvd_mA {x : Ainf p} {k : ℕ} (h : (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ mA p x) : x ∈ J0 p ^ k := by
  refine mem_J0_pow_of_iR_mem_JR_pow ?_
  have := M0_dvd (p := p) (A := ℤ_[p]) coef_padicInt₂ (n := 0) (j := iR p ℤ_[p] x)
    (y := a0 p ℤ_[p] (iR p ℤ_[p] x)) (k := k) (by simp) (M_mem (by rwa [m0_a0]))
  simpa using this
theorem rho_J {x : Ainf p} (h : x ∈ J0 p) : rho p x = 0 := by
  obtain ⟨c, hc⟩ := (mem_J x).1 h
  have hu : ¬IsUnit (pb p) := by
    rw [integerTilt_isUnit_iff_tiltNorm_eq_one, tiltNorm_pFlat₄]
    refine ne_of_lt ?_
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  rw [RingHom.comp_apply, hc, map_mul, (IsLocalRing.residue_eq_zero_iff _).2 hu, zero_mul]

abbrev ev : (Ainf p)[X] →+* AmaxWithCoefficients p ℤ_[p] := eval₂RingHom (mA p) (TeichmullerPFlatDivP p)

theorem indep : ∀ (n : ℕ) (g : ℕ → Ainf p),
    ∑ i ∈ Finset.range (n + 1), (p : Ainf p) ^ (n - i) * tm (pb p) ^ i * g i ∈ J0 p ^ (n + 1) →
      ∀ i ≤ n, g i ∈ J0 p := by
  intro n
  induction n with
  | zero => intro g h i hi; obtain rfl : i = 0 := by omega
            simpa using h
  | succ n ih =>
    intro g h
    rw [Finset.sum_range_succ] at h
    have e : ∑ i ∈ Finset.range (n + 1), (p : Ainf p) ^ (n + 1 - i) * tm (pb p) ^ i * g i =
        p * ∑ i ∈ Finset.range (n + 1), (p : Ainf p) ^ (n - i) * tm (pb p) ^ i * g i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Finset.mem_range_succ_iff.1 hi), pow_succ]; ring
    rw [e] at h
    have h1 : pb p ^ (n + 1 + 1) ∣ pb p ^ (n + 1) * c0 (g (n + 1)) := by
      have hle : J0 p ≤ (Ideal.span {pb p}).comap c0 := fun a ha => Ideal.mem_span_singleton.2 ((mem_J a).1 ha)
      have := (Ideal.pow_right_mono hle _).trans (Ideal.le_comap_pow c0 _) h
      rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Nat.sub_self, pow_zero, one_mul,
        map_add, map_mul, c0_p, zero_mul, zero_add, map_mul, map_pow, coeffZero_teichmuller] at this
      exact this
    have h2 : g (n + 1) ∈ J0 p := (mem_J _).2 ((mul_dvd_mul_iff_left (pow_ne_zero _ pFlat_ne_zero₇)).1
      (by rw [← pow_succ]; exact h1))
    have h3 : (p : Ainf p) ^ (n + 1 - (n + 1)) * tm (pb p) ^ (n + 1) * g (n + 1) ∈ J0 p ^ (n + 1 + 1) := by
      rw [Nat.sub_self, pow_zero, one_mul, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow tm_pb_mem_J0 _) h2
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact h2
    · exact ih g (p_mul_J (by simpa using sub_mem h h3)) i (by omega)

theorem ev_zero {f : (Ainf p)[X]} (h : (p : AmaxWithCoefficients p ℤ_[p]) ∣ ev f) : f.map (rho p) = 0 := by
  set n := f.natDegree
  have e : (p : AmaxWithCoefficients p ℤ_[p]) ^ n * ev f =
      mA p (∑ i ∈ Finset.range (n + 1), (p : Ainf p) ^ (n - i) * tm (pb p) ^ i * f.coeff i) := by
    rw [map_sum, coe_eval₂RingHom, eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, mA_tm_pb_eq_prime_mul_Tp, mul_pow]
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi), pow_add]
    ring
  have := indep n _ (mem_J0_pow_of_prime_pow_dvd_mA (k := n + 1) (by rw [← e, pow_succ]; exact mul_dvd_mul_left _ h))
  ext i
  rw [coeff_map, coeff_zero]
  rcases le_or_gt i n with hi | hi
  · exact rho_J (this i hi)
  · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]

def Red (z : AmaxWithCoefficients p ℤ_[p]) (P : (kr p)[X]) : Prop := ∃ f, f.map (rho p) = P ∧ (p : AmaxWithCoefficients p ℤ_[p]) ∣ z - ev f
theorem Red.uniq {z} {P Q : (kr p)[X]} (h : Red z P) (h' : Red z Q) : P = Q := by
  obtain ⟨f, rfl, hf⟩ := h; obtain ⟨g, rfl, hg⟩ := h'
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  refine ev_zero ?_
  rw [map_sub]; convert dvd_sub hg hf using 1; ring
theorem Red.add {a b} {P Q : (kr p)[X]} (h : Red a P) (h' : Red b Q) : Red (a + b) (P + Q) := by
  obtain ⟨f, rfl, hf⟩ := h; obtain ⟨g, rfl, hg⟩ := h'
  exact ⟨f + g, Polynomial.map_add .., by rw [map_add]; convert dvd_add hf hg using 1; ring⟩
theorem Red.mul {a b} {P Q : (kr p)[X]} (h : Red a P) (h' : Red b Q) : Red (a * b) (P * Q) := by
  obtain ⟨f, rfl, hf⟩ := h; obtain ⟨g, rfl, hg⟩ := h'
  exact ⟨f * g, Polynomial.map_mul .., by
    rw [map_mul]; convert dvd_add (hf.mul_right b) (hg.mul_left (ev f)) using 1; ring⟩
theorem reduction_ainf_const (x : Ainf p) : Red (mA p x) (C (rho p x)) := ⟨C x, map_C _, by simp⟩
theorem red_T : Red (TeichmullerPFlatDivP p) X := ⟨X, map_X _, by simp⟩
theorem red_zero : Red (0 : AmaxWithCoefficients p ℤ_[p]) 0 := by simpa using reduction_ainf_const (p := p) 0
theorem red_one : Red (1 : AmaxWithCoefficients p ℤ_[p]) 1 := by simpa using reduction_ainf_const (p := p) 1
theorem Red.pow {a} {P : (kr p)[X]} (h : Red a P) : ∀ n : ℕ, Red (a ^ n) (P ^ n)
  | 0 => by simpa using red_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h
theorem red_sum {ι : Type} (s : Finset ι) {a : ι → AmaxWithCoefficients p ℤ_[p]} {P : ι → (kr p)[X]}
    (h : ∀ i ∈ s, Red (a i) (P i)) : Red (∑ i ∈ s, a i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using red_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (s.mem_insert_self i)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem J_ev : ∀ (m : ℕ) (x : Ainf p), x ∈ J0 p ^ m → ∃ f, mA p x = (p : AmaxWithCoefficients p ℤ_[p]) ^ m * ev f := by
  intro m
  induction m with
  | zero => exact fun x _ => ⟨C x, by simp⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) ?_
    · obtain ⟨f, hf⟩ := ih u hu
      rw [J0_eq, Ideal.mem_span_pair] at hv
      obtain ⟨a, b, rfl⟩ := hv
      refine ⟨f * (C a + C b * X), ?_⟩
      simp only [map_mul, map_add, map_natCast, hf, mA_tm_pb_eq_prime_mul_Tp, coe_eval₂RingHom, eval₂_C, eval₂_X]
      ring
    · rintro u v ⟨f, hf⟩ ⟨g, hg⟩
      exact ⟨f + g, by rw [map_add, map_add, hf, hg, mul_add]⟩
theorem red_ex (z : AmaxWithCoefficients p ℤ_[p]) : ∃ P, Red z P := by
  obtain ⟨y, hy⟩ := M_dense z 1
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, hj, e⟩ := hn n le_rfl
  obtain ⟨x, rfl⟩ := iR_padicInt_bijective.2 j
  obtain ⟨f, hf⟩ := J_ev n x (mem_J0_pow_of_iR_mem_JR_pow hj)
  have : m0 p ℤ_[p] y = ev f := amax_p_pow_mul_cancel (n := n) (by
    rw [← hf]; show _ = aM p ℤ_[p] _; rw [← m0_a0, ← e, map_mul, map_pow, map_natCast])
  exact ⟨_, f, rfl, by simpa [this] using hy⟩

end ArtinAllFieldsProofs.UnipotentResidualBasis.Reg

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.OmegaElement

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal Polynomial

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem af1_mem_span_pow_iff (hp0 : (p : K) ≠ 0) (n : ℕ) (x : ultrametricClosedUnitBallSubring K) :
    x ∈ span {(p : ultrametricClosedUnitBallSubring K)} ^ n ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (ultrametricClosedUnitBallSubring_norm_le c)
  · intro h
    refine ⟨⟨(x : K) / (p : K) ^ n, ?_⟩, ?_⟩
    · rw [ultrametricClosedUnitBallSubring_mem, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · apply Subtype.ext
      push_cast
      field_simp

theorem ultrametricClosedUnitBallSubring_adic [CompleteSpace K] (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1) :
    ¬IsUnit (p : ultrametricClosedUnitBallSubring K) ∧ IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K) := by
  have hpK : (p : K) ≠ 0 := norm_pos_iff.mp hp0
  have hsm : ∀ (n : ℕ) (x y : ultrametricClosedUnitBallSubring K), x ≡ y [SMOD (span {(p : ultrametricClosedUnitBallSubring K)} ^ n •
      (⊤ : Submodule (ultrametricClosedUnitBallSubring K) (ultrametricClosedUnitBallSubring K)))] ↔ ‖(x : K) - y‖ ≤ ‖(p : K)‖ ^ n := by
    intro n x y
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
    rw [af1_mem_span_pow_iff hpK]
    push_cast
    rfl
  refine ⟨?_, { haus' := ?_, prec' := ?_ }⟩
  · rintro ⟨u, hu⟩
    have h1 := congrArg (fun z : ultrametricClosedUnitBallSubring K => ‖(z : K)‖) u.mul_inv
    simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one] at h1
    rw [hu] at h1
    have h2 : ‖((p : ultrametricClosedUnitBallSubring K) : K)‖ = ‖(p : K)‖ := by simp
    rw [h2] at h1
    have h3 := ultrametricClosedUnitBallSubring_norm_le (↑u⁻¹ : ultrametricClosedUnitBallSubring K)
    have : ‖(p : K)‖ * ‖((↑u⁻¹ : ultrametricClosedUnitBallSubring K) : K)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right hp0.le h3) hp1
    linarith
  · intro x hx
    have hle : ∀ n, ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
      intro n
      have := (hsm n x 0).mp (hx n)
      simpa using this
    apply Subtype.ext
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
    have : ‖(x : K)‖ ≤ 0 := ge_of_tendsto ht (Filter.Eventually.of_forall hle)
    simpa using (norm_le_zero_iff.mp this)
  · intro f hf
    have hd : ∀ n, dist (f n : K) (f (n + 1) : K) ≤ 1 * ‖(p : K)‖ ^ n := by
      intro n
      rw [one_mul, dist_eq_norm]
      exact (hsm n _ _).mp (hf (Nat.le_succ n))
    have hcs := cauchySeq_of_le_geometric _ _ hp1 hd
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
    have hLn : ‖L‖ ≤ 1 := by
      have := (continuous_norm.tendsto L).comp hL
      exact le_of_tendsto this (Filter.Eventually.of_forall fun n => ultrametricClosedUnitBallSubring_norm_le (f n))
    refine ⟨⟨L, hLn⟩, fun n => ?_⟩
    rw [hsm]
    have h1 : Filter.Tendsto (fun m => ‖(f n : K) - f m‖) Filter.atTop (nhds ‖(f n : K) - L‖) :=
      ((continuous_norm.comp (continuous_const.sub continuous_id)).tendsto L).comp hL
    exact le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨n, fun m hm => (hsm n _ _).mp (hf hm)⟩)

variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

theorem isSemiperfectModP_closedUnitBall [IsAlgClosed K] : isSemiperfectModP (ultrametricClosedUnitBallSubring K) p := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hp.out.pos
  have hzn : ‖z‖ ≤ 1 := by
    have : ‖z‖ ^ p ≤ 1 := by rw [← norm_pow, hz]; exact ultrametricClosedUnitBallSubring_norm_le x
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp this
  refine ⟨Ideal.Quotient.mk _ ⟨z, hzn⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  congr 1
  apply Subtype.ext
  push_cast
  exact hz

theorem ultrametricClosedUnitBallSubring_exists_eps [IsAlgClosed K] (hp0 : 0 < ‖(p : K)‖) :
    ∃ ε : PreTilt (ultrametricClosedUnitBallSubring K) p, ε.untilt = 1 ∧ (tiltPthRoot p ε).untilt ≠ 1 := by
  have hpp := hp.out
  have hpK : (p : K) ≠ 0 := norm_pos_iff.mp hp0
  have : NeZero (p : K) := ⟨hpK⟩
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root (cyclotomic p K) (by
    rw [degree_cyclotomic, Nat.totient_prime hpp]
    have := hpp.two_le
    exact_mod_cast (by omega : p - 1 ≠ 0))
  have hprim : IsPrimitiveRoot μ p := (isRoot_cyclotomic_iff).mp hμ
  let t : ℕ → K := fun n => Nat.rec (motive := fun _ => K) μ
    (fun _ w => Classical.choose (IsAlgClosed.exists_pow_nat_eq w hpp.pos)) n
  have ht0 : t 0 = μ := rfl
  have hts : ∀ n, t (n + 1) ^ p = t n := fun n =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (t n) hpp.pos)
  have htμ : ∀ n, t n ^ p ^ n = μ := by
    intro n
    induction n with
    | zero => simp [ht0]
    | succ n ih => rw [pow_succ', pow_mul, hts, ih]
  have ht1 : ∀ n, t n ^ p ^ (n + 1) = 1 := by
    intro n; rw [pow_succ, pow_mul, htμ, hprim.pow_eq_one]
  have htn : ∀ n, ‖t n‖ ≤ 1 := fun n =>
    (af1_norm_root_one (pow_ne_zero _ hpp.ne_zero) (ht1 n)).le
  let c : ℕ → ultrametricClosedUnitBallSubring K := fun n => match n with
    | 0 => 1
    | n + 1 => ⟨t n, htn n⟩
  have hc : ∀ n, c (n + 1) ^ p = c n := by
    intro n
    cases n with
    | zero => apply Subtype.ext; simp [c, ht0, hprim.pow_eq_one]
    | succ n => apply Subtype.ext; simp [c, hts]
  have hcp : ∀ n, c n ^ p ^ n = 1 := by
    intro n
    cases n with
    | zero => simp [c]
    | succ n => apply Subtype.ext; simp [c, ht1]
  let ε : PreTilt (ultrametricClosedUnitBallSubring K) p :=
    (⟨fun n => Ideal.Quotient.mk _ (c n), fun n => by rw [← map_pow, hc]⟩ :
      Perfection (ModP (ultrametricClosedUnitBallSubring K) p) p)
  refine ⟨ε, ?_, ?_⟩
  · show Perfection.teichmuller p (span {(p : ultrametricClosedUnitBallSubring K)}) ε = 1
    apply Perfection.teichmuller_spec
    intro n
    exact ⟨c n, rfl, by rw [hcp]; exact SModEq.refl _⟩
  · have h1 : (tiltPthRoot p ε).untilt = ⟨μ, (af1_norm_root_one hpp.ne_zero hprim.pow_eq_one).le⟩ := by
      show Perfection.teichmuller p (span {(p : ultrametricClosedUnitBallSubring K)}) (tiltPthRoot p ε) = _
      apply Perfection.teichmuller_spec
      intro n
      refine ⟨c (n + 1), ?_, ?_⟩
      · show _ = PreTilt.coeff n (tiltPthRoot p ε)
        rw [tiltPthRoot, PreTilt.coeff_frobeniusEquiv_symm]
        rfl
      · have : c (n + 1) ^ p ^ n = ⟨μ, (af1_norm_root_one hpp.ne_zero hprim.pow_eq_one).le⟩ := by
          apply Subtype.ext; simp [c, htμ]
        rw [this]
        exact SModEq.refl _
    rw [h1]
    intro h
    apply hprim.ne_one hpp.one_lt
    exact congrArg Subtype.val h

end

end AbsoluteGrothendieck.GaussFields.H1

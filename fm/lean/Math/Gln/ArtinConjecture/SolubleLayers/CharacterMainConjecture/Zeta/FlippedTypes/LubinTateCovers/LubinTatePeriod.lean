import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.TiltedDisc
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.LubinTatePeriod
open Filter Topology PadicHodge PadicHodge.G
variable {p f : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {y u : Fl p} {b : BdRPlus p}

def Bd (y : Fl p) : AddSubmonoid (BdRPlus p) where
  carrier := {b | ∃ r d, b = aD p (tm y) * aD p r + xiBdRPlus p * d ∧ ‖p * thD p d‖ ≤ nF y}
  zero_mem' := ⟨0, 0, by simp, by simp [tiltNorm_nonneg₄]⟩
  add_mem' := by
    rintro _ _ ⟨r, d, rfl, h⟩ ⟨r', d', rfl, h'⟩
    exact ⟨r + r', d + d', by rw [map_add]; ring, by rw [map_add, mul_add]; exact P.Phase.norm_add_le_of_le_ultrametric₄ h h'⟩

theorem Bd_mono (h : nF u ≤ nF y) (hb : b ∈ Bd u) : b ∈ Bd y := by
  obtain ⟨r, d, rfl, l⟩ := hb
  obtain ⟨v, rfl⟩ := (tilt_dvd_iff_nF_le _ _).2 h
  exact ⟨tm v * r, d, by rw [tiltTeichmuller_mul, map_mul, map_mul, mul_assoc], l.trans h⟩

theorem teichmuller_pFlat_mul : aD p (tm (pb p * y)) = (p - xiBdRPlus p) * aD p (tm y) := by rw [tiltTeichmuller_mul, map_mul]; simp [xiBdRPlus, xi]

theorem norm_theta_teichmuller : ‖thD p (aD p (tm y))‖ = nF y := by rw [G.thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, nF]
theorem norm_theta_ainf_le_one (r : Ainf p) : ‖thD p (aD p r)‖ ≤ 1 := by rw [G.thetaBdR_ainfToBdRPlus]; exact nOC _

theorem Bd_shift (k : ℕ) : p ^ k * b ∈ Bd (pb p ^ k * y) ↔ b ∈ Bd y := by
  induction k generalizing b y with
  | zero => simp
  | succ k ih =>
  rw [pow_succ, pow_succ, mul_assoc, mul_assoc, ih]
  have le : ∀ r, ‖thD p (aD p (tm y) * aD p r)‖ ≤ nF y := fun r => by rw [map_mul]; exact P.Phase.nmul' norm_theta_teichmuller.le (norm_theta_ainf_le_one r)
  constructor <;> rintro ⟨r, d, e, l⟩
  · obtain ⟨i, hi⟩ := ((G.D_unit (p : BdRPlus p)).2 (by simp [hp.1.ne_zero])).exists_right_inv
    rw [teichmuller_pFlat_mul] at e
    rw [norm_mul, tiltNorm_mul₂, tiltNorm_pFlat₄] at l
    refine ⟨r, i * (d - aD p (tm y) * aD p r), by linear_combination i * e + (aD p (tm y) * aD p r - b) * hi, ?_⟩
    rw [← map_natCast (thD p), ← map_mul (thD p), ← mul_assoc, hi, one_mul, map_sub]
    exact P.Phase.norm_sub_le_of_le_ultrametric₂ (le_of_mul_le_mul_left l (by simp [hp.1.ne_zero])) (le r)
  · refine ⟨r, aD p (tm y) * aD p r + p * d, by rw [teichmuller_pFlat_mul, e]; ring, ?_⟩
    rw [norm_mul, tiltNorm_mul₂, tiltNorm_pFlat₄, map_add]; gcongr
    exact P.Phase.norm_add_le_of_le_ultrametric₄ (le r) (by rwa [map_mul, map_natCast])

theorem term_mem (k : ℤ) (h : ‖(p : ℂ_[p])‖ ^ k * nF u ≤ nF y) : fD p (p ^ k) * aD p (tm u) ∈ Bd y := by
  have self : aD p (tm u) ∈ Bd u := ⟨1, 0, by simp, by simp [tiltNorm_nonneg₄]⟩
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast] at h ⊢
    rw [map_pow, map_natCast]; exact Bd_mono (by rwa [tiltNorm_mul₂, tiltNorm_pow₃, tiltNorm_pFlat₄]) ((Bd_shift k).2 self)
  · rw [zpow_neg, zpow_natCast] at h ⊢
    rw [inv_mul_le_iff₀ (pow_pos (by simp [hp.1.ne_zero]) _)] at h
    rw [← Bd_shift k, ← map_natCast (fD p), ← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by simp [hp.1.ne_zero]), map_one, one_mul]
    exact Bd_mono (by rwa [tiltNorm_mul₂, tiltNorm_pow₃, tiltNorm_pFlat₄]) self

theorem Bd_open (h : 0 < nF y) : ∃ m, ∀ b ∈ Rec.ReciprocityPeriods.U 2 m, b ∈ Bd y := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h (Rec.LF.norm_p_lt p ℂ_[p])
  refine ⟨m, ?_⟩
  rintro _ ⟨r, d, rfl⟩
  exact add_mem (Bd_mono (by simpa [tiltNorm_pow₃, tiltNorm_pFlat₄] using hm.le) ((Bd_shift (y := 1) m).2 ⟨r, 0, by simp [tm], by simp [tiltNorm_nonneg₄]⟩))
    ⟨0, xiBdRPlus p * d, by rw [map_zero]; ring, by rw [map_mul, thetaBdR_xi]; simp [tiltNorm_nonneg₄]⟩

theorem two_terms (h0 : 0 < nF y) (h1 : nF y < 1) (hu : pb p * y ∣ u) (h : xiBdRPlus p * b - (aD p (tm u) + p * aD p (tm y)) ∈ Bd (pb p * (y * y))) :
    ‖thD p b‖ = nF y := by
  obtain ⟨v, rfl⟩ := hu
  obtain ⟨r, d, e, l⟩ := h
  obtain ⟨V, e⟩ : ∃ V, xiBdRPlus p * (b - d - aD p (tm y)) = (p - xiBdRPlus p) * aD p (tm y) * aD p V := by
    rw [mul_assoc, teichmuller_pFlat_mul, teichmuller_pFlat_mul, tiltTeichmuller_mul, tiltTeichmuller_mul, map_mul, map_mul] at e
    exact ⟨1 + tm v + tm y * r, by rw [map_add, map_add, map_one, map_mul]; linear_combination e⟩
  obtain ⟨w, rfl⟩ : xi p ∣ V := xi_dvd_of_xi_dvd_ainfToBdRPlus ((thetaBdR_eq_zero_iff_xi_dvd _).1 (by
    have := congrArg (thD p) e.symm
    simp only [map_mul, map_sub, thetaBdR_xi, zero_mul, sub_zero, map_natCast] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (NeZero.ne _) (norm_pos_iff.1 (by rwa [norm_theta_teichmuller])))))
  have e : b - aD p (tm y) = d + (p - xiBdRPlus p) * aD p (tm y) * aD p w :=
    sub_eq_zero.1 (eq_zero_of_xB_mul_eq_zero _ (by rw [map_mul] at e; unfold xiBdRPlus at *; linear_combination e))
  rw [← norm_theta_teichmuller]; apply P.Phase.neq
  rw [norm_mul, tiltNorm_mul₂, tiltNorm_mul₂, tiltNorm_pFlat₄] at l
  rw [← map_sub, e, map_add, norm_theta_teichmuller, map_mul, map_mul, map_sub, thetaBdR_xi, sub_zero, map_natCast]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((P.Phase.nmul' le_rfl (norm_theta_ainf_le_one w)).trans_lt ?_))
  · exact (le_of_mul_le_mul_left l (by simp [hp.1.ne_zero])).trans_lt (mul_lt_of_lt_one_left h0 h1)
  · rw [norm_mul, norm_theta_teichmuller]; exact mul_lt_of_lt_one_left h0 (Rec.LF.norm_p_lt p ℂ_[p])

theorem norm_root {z : ℂ_[p]} (h : IsPrimitiveRoot z p) : ‖z - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have le : ∀ {a b : ℂ_[p]}, IsPrimitiveRoot a p → IsPrimitiveRoot b p → ‖b - 1‖ ≤ ‖a - 1‖ := fun ha hb => by
    obtain ⟨i, -, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    simpa using Rec.LF.norm_pow_sub_le (ha.isOfFinOrder hp.1.ne_zero).norm_eq_one.le norm_one.le i
  rw [← Rec.LF.norm_p p ℂ_[p], ← Polynomial.eval_one_cyclotomic_prime (R := ℂ_[p]) (p := p),
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h, Polynomial.eval_prod, norm_prod, ← Nat.totient_prime hp.1, ← h.card_primitiveRoots]
  refine (Finset.prod_eq_pow_card fun a ha => ?_).symm
  replace ha := isPrimitiveRoot_of_mem_primitiveRoots ha
  simpa [norm_sub_rev] using (le h ha).antisymm (le ha h)

theorem mu_eq (z : P.Roots p) : ∃ m, Rec.mu z = xiBdRPlus p * m ∧ ‖thD p m‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  obtain ⟨y, h, e⟩ := Rec.ReciprocityPeriods.mu_spec z
  simp only [Rec.ReciprocityPeriods.isTilt_iff, PadicComplex.coe_eq] at h
  have a : (rt 1 y ^ p).untilt = 1 := Subtype.ext (by rw [tiltRoot_succ_pow, h]; simp [P.Roots.ζ, (z.ker 1).2])
  have b : ((rt 1 y).untilt : ℂ_[p]) ≠ 1 := by
    rw [h, Ne, map_eq_one_iff _ (RingHom.injective _), P.Roots.ζ, Units.val_eq_one, z.ker]
    simpa using hp.1.one_lt
  have m := tm_sub_one_mul_xt (rt 1 y)
  rw [tiltRoot_succ_pow, tiltRoot_zero] at m
  obtain ⟨u, hu⟩ := (associated_xt_xi a fun e => b (by rw [e]; rfl)).symm
  refine ⟨aD p u * aD p (tm (rt 1 y) - 1), by rw [e, ← (aD p).map_one, ← map_sub, ← m, ← hu, map_mul, map_mul, xiBdRPlus]; ring, ?_⟩
  have : ‖thD p (aD p u)‖ = 1 := (norm_theta_ainf_le_one _).antisymm (by
    have := P.Phase.nmul' (le_refl ‖thD p (aD p u)‖) (norm_theta_ainf_le_one u⁻¹.1)
    rwa [← map_mul, ← map_mul, u.mul_inv, map_one, map_one, norm_one] at this)
  rw [map_mul, norm_mul, this, one_mul, map_sub, map_sub, G.thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, map_one, map_one]
  exact norm_root (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (by simpa using congrArg Subtype.val a) b))

variable {C : Rec.Cover p K Unit} {r : Rec.Emb p K → ℕ} {τ : Rec.Emb p K} {n : ℕ} {v : C.X}

theorem hasSum_shift (h : C.IsInd f r fun _ => 1) (hr : r τ = n % f) (x) :
    HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * C.D.T x () (Rec.ppow p (n + f * l))) (p ^ (n / f) * C.q τ x) := by
  have e := Nat.mod_add_div n f
  rw [← hr] at e
  generalize n / f = k at e
  refine (((Equiv.addLeft (k : ℤ)).hasSum_iff.2 (h.q_eq τ x)).mul_left _).congr_fun fun l => ?_
  have := NeZero.ne (p : ℂ_[p])
  simp [← e, mul_add, add_assoc, zpow_add₀ this]; field_simp

theorem norm_T (x l) : ‖C.D.T x () (Rec.ppow p l)‖ = C.D.rad x ^ (p : ℝ) ^ l := by
  rw [Rec.Tower₄.T_eq, Rec.Tower₄.norm_sharp, P.Phase.norm_frobeniusIterate, Rec.Tower₄.rad_eq, ← pi_norm_const (ι := Unit) (Rec.Tower₄.co C.D x ())]

theorem norm_lift (hf : 2 ≤ f) {F : C.D.holIn (Rec.CompletedUnramifiedField p K)}
    (hF : ∀ x, HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * C.D.T x () (Rec.ppow p (n + f * l))) (F.1 x)) {w : ℝ} (w0 : 0 < w) (w1 : w < 1)
    (wp : ‖(p : ℂ_[p])‖ = w ^ (p ^ f - 1 : ℝ)) (hn : ‖C.D.T v () (Rec.ppow p n)‖ = w ^ (p ^ f : ℝ))
    (e : C.D.lift K v F = xiBdRPlus p * b) : ‖thD p b‖ = w := by
  have : ∀ m : ℤ, ∃ y, C.D.lift K v (C.D.var _ () (Rec.ppow p m)) = aD p (tm y) ∧ nF y = ‖C.D.T v () (Rec.ppow p m)‖ := fun m => by
    have rt : ∀ x (k : ℕ), C.D.T x () (Rec.ppow p (m - (k + 1 : ℕ))) ^ p = C.D.T x () (Rec.ppow p (m - k)) := fun x k => by
      rw [show m - k = (1 : ℕ) + (m - (k + 1 : ℕ)) by omega, Rec.Tower₄.ppow_add, AddChar.map_nsmul_eq_pow, pow_one]
    obtain ⟨y, hy⟩ := Rec.ReciprocityPeriods.exists_isTilt (r := fun k => C.D.T v () (Rec.ppow p (m - k))) (rt v)
      (by rw [Rec.Tower₄.T_eq]; exact (Rec.Tower₄.sharp_lt (Rec.Tower₄.co_lt _ _ _) _).le)
    exact ⟨y, by simpa using (Rec.Disc.lift_teich (K := K) (fun k => C.D.var _ () (Rec.ppow p (m - k))) y
      (fun k => Subtype.ext (funext (rt · k))) hy), congrArg norm (by simpa [tiltRoot_zero] using Rec.ReciprocityPeriods.isTilt_iff.1 hy 0)⟩
  choose y y1 y2 using fun l : ℤ => this (n + f * l)
  replace y2 : ∀ l, nF (y l) = w ^ (p ^ f * (p ^ f) ^ l : ℝ) := fun l => by
    rw [y2, norm_T, zpow_add₀ P.Phase.pR0.ne', Real.rpow_mul (x := C.D.rad v) (norm_nonneg _), ← norm_T, hn, ← Real.rpow_mul w0.le, zpow_mul, zpow_natCast]
  have hq : (4 : ℝ) ≤ p ^ f := by
    exact_mod_cast (Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos hf)
  generalize (p : ℝ) ^ f = q at hq y2 wp
  have q0 : 0 < q := by linarith
  have yw : nF (y (-1)) = w := by simp [y2, q0.ne']
  have nb : nF (pb p * (y (-1) * y (-1))) = w ^ (q + 1) := by
    simp [tiltNorm_mul₂, tiltNorm_pFlat₄, wp, yw, ← mul_assoc, ← Real.rpow_add_one w0.ne']
  rw [← yw]
  refine two_terms (u := y 0) (by rwa [yw]) (by rwa [yw]) ((tilt_dvd_iff_nF_le _ _).2 (by
    rw [tiltNorm_mul₂, tiltNorm_pFlat₄, wp, yw, ← Real.rpow_add_one w0.ne', y2]; simp)) ?_
  generalize pb p * _ = Y at nb
  obtain ⟨m, hm⟩ := Bd_open (y := Y) (by rw [nb]; positivity)
  obtain ⟨ε, ε0, hε⟩ := Rec.Disc.lift_cont (D := C.D) (K := K) (x := v) 2 m
  have : ∀ l : ℤ, ∃ g, C.D.lift K v g = fD p (p ^ (-l)) * aD p (tm (y l)) ∧
      ∀ x, g.1 x = (p : ℂ_[p]) ^ (-l) * C.D.T x () (Rec.ppow p (n + f * l)) := fun l => by
    have c : (((p : PadicAlgCl p) ^ (-l) : PadicAlgCl p) : ℂ_[p]) = p ^ (-l) := by rw [PadicComplex.coe_eq, map_zpow₀, map_natCast]
    have mem : (((p : PadicAlgCl p) ^ (-l) : PadicAlgCl p) : ℂ_[p]) ∈ Rec.CompletedUnramifiedField p K := Subring.le_topologicalClosure _
      (Subring.subset_closure (.inl ⟨(Rec.LF.nonempty_emb p K).some, p ^ (-l), by rw [c, map_zpow₀, map_natCast]⟩))
    exact ⟨⟨_, Rec.Disc.const_mem mem⟩ * C.D.var _ () (Rec.ppow p (n + f * l)), by rw [map_mul, y1, Rec.Disc.lift_const _ mem],
      fun x => by rw [← c]; rfl⟩
  choose g g1 g2 using this
  simp only [← g2] at hF
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset ℤ, {0, -1} ⊆ s ∧ ∀ l ∉ s, ‖(g l).1 v‖ ≤ ε := by
    have := eventually_cofinite.1 ((tendsto_zero_iff_norm_tendsto_zero.1 (hF v).summable.tendsto_cofinite_zero).eventually_le_const ε0)
    exact ⟨{0, -1} ∪ this.toFinset, Finset.subset_union_left, by simp⟩
  have h1 := hm _ (hε (F - ∑ l ∈ s, g l) fun x hx => by
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, Pi.sub_apply, Finset.sum_apply, ← (s.hasSum_iff_compl.1 (hF x)).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ε0.le fun l => le_trans ?_ (s2 l l.2)
    simp only [g2, norm_mul, norm_T]; gcongr; exact norm_nonneg _)
  have h2 : ∑ l ∈ s \ {0, -1}, C.D.lift K v (g l) ∈ Bd Y := sum_mem fun i hi => by
    rw [g1]; apply term_mem
    rw [nb, y2, wp, ← Real.rpow_mul_intCast w0.le, ← Real.rpow_add w0, Real.rpow_le_rpow_left_iff_of_base_lt_one w0 w1, Int.cast_neg]
    obtain k | k : (1 : ℝ) ≤ i ∨ (i : ℝ) + 2 ≤ 0 := by simp at hi; norm_cast; omega
    all_goals clear * - k hq q0
    · have := P.LubinTateResidues.bernoulli_int (q := q) (by linarith) i 0
      simp only [zpow_zero, Int.cast_zero] at this
      have : 1 ≤ i * (q - 1) := by nlinarith
      nlinarith
    · have : 0 < q * q ^ i := by positivity
      nlinarith
  have := add_mem h1 h2
  rwa [map_sub, map_sum, Finset.sum_sdiff_eq_sub s1, sub_add_sub_cancel, e, Finset.sum_pair (by decide), g1, g1, neg_zero, zpow_zero,
    map_one, one_mul, neg_neg, zpow_one, map_natCast] at this

theorem norm_per (h : C.IsInd f r fun _ => 1) (hr : r τ = n % f) (hv : C.q τ v = 0)
    (hn : ‖C.D.T v () (Rec.ppow p n)‖ ^ (p ^ f - 1) = (p : ℝ)⁻¹ ^ p ^ f) (z : P.Roots p) :
    ‖p ^ (n / f) * C.per z v τ‖ * (p : ℝ)⁻¹ ^ (1 / (p - 1 : ℝ) - 1 / (p ^ f - 1 : ℝ)) = 1 := by
  obtain ⟨g, b, g1, b1, e⟩ := Rec.Disc.isPeriod_iff.1 (C.isPeriod_per z hv)
  obtain ⟨m, m1, m2⟩ := mu_eq z
  have root : ∀ {x : ℂ_[p]} {k : ℕ} {c : ℝ}, 1 < k → ‖x‖ ^ (k - 1) = c → ‖x‖ = c ^ (1 / (k - 1 : ℝ)) := fun {x k c} l e => by
    rw [← e, ← Nat.cast_pred (by omega), one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]
  have q := Nat.one_lt_pow (n := f) (by have := h.two_le; omega) hp.1.one_lt
  have q' : (0 : ℝ) < p ^ f - 1 := sub_pos.2 (mod_cast q)
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 P.Phase.pR0
  have := norm_lift (n := n) (v := v) (F := p ^ (n / f) * g) (b := (p : BdRPlus p) ^ (n / f) * b * m) (w := (p : ℝ)⁻¹ ^ (1 / (p ^ f - 1 : ℝ))) h.two_le
    (fun x => by simpa [g1] using hasSum_shift h hr x) (by positivity)
    (Real.rpow_lt_one p0.le (inv_lt_one_of_one_lt₀ P.Phase.pR) (by positivity))
    (by rw [one_div, Real.rpow_inv_rpow p0.le q'.ne', Rec.LF.norm_p p ℂ_[p]])
    (by rw [root q hn, ← Real.rpow_natCast_mul p0.le, mul_comm, Real.rpow_mul p0.le, Nat.cast_pow])
    (by rw [map_mul, map_pow, map_natCast, e, m1]; ring)
  rw [map_mul, norm_mul, map_mul, map_pow, map_natCast, b1, root hp.1.one_lt m2] at this
  rw [Real.rpow_sub p0, ← mul_div_assoc, this, div_self (by positivity)]

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.LubinTatePeriod

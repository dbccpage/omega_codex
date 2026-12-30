import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
section

open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_padicComplex_pos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 p_ne_zero
theorem nOC (a : PadicComplexIntegers₃ p) : ‖(a : ℂ_[p])‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 a.2
theorem mk_eq_iff (a b : PadicComplexIntegers₃ p) : (Ideal.Quotient.mk (span {(p : PadicComplexIntegers₃ p)}) a = Ideal.Quotient.mk _ b) ↔
    ‖(a : ℂ_[p]) - b‖ ≤ ‖(p : ℂ_[p])‖ := by
  have := mem_span_p_pow_iff_norm_le 1 (a - b)
  rw [pow_one, pow_one] at this
  rw [Ideal.Quotient.eq, this]; rfl

def rt (n : ℕ) : Fl p →+* Fl p := ((frobeniusEquiv (Fl p) p).symm : Fl p →+* Fl p) ^ n
theorem tiltRoot_eq_iterate_frobenius_symm (n : ℕ) (x : Fl p) : rt n x = (frobeniusEquiv (Fl p) p).symm^[n] x := by
  simp [rt]
theorem tiltRoot_pow₂ (n : ℕ) (x : Fl p) : rt n x ^ p ^ n = x := by
  rw [tiltRoot_eq_iterate_frobenius_symm]; simp
theorem tiltRoot_apply_pow (n : ℕ) (x : Fl p) : rt n (x ^ p ^ n) = x := by rw [map_pow, tiltRoot_pow₂]
theorem tiltRoot_zero (x : Fl p) : rt 0 x = x := rfl
theorem tiltRoot_succ_pow (n : ℕ) (x : Fl p) : rt (n + 1) x ^ p = rt n x := by
  rw [tiltRoot_eq_iterate_frobenius_symm, tiltRoot_eq_iterate_frobenius_symm, Function.iterate_succ_apply']
  exact (frobeniusEquiv (Fl p) p).apply_symm_apply _
theorem coeff_zero_tiltRoot₂ (n : ℕ) (x : Fl p) : PreTilt.coeff 0 (rt n x) = PreTilt.coeff n x := by
  rw [tiltRoot_eq_iterate_frobenius_symm]; simp
theorem mk_untilt_tiltRoot₂ (n : ℕ) (x : Fl p) :
    Ideal.Quotient.mk _ (rt n x).untilt = PreTilt.coeff n x := by
  rw [PreTilt.mk_untilt_eq_coeff_zero, coeff_zero_tiltRoot₂]
theorem tilt_ext_coeff {x y : Fl p} (h : ∀ n, PreTilt.coeff n x = PreTilt.coeff n y) : x = y :=
  Perfection.ext h
theorem tilt_ext_untilt_rt {x y : Fl p} (h : ∀ n, (rt n x).untilt = (rt n y).untilt) : x = y :=
  tilt_ext_coeff fun n => by rw [← mk_untilt_tiltRoot₂, ← mk_untilt_tiltRoot₂, h]

theorem tiltNorm_mul₂ (x y : Fl p) : nF (x * y) = nF x * nF y := by simp [nF]
theorem tiltNorm_pow₃ (x : Fl p) (n : ℕ) : nF (x ^ n) = nF x ^ n := by simp [nF]
theorem tiltNorm_one₃ : nF (1 : Fl p) = 1 := by simp [nF]
theorem tiltNorm_nonneg₄ (x : Fl p) : 0 ≤ nF x := norm_nonneg _
theorem tiltNorm_le_one₃ (x : Fl p) : nF x ≤ 1 := nOC _
theorem untilt_zero : (0 : Fl p).untilt = 0 := Perfection.teichmuller_zero
theorem tiltNorm_zero : nF (0 : Fl p) = 0 := by simp [nF, untilt_zero]
theorem tiltNorm_tiltRoot_pow (n : ℕ) (x : Fl p) : nF (rt n x) ^ p ^ n = nF x := by rw [← tiltNorm_pow₃, tiltRoot_pow₂]
theorem coeff0_iff (x y : Fl p) :
    PreTilt.coeff 0 x = PreTilt.coeff 0 y ↔ nF (x - y) ≤ ‖(p : ℂ_[p])‖ := by
  have := mk_eq_iff (x - y).untilt 0
  rw [PreTilt.mk_untilt_eq_coeff_zero, map_sub, map_zero, sub_eq_zero] at this
  simpa [nF] using this
theorem coeff0_iff' (x y : Fl p) : nF (x - y) ≤ ‖(p : ℂ_[p])‖ ↔
    ‖(x.untilt : ℂ_[p]) - y.untilt‖ ≤ ‖(p : ℂ_[p])‖ := by
  rw [← coeff0_iff, ← mk_eq_iff]; simp
theorem coeff_iff (n : ℕ) (x y : Fl p) :
    PreTilt.coeff n x = PreTilt.coeff n y ↔ nF (x - y) ≤ ‖(p : ℂ_[p])‖ ^ p ^ n := by
  rw [← coeff_zero_tiltRoot₂, ← coeff_zero_tiltRoot₂ n y, coeff0_iff, ← map_sub, ← tiltNorm_tiltRoot_pow n (x - y)]
  exact (pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (norm_nonneg _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).symm
theorem tiltNorm_eq_zero_iff (x : Fl p) : nF x = 0 ↔ x = 0 :=
  ⟨fun h => tilt_ext_coeff fun n => (coeff_iff n x 0).2 (by rw [sub_zero, h]; positivity),
    fun h => h ▸ tiltNorm_zero⟩
theorem tiltNorm_pos {x : Fl p} (h : x ≠ 0) : 0 < nF x :=
  (tiltNorm_nonneg₄ x).lt_of_ne fun e => h ((tiltNorm_eq_zero_iff x).1 e.symm)
theorem untilt_add (x y : Fl p) :
    ‖((x + y).untilt : ℂ_[p]) - (x.untilt + y.untilt)‖ ≤ ‖(p : ℂ_[p])‖ := by
  have := (mk_eq_iff (x + y).untilt (x.untilt + y.untilt)).1 (by simp)
  simpa using this
theorem untilt_sub (x y : Fl p) :
    ‖((x - y).untilt : ℂ_[p]) - (x.untilt - y.untilt)‖ ≤ ‖(p : ℂ_[p])‖ := by
  have := (mk_eq_iff (x - y).untilt (x.untilt - y.untilt)).1 (by simp)
  simpa using this
theorem norm_p_pow_le_norm_p_pow {m n : ℕ} (h : m ≤ n) : ‖(p : ℂ_[p])‖ ^ n ≤ ‖(p : ℂ_[p])‖ ^ m :=
  pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le h
theorem self_le_prime_pow (n : ℕ) : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
theorem le_of_le_max {a b : ℝ} (h : ∀ n, a ≤ max b (‖(p : ℂ_[p])‖ ^ n)) (hb : 0 ≤ b) : a ≤ b := by
  have := (tendsto_const_nhds (x := b)).max
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p)))
  rw [max_eq_left hb] at this
  exact ge_of_tendsto' this h
theorem tiltNorm_add_le_max (x y : Fl p) : nF (x + y) ≤ max (nF x) (nF y) := by
  refine le_of_le_max (p := p) (fun n => ?_) (le_max_of_le_left (tiltNorm_nonneg₄ _))
  have h1 : nF (rt n (x + y)) ≤ max (max (nF (rt n x)) (nF (rt n y))) ‖(p : ℂ_[p])‖ := by
    rw [map_add]
    have := IsUltrametricDist.norm_add_le_max (((rt n x).untilt : ℂ_[p]) + (rt n y).untilt)
      (((rt n x + rt n y).untilt : ℂ_[p]) - ((rt n x).untilt + (rt n y).untilt))
    rw [add_sub_cancel] at this
    exact this.trans (max_le_max (IsUltrametricDist.norm_add_le_max _ _) (untilt_add _ _))
  rw [← tiltNorm_tiltRoot_pow n (x + y), ← tiltNorm_tiltRoot_pow n x, ← tiltNorm_tiltRoot_pow n y]
  have m : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ p ^ n ≤ b ^ p ^ n := fun a b h h' => pow_le_pow_left₀ h h' _
  rcases le_max_iff.1 h1 with h | h
  · rcases le_max_iff.1 h with h | h
    · exact (m _ _ (tiltNorm_nonneg₄ _) h).trans (by simp)
    · exact (m _ _ (tiltNorm_nonneg₄ _) h).trans (by simp)
  · exact ((m _ _ (tiltNorm_nonneg₄ _) h).trans (norm_p_pow_le_norm_p_pow (self_le_prime_pow n))).trans (le_max_right _ _)
theorem tiltNorm_neg (x : Fl p) : nF (-x) = nF x := by
  have h : nF (-1 : Fl p) ^ 2 = 1 ^ 2 := by rw [← tiltNorm_pow₃]; simp [tiltNorm_one₃]
  rw [neg_eq_neg_one_mul, tiltNorm_mul₂, (pow_left_inj₀ (tiltNorm_nonneg₄ _) zero_le_one two_ne_zero).1 h, one_mul]
theorem tiltNorm_sub_le_max₂ (x y : Fl p) : nF (x - y) ≤ max (nF x) (nF y) := by
  rw [sub_eq_add_neg, ← tiltNorm_neg y]; exact tiltNorm_add_le_max _ _
theorem tiltNorm_sub_comm (x y : Fl p) : nF (x - y) = nF (y - x) := by rw [← tiltNorm_neg, neg_sub]
theorem tiltNorm_sub_le_max_sub_sub (x y z : Fl p) : nF (x - z) ≤ max (nF (x - y)) (nF (y - z)) := by
  simpa using tiltNorm_add_le_max (x - y) (y - z)
theorem tiltNorm_sub_lt_one_iff_untilt (x y : Fl p) : nF (x - y) < 1 ↔ ‖(x.untilt : ℂ_[p]) - y.untilt‖ < 1 := by
  have h := untilt_sub x y
  have h' := h.trans_lt norm_p_lt
  constructor
  · intro a
    have := IsUltrametricDist.norm_add_le_max (((x - y).untilt : ℂ_[p]))
      (-(((x - y).untilt : ℂ_[p]) - (x.untilt - y.untilt)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact this.trans_lt (max_lt a h')
  · intro a
    have := IsUltrametricDist.norm_add_le_max ((x.untilt : ℂ_[p]) - y.untilt)
      (((x - y).untilt : ℂ_[p]) - (x.untilt - y.untilt))
    rw [add_sub_cancel] at this
    exact this.trans_lt (max_lt a h')

theorem ex_seq (a : ℕ → PadicComplexIntegers₃ p) (h : ∀ n, a (n + 1) ^ p = a n) :
    ∃ x : Fl p, ∀ n, (rt n x).untilt = a n := by
  let x : Fl p := Perfection.quotientMulEquiv p (span {(p : PadicComplexIntegers₃ p)}) ⟨a, h⟩
  refine ⟨x, fun n => ?_⟩
  refine Perfection.teichmuller_spec (I := span {(p : PadicComplexIntegers₃ p)}) fun m => ⟨a (m + n), ?_, ?_⟩
  · exact ((congrArg (PreTilt.coeff m) (tiltRoot_eq_iterate_frobenius_symm n x)).trans
      (PreTilt.coeff_iterate_frobeniusEquiv_symm m n x)).symm
  · have := Perfection.coeffMonoidHom_pow_p_pow' (⟨a, h⟩ : Perfection (PadicComplexIntegers₃ p) p) n m
    rw [add_comm m n, show a (n + m) ^ p ^ m = a n from this]
theorem tilt_dvd_iff_nF_le (x y : Fl p) : x ∣ y ↔ nF y ≤ nF x := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨c, rfl⟩
    rw [tiltNorm_mul₂]; exact mul_le_of_le_one_right (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _)
  by_cases hx : x = 0
  · subst hx
    rw [tiltNorm_zero] at h
    rw [(tiltNorm_eq_zero_iff y).1 (le_antisymm h (tiltNorm_nonneg₄ _))]
  have h0 : ∀ n, ((rt n x).untilt : ℂ_[p]) ≠ 0 := fun n e => hx (by
    rw [← tiltNorm_eq_zero_iff, ← tiltNorm_tiltRoot_pow n, nF, e, norm_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  obtain ⟨q, hq⟩ := ex_seq (p := p) (fun n => ⟨(rt n y).untilt / (rt n x).untilt, by
    rw [mem_padicComplexInt_iff_norm_le_one₃, norm_div, div_le_one (norm_pos_iff.2 (h0 n))]
    rw [← tiltNorm_tiltRoot_pow n x, ← tiltNorm_tiltRoot_pow n y] at h
    exact (pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h⟩) fun n => Subtype.ext (by
    push_cast
    rw [div_pow, ← tiltRoot_succ_pow n x, ← tiltRoot_succ_pow n y, map_pow, map_pow]; rfl)
  refine ⟨q, tilt_ext_untilt_rt fun n => Subtype.ext ?_⟩
  rw [map_mul, map_mul, hq]
  push_cast
  rw [mul_div_cancel₀ _ (h0 n)]
theorem ex_root (a : PadicComplexIntegers₃ p) {n : ℕ} (hn : 0 < n) : ∃ b : PadicComplexIntegers₃ p, b ^ n = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) hn
  refine ⟨⟨b, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ?_⟩, Subtype.ext hb⟩
  have := nOC a
  rwa [← hb, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at this
theorem untilt_surj (a : PadicComplexIntegers₃ p) : ∃ x : Fl p, x.untilt = a := by
  choose r hr using fun b : PadicComplexIntegers₃ p => ex_root b (Fact.out : p.Prime).pos
  obtain ⟨x, hx⟩ := ex_seq (fun n => r^[n] a) fun n => by rw [Function.iterate_succ_apply', hr]
  exact ⟨x, hx 0⟩
theorem untilt_pb_eq_p : (pb p).untilt = p := Classical.epsilon_spec (untilt_surj (p : PadicComplexIntegers₃ p))
theorem tiltNorm_pFlat₄ : nF (pb p) = ‖(p : ℂ_[p])‖ := by simp [nF, untilt_pb_eq_p]
theorem pb_pow_dvd_iff_nF_le (k : ℕ) (x : Fl p) : pb p ^ k ∣ x ↔ nF x ≤ ‖(p : ℂ_[p])‖ ^ k := by
  rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pFlat₄]
theorem pFlat_ne_zero₇ : pb p ≠ 0 := fun h => (norm_p_padicComplex_pos (p := p)).ne' (by rw [← tiltNorm_pFlat₄, h, tiltNorm_zero])
theorem tiltNorm_galois₃ (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  rw [nF, untilt_σF]; exact norm_σC g _
theorem galois_pb_eq_kum_mul_and_untilt_kum (g : Γ p) : σF g (pb p) = kummerCocycle₃ g * pb p ∧ (kummerCocycle₃ g).untilt = 1 := by
  have h : σF g (pb p) = kummerCocycle₃ g * pb p := by
    obtain ⟨c, hc⟩ := (tilt_dvd_iff_nF_le (pb p) (σF g (pb p))).2 (tiltNorm_galois₃ g _).le
    exact Classical.epsilon_spec (p := fun e => σF g (pb p) = e * pb p) ⟨c, by rw [hc, mul_comm]⟩
  refine ⟨h, ?_⟩
  have := congrArg PreTilt.untilt h
  rw [untilt_σF, map_mul, untilt_pb_eq_p, map_natCast] at this
  have hp : (p : PadicComplexIntegers₃ p) ≠ 0 := fun h => p_ne_zero (by simpa using congrArg Subtype.val h)
  exact mul_right_cancel₀ hp (by rw [← this, one_mul])
theorem pb_pow_dvd_sub_of_coeff_eq {k : ℕ} {x y : Fl p} (h : PreTilt.coeff k x = PreTilt.coeff k y) :
    pb p ^ k ∣ x - y := (pb_pow_dvd_iff_nF_le _ _).2 (((coeff_iff _ _ _).1 h).trans (norm_p_pow_le_norm_p_pow (self_le_prime_pow k)))
theorem integerTilt_isUnit_iff_tiltNorm_eq_one (x : Fl p) : IsUnit x ↔ nF x = 1 := by
  rw [isUnit_iff_dvd_one, tilt_dvd_iff_nF_le, tiltNorm_one₃]
  exact ⟨fun h => le_antisymm (tiltNorm_le_one₃ _) h, fun h => h.ge⟩
theorem tilt_associated_iff_nF_eq (x y : Fl p) : Associated x y ↔ nF x = nF y := by
  rw [← dvd_dvd_iff_associated, tilt_dvd_iff_nF_le, tilt_dvd_iff_nF_le, le_antisymm_iff, and_comm]

theorem tilt_isAdicComplete_span_pb : IsAdicComplete (span {pb p}) (Fl p) where
  haus' x hx := by
    simp only [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      pb_pow_dvd_iff_nF_le] at hx
    exact (tiltNorm_eq_zero_iff x).1 (le_antisymm (le_of_le_max (fun n => (hx n).trans (le_max_right _ _))
      le_rfl) (tiltNorm_nonneg₄ _))
  prec' x hx := by
    simp only [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      pb_pow_dvd_iff_nF_le] at hx ⊢
    have h1 : p ≥ 1 := (Fact.out : p.Prime).pos
    let L : Fl p := ⟨fun k => PreTilt.coeff k (x (p ^ k)), fun k => by
      rw [PreTilt.coeff_pow_p]
      exact ((coeff_iff _ _ _).2 (hx (Nat.pow_le_pow_right h1 k.le_succ))).symm⟩
    refine ⟨L, fun n => (tiltNorm_sub_le_max_sub_sub _ (x (p ^ n)) _).trans (max_le (hx (self_le_prime_pow n)) ?_)⟩
    exact ((coeff_iff n (x (p ^ n)) L).1 rfl).trans (norm_p_pow_le_norm_p_pow (self_le_prime_pow n))

end
end PadicHodge
end
section

open Ideal Polynomial

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem untilt_rt_pow_pow_eq_untilt (n : ℕ) (x : Fl p) : (rt n x).untilt ^ p ^ n = x.untilt := by
  rw [← map_pow, tiltRoot_pow₂]
theorem prim_of {R : Type} [CommMonoid R] {z : R} {n : ℕ} (h1 : z ^ p ^ (n + 1) = 1) (h2 : z ^ p ^ n ≠ 1) :
    IsPrimitiveRoot z (p ^ (n + 1)) := by
  rw [← orderOf_eq_prime_pow h2 h1]; exact IsPrimitiveRoot.orderOf z
theorem untilt_epsilonRoot_pow_eq_one_and_ne_one : (ep p ^ p).untilt = 1 ∧ (ep p).untilt ≠ 1 := by
  refine Classical.epsilon_spec (p := fun e : Fl p => (e ^ p).untilt = 1 ∧ e.untilt ≠ 1) ?_
  haveI : NeZero ((p : ℕ) : ℂ_[p]) := ⟨p_ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have hp := (Fact.out : p.Prime)
  obtain ⟨x, hx⟩ := untilt_surj (p := p) ⟨z, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    have := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 this.le)⟩
  refine ⟨x, ?_, fun h => hz.ne_one hp.one_lt ?_⟩
  · rw [map_pow, hx]; exact Subtype.ext hz.pow_eq_one
  · simpa using congrArg Subtype.val (hx.symm.trans h)
theorem isPrimitiveRoot_untilt_rt {e : Fl p} (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) (n : ℕ) :
    IsPrimitiveRoot (rt n e).untilt (p ^ (n + 1)) :=
  prim_of (by rw [pow_succ, pow_mul, untilt_rt_pow_pow_eq_untilt, ← map_pow, h1]) (by rwa [untilt_rt_pow_pow_eq_untilt])
theorem isPrimitiveRoot_untilt_rt_ep_pow (n : ℕ) : IsPrimitiveRoot (rt n (ep p ^ p)).untilt (p ^ n) := by
  cases n with
  | zero => rw [tiltRoot_zero, untilt_epsilonRoot_pow_eq_one_and_ne_one.1]; simp
  | succ n => rw [map_pow, tiltRoot_succ_pow]; exact isPrimitiveRoot_untilt_rt untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2 n
theorem norm_prim {z : PadicComplexIntegers₃ p} {n : ℕ} (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    ‖(z : ℂ_[p]) - 1‖ ^ (p ^ n * (p - 1)) = ‖(p : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have hz' : IsPrimitiveRoot (z : ℂ_[p]) (p ^ (n + 1)) := hz.map_of_injective (f := (𝓞_ℂ_[p]).subtype)
    Subtype.val_injective
  have h := eval_one_cyclotomic_prime_pow (R := ℂ_[p]) (p := p) n
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz', eval_prod] at h
  rw [← h, norm_prod, ← Nat.totient_prime_pow_succ hp, ← hz'.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [mem_primitiveRoots (pow_pos hp.pos _)] at hw
  haveI : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨i, -, hi, rfl⟩ := (hz'.isPrimitiveRoot_iff).1 hw
  obtain ⟨u, hu⟩ := hz.associated_sub_one_pow_sub_one_of_coprime hi
  have h1 : ‖((u : PadicComplexIntegers₃ p) : ℂ_[p])‖ = 1 := by
    have a := nOC (u : PadicComplexIntegers₃ p)
    have b := nOC (u⁻¹ : (PadicComplexIntegers₃ p)ˣ).val
    have c : ‖((u : PadicComplexIntegers₃ p) : ℂ_[p])‖ * ‖(((u⁻¹ : (PadicComplexIntegers₃ p)ˣ) : PadicComplexIntegers₃ p) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul, ← MulMemClass.coe_mul, u.mul_inv]; simp
    nlinarith [norm_nonneg ((u : PadicComplexIntegers₃ p) : ℂ_[p])]
  have h2 := congrArg (fun x : PadicComplexIntegers₃ p => ‖(x : ℂ_[p])‖) hu
  simp only [MulMemClass.coe_mul, norm_mul, h1, mul_one] at h2
  simp only [eval_sub, eval_X, eval_C]
  rw [norm_sub_rev 1]
  simpa using h2
theorem tiltNorm_sub_one_pow_eq_norm_p (e : Fl p) (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) :
    nF (e - 1) ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  have h := norm_prim (isPrimitiveRoot_untilt_rt h1 h2 1)
  rw [← tiltNorm_tiltRoot_pow 1, ← pow_mul, ← h, map_sub, map_one]
  congr 1
  have h3 := untilt_sub (rt 1 e) 1
  have h4 : ‖(p : ℂ_[p])‖ < ‖((rt 1 e).untilt : ℂ_[p]) - 1‖ := by
    by_contra h5
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h5) (p ^ 1 * (p - 1))
    have h7 : 1 < p ^ 1 * (p - 1) := by
      have := hp.two_le
      rw [pow_one]; exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ (by omega))
    have := pow_lt_pow_right_of_lt_one₀ (norm_p_padicComplex_pos (p := p)) norm_p_lt h7
    rw [pow_one ‖(p : ℂ_[p])‖] at this
    linarith
  simp only [map_one, OneMemClass.coe_one] at h3
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h3.trans_lt h4).ne
  rw [sub_add_cancel, max_eq_right (h3.trans h4.le)] at this
  exact this
theorem pFlat_pow_dvd_sub_of_untilt_root_eq {k : ℕ} {x y : Fl p} (h : (rt k x).untilt = (rt k y).untilt) : pb p ^ k ∣ x - y :=
  pb_pow_dvd_sub_of_coeff_eq (by rw [← mk_untilt_tiltRoot₂, ← mk_untilt_tiltRoot₂, h])
theorem exists_padicInt_untilt_rt_eq_ep_pow (e : Fl p) (he : e.untilt = 1) : ∃ a : ℤ_[p], ∀ k : ℕ,
    (rt k e).untilt = (rt k ((ep p ^ p) ^ (PadicInt.toZModPow k a).val)).untilt := by
  have hp := (Fact.out : p.Prime)
  have h : ∀ k, ∃ i : ℕ, (rt k (ep p ^ p)).untilt ^ i = (rt k e).untilt := fun k => by
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_untilt_rt_ep_pow (p := p) k).eq_pow_of_pow_eq_one
      (show (rt k e).untilt ^ p ^ k = 1 by rw [untilt_rt_pow_pow_eq_untilt, he])
    exact ⟨i, hi⟩
  choose f hf using h
  have m : ∀ k a b, (rt k (ep p ^ p)).untilt ^ a = (rt k (ep p ^ p)).untilt ^ b ↔ a ≡ b [MOD p ^ k] :=
    fun k a b => by
      have h0 := isPrimitiveRoot_untilt_rt_ep_pow (p := p) k
      rw [h0.eq_orderOf]
      exact (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.pos k, h0.pow_eq_one⟩).pow_eq_pow_iff_modEq
  have hd : ∀ i, (p : ℤ) ^ i ∣ (f (i + 1) : ℤ) - f i := fun i => by
    have : f i ≡ f (i + 1) [MOD p ^ i] := by
      rw [← m, hf, ← tiltRoot_succ_pow i e, ← tiltRoot_succ_pow i (ep p ^ p), map_pow, map_pow _ (rt (i + 1) _), ← hf,
        ← pow_mul, ← pow_mul, mul_comm]
    exact_mod_cast this.dvd
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => (f i : ℤ)) p hd),
    fun k => ?_⟩
  · rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => (f i : ℤ)) p hd k, map_pow, map_pow, ← hf, m]
    simp only [Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_modEq _ _).symm
theorem exists_padicInt_pFlat_pow_dvd_sub_epsilon_pow (e : Fl p) (he : e.untilt = 1) : ∃ a : ℤ_[p], ∀ k : ℕ,
    pb p ^ k ∣ e - (ep p ^ p) ^ (PadicInt.toZModPow k a).val :=
  (exists_padicInt_untilt_rt_eq_ep_pow e he).imp fun _ h k => pFlat_pow_dvd_sub_of_untilt_root_eq (h k)
theorem exists_padicAlgClosure_coe_eq_of_isIntegral {a : ℂ_[p]} (h : IsIntegral (Qp p) a) : ∃ b : Qp p, (b : ℂ_[p]) = a := by
  obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one _ a
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))
  exact ⟨b, hb⟩
theorem coe_inj {a b : Qp p} (h : (a : ℂ_[p]) = b) : a = b := (algebraMap (Qp p) ℂ_[p]).injective h
theorem untilt_rt_galois_ep_pow_eq_cyclotomicCharacter (g : Γ p) (k : ℕ) : (rt k (σF g (ep p ^ p))).untilt = (rt k ((ep p ^ p) ^
    (PadicInt.toZModPow k (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val)).untilt := by
  have hp := (Fact.out : p.Prime)
  have h0 := (isPrimitiveRoot_untilt_rt_ep_pow (p := p) k).pow_eq_one
  have h1 : rt k (σF g (ep p ^ p)) = σF g (rt k (ep p ^ p)) := by
    conv_lhs => rw [← tiltRoot_pow₂ k (ep p ^ p), map_pow, tiltRoot_apply_pow]
  rw [h1, untilt_σF, map_pow (rt k) (ep p ^ p), map_pow PreTilt.untilt (rt k (ep p ^ p))]
  generalize (rt k (ep p ^ p)).untilt = z at h0
  have h2 : (z : ℂ_[p]) ^ p ^ k = 1 := by exact_mod_cast congrArg Subtype.val h0
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (IsIntegral.of_pow (pow_pos hp.pos k) (by rw [h2]; exact isIntegral_one))
  have h3 : b ^ p ^ k = 1 := coe_inj (by
    rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, hb, h2]; rfl)
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : Qp p) := fun i => ⟨by exact_mod_cast pow_ne_zero _ hp.ne_zero⟩
  have h4 := cyclotomicCharacter.spec p g.toRingEquiv b h3
  refine Subtype.ext ?_
  change σC g z = _
  rw [SubmonoidClass.coe_pow, ← hb, σC_coe, show g b = _ from h4, PadicComplex.coe_eq, map_pow]
  rfl

theorem pFlat_pow_dvd_galois_epsilon_sub_pow_cyclotomic (g : Γ p) (k : ℕ) : pb p ^ k ∣ σF g (ep p ^ p) - (ep p ^ p) ^
    (PadicInt.toZModPow k (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val := pFlat_pow_dvd_sub_of_untilt_root_eq (untilt_rt_galois_ep_pow_eq_cyclotomicCharacter g k)
theorem ex_small_root (Q : (PadicComplexIntegers₃ p)[X]) (hQ : Q.Monic) (hd : 0 < Q.natDegree) :
    ∃ a : PadicComplexIntegers₃ p, Q.eval a = 0 ∧ ‖(a : ℂ_[p])‖ ^ Q.natDegree ≤ ‖((Q.eval 0 : PadicComplexIntegers₃ p) : ℂ_[p])‖ := by
  classical
  set Q' := Q.map (𝓞_ℂ_[p]).subtype
  have hm : Q'.Monic := hQ.map _
  have hn : Q'.natDegree = Q.natDegree := hQ.natDegree_map _
  have hs := IsAlgClosed.splits Q'
  have hc : Q'.roots.card = Q.natDegree := by rw [← hn, hs.natDegree_eq_card_roots]
  obtain ⟨a, ha, hmin⟩ := Q'.roots.toFinset.exists_min_image (fun x => ‖x‖)
    (Multiset.toFinset_nonempty.2 (Multiset.card_pos.1 (hc ▸ hd)))
  have h0 : ‖a‖ ^ Q.natDegree ≤ ‖((Q.eval 0 : PadicComplexIntegers₃ p) : ℂ_[p])‖ := by
    have e : ((Q.eval 0 : PadicComplexIntegers₃ p) : ℂ_[p]) = Q'.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]; rfl
    rw [e, hs.eval_eq_prod_roots_of_monic hm, ← hc]
    have : ∀ s : Multiset ℂ_[p], (∀ x ∈ s, ‖a‖ ≤ ‖x‖) → ‖a‖ ^ s.card ≤ ‖(s.map (0 - ·)).prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b s ih =>
        intro h
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, zero_sub, norm_neg,
          pow_succ']
        exact mul_le_mul (h b (by simp)) (ih fun x hx => h x (by simp [hx])) (by positivity)
          (norm_nonneg _)
    exact this _ fun x hx => hmin x (Multiset.mem_toFinset.2 hx)
  refine ⟨⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ?_⟩, Subtype.ext ?_, h0⟩
  · exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 (h0.trans (nOC _))
  · have := (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 ha)
    rw [IsRoot, eval_map] at this
    exact (eval₂_at_apply (𝓞_ℂ_[p]).subtype ⟨a, _⟩).symm.trans (by rw [← eval_map] ; simpa [eval_map] using this)
theorem approx_root (Q : (Fl p)[X]) (hQ : Q.Monic) (hd : 0 < Q.natDegree) (n : ℕ) :
    ∃ y, nF y ^ Q.natDegree ≤ max (nF (Q.eval 0)) (‖(p : ℂ_[p])‖ ^ n) ∧
      nF (Q.eval y) ≤ ‖(p : ℂ_[p])‖ ^ n := by
  obtain ⟨Q', h1, h2, h3⟩ := lifts_and_natDegree_eq_and_monic
    (f := Ideal.Quotient.mk (span {(p : PadicComplexIntegers₃ p)})) (p := Q.map (PreTilt.coeff n))
    (mem_lifts _ |>.2 (map_surjective _ Ideal.Quotient.mk_surjective _)) (hQ.map _)
  rw [hQ.natDegree_map] at h2
  obtain ⟨a, ha, hb⟩ := ex_small_root Q' h3 (h2 ▸ hd)
  obtain ⟨y, rfl⟩ := untilt_surj a
  have key : ∀ z : Fl p, PreTilt.coeff n (Q.eval (z ^ p ^ n)) =
      Ideal.Quotient.mk _ (Q'.eval z.untilt) := fun z => by
    rw [← eval₂_at_apply, ← eval₂_at_apply, ← eval_map, ← eval_map, h1, ← mk_untilt_tiltRoot₂, tiltRoot_apply_pow]
  refine ⟨y ^ p ^ n, ?_, ?_⟩
  · have h4 := key 0
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), untilt_zero, ← mk_untilt_tiltRoot₂, mk_eq_iff] at h4
    have h5 := IsUltrametricDist.norm_add_le_max ((rt n (Q.eval 0)).untilt : ℂ_[p])
      (-(((rt n (Q.eval 0)).untilt : ℂ_[p]) - (Q'.eval 0 : PadicComplexIntegers₃ p)))
    rw [norm_neg, neg_sub, add_sub_cancel] at h5
    have h6 := hb.trans (h5.trans (max_le_max le_rfl h4))
    rw [tiltNorm_pow₃, ← pow_mul, mul_comm, pow_mul, ← tiltNorm_tiltRoot_pow n (Q.eval 0), ← h2]
    rcases le_max_iff.1 h6 with h | h
    · exact (pow_le_pow_left₀ (pow_nonneg (tiltNorm_nonneg₄ _) _) h _).trans (le_max_left _ _)
    · exact ((pow_le_pow_left₀ (pow_nonneg (tiltNorm_nonneg₄ _) _) h _).trans
        (norm_p_pow_le_norm_p_pow (self_le_prime_pow n))).trans (le_max_right _ _)
  · have h4 := key y
    rw [ha, map_zero, ← map_zero (PreTilt.coeff n), coeff_iff, sub_zero] at h4
    exact h4.trans (norm_p_pow_le_norm_p_pow (self_le_prime_pow n))
theorem tilt_exists_isRoot_of_monic (P : (Fl p)[X]) (hP : P.Monic) (hd : 0 < P.natDegree) : ∃ x, P.IsRoot x := by
  have step : ∀ (k : ℕ) (x : Fl p), ∃ y, nF (P.eval x) ≤ ‖(p : ℂ_[p])‖ ^ (k * P.natDegree) →
      pb p ^ k ∣ x - y ∧ nF (P.eval y) ≤ ‖(p : ℂ_[p])‖ ^ ((k + 1) * P.natDegree) := fun k x => by
    obtain ⟨y, h1, h2⟩ := approx_root (taylor x P) (by simpa [Monic] using hP) (by simpa using hd)
      ((k + 1) * P.natDegree)
    rw [taylor_eval, add_comm] at h1 h2
    refine ⟨x + y, fun h => ⟨?_, h2⟩⟩
    rw [pb_pow_dvd_iff_nF_le, sub_add_cancel_left, tiltNorm_neg, ← pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (by positivity) hd.ne',
      ← pow_mul]
    rw [natDegree_taylor, add_zero] at h1
    exact h1.trans (max_le h (norm_p_pow_le_norm_p_pow (by nlinarith)))
  choose F hF using step
  let x : ℕ → Fl p := fun k => Nat.rec 0 F k
  have hx : ∀ k, nF (P.eval (x k)) ≤ ‖(p : ℂ_[p])‖ ^ (k * P.natDegree) := fun k => by
    induction k with
    | zero => simpa using tiltNorm_le_one₃ _
    | succ k ih => exact (hF k _ ih).2
  haveI := tilt_isAdicComplete_span_pb (p := p)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := span {pb p}) x (fun {m n} h =>
    SModEq.of_toAddSubgroup_le le_rfl (by
      induction h with
      | refl => exact SModEq.rfl
      | step h ih =>
        refine ih.trans ?_
        rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
        exact (pow_dvd_pow _ h).trans (hF _ _ (hx _)).1))
  refine ⟨L, IsHausdorff.haus' (I := span {pb p}) _ fun n => ?_⟩
  have := hL n
  simp only [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
    sub_zero] at this ⊢
  have h2 := this.trans (sub_dvd_eval_sub (x n) L P)
  have h3 := (pb_pow_dvd_iff_nF_le n _).2 ((hx n).trans (norm_p_pow_le_norm_p_pow (Nat.le_mul_of_pos_right _ hd)))
  simpa using dvd_sub h3 h2

end
end PadicHodge
end
section

open Ideal Polynomial

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem near_root : ∀ (d : ℕ) (P : (Fl p)[X]) (x : Fl p), P.natDegree = d → P.Monic →
    nF (P.eval x) < 1 → ∃ r, P.IsRoot r ∧ nF (x - r) < 1 := by
  intro d
  induction d with
  | zero =>
    intro P x hd hP h
    rw [hP.natDegree_eq_zero.1 hd, eval_one, tiltNorm_one₃] at h
    exact absurd h (lt_irrefl _)
  | succ d ih =>
    intro P x hd hP h
    obtain ⟨r, hr⟩ := tilt_exists_isRoot_of_monic P hP (by omega)
    by_cases h1 : nF (x - r) < 1
    · exact ⟨r, hr, h1⟩
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hr
    have hQ : Q.Monic := (monic_X_sub_C r).of_mul_monic_left hP
    rw [(monic_X_sub_C r).natDegree_mul hQ, natDegree_X_sub_C] at hd
    rw [eval_mul, tiltNorm_mul₂, eval_sub, eval_X, eval_C, le_antisymm (tiltNorm_le_one₃ _) (not_lt.1 h1), one_mul] at h
    obtain ⟨s, hs, h2⟩ := ih Q x (by omega) hQ h
    exact ⟨s, by rw [IsRoot, eval_mul, hs.eq_zero, mul_zero], h2⟩
theorem exists_padicAlgClosure_norm_sub_lt (a : ℂ_[p]) {ε : ℝ} (h : 0 < ε) : ∃ b : Qp p, ‖a - b‖ < ε := by
  obtain ⟨b, hb⟩ := (UniformSpace.Completion.denseRange_coe (α := Qp p)).exists_dist_lt a h
  exact ⟨b, by rwa [dist_eq_norm] at hb⟩
theorem pigeon (a : Qp p) (ha : ‖a‖ ≤ 1) : ∃ m n, m < n ∧ ‖a ^ p ^ m - a ^ p ^ n‖ < 1 := by
  let K := IntermediateField.adjoin ℚ_[p] {a}
  haveI : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  haveI : FiniteDimensional ℚ_[p] K.toSubmodule := this
  haveI := FiniteDimensional.proper ℚ_[p] K.toSubmodule
  let u : ℕ → K.toSubmodule := fun n =>
    ⟨a ^ p ^ n, pow_mem (IntermediateField.mem_adjoin_simple_self _ a) _⟩
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := 0) (r := 1))
    (x := u) fun n => by
      rw [mem_closedBall_zero_iff]
      change ‖a ^ p ^ n‖ ≤ 1
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq 1 one_pos
  have := hN N le_rfl (N + 1) N.le_succ
  rw [dist_eq_norm] at this
  exact ⟨φ N, φ (N + 1), hφ N.lt_succ_self, this⟩
def IsFrobeniusPeriodic (x : Fl p) : Prop := ∃ n, 0 < n ∧ x ^ p ^ n = x
theorem pow_fix {x : Fl p} {n : ℕ} (h : x ^ p ^ n = x) (m : ℕ) : x ^ p ^ (n * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, h]
theorem IsFrobeniusPeriodic.two {x y : Fl p} (hx : IsFrobeniusPeriodic x) (hy : IsFrobeniusPeriodic y) : ∃ n, 0 < n ∧ x ^ p ^ n = x ∧ y ^ p ^ n = y := by
  obtain ⟨n, hn, h⟩ := hx
  obtain ⟨m, hm, h'⟩ := hy
  exact ⟨n * m, mul_pos hn hm, pow_fix h m, by rw [mul_comm]; exact pow_fix h' n⟩
theorem IsFrobeniusPeriodic.add {x y : Fl p} (hx : IsFrobeniusPeriodic x) (hy : IsFrobeniusPeriodic y) : IsFrobeniusPeriodic (x + y) := by
  obtain ⟨n, hn, h, h'⟩ := hx.two hy
  exact ⟨n, hn, by rw [add_pow_char_pow, h, h']⟩
theorem IsFrobeniusPeriodic.mul {x y : Fl p} (hx : IsFrobeniusPeriodic x) (hy : IsFrobeniusPeriodic y) : IsFrobeniusPeriodic (x * y) := by
  obtain ⟨n, hn, h, h'⟩ := hx.two hy
  exact ⟨n, hn, by rw [mul_pow, h, h']⟩
theorem IsFrobeniusPeriodic.eq {x y : Fl p} (hx : IsFrobeniusPeriodic x) (hy : IsFrobeniusPeriodic y) (h : nF (x - y) < 1) : x = y := by
  obtain ⟨n, hn, h1, h2⟩ := hx.two hy
  have h3 : nF (x - y) ^ p ^ n = nF (x - y) := by rw [← tiltNorm_pow₃, sub_pow_char_pow, h1, h2]
  by_contra h4
  have := pow_lt_pow_right_of_lt_one₀ (tiltNorm_pos (sub_ne_zero.2 h4)) h
    (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt)
  rw [h3, pow_one] at this
  exact lt_irrefl _ this
theorem exists_residue_rep_tiltNorm_sub_lt_one (x : Fl p) : ∃ r, IsFrobeniusPeriodic r ∧ nF (x - r) < 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha⟩ := exists_padicAlgClosure_norm_sub_lt (x.untilt : ℂ_[p]) one_pos
  have h1 : ‖(a : ℂ_[p])‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x.untilt : ℂ_[p]) (-((x.untilt : ℂ_[p]) - a))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact this.trans (max_le (nOC _) ha.le)
  obtain ⟨y, hy⟩ := untilt_surj (p := p) ⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 h1⟩
  have h2 : nF (x - y) < 1 := by rw [tiltNorm_sub_lt_one_iff_untilt, hy]; exact ha
  obtain ⟨m, n, hmn, h3⟩ := pigeon a (by simpa using h1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have h4 : nF (y ^ p ^ m - y ^ p ^ (m + k + 1)) < 1 := by
    rw [tiltNorm_sub_lt_one_iff_untilt, map_pow, map_pow, hy]
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_pow] at h3
    exact h3
  rw [add_assoc, add_comm m, pow_add, pow_mul, ← sub_pow_char_pow, tiltNorm_pow₃,
    pow_lt_one_iff_of_nonneg (tiltNorm_nonneg₄ _) (pow_ne_zero _ hp.ne_zero)] at h4
  have h5 : 1 < p ^ (k + 1) := Nat.one_lt_pow k.succ_ne_zero hp.one_lt
  obtain ⟨r, hr, h6⟩ := near_root _ (X ^ p ^ (k + 1) - X) y rfl
    ((monic_X_pow _).sub_of_left (by rw [degree_X_pow, degree_X]; exact_mod_cast h5))
    (by rw [tiltNorm_sub_comm] at h4; simpa using h4)
  refine ⟨r, ⟨k + 1, k.succ_pos, by simpa [sub_eq_zero] using hr⟩, ?_⟩
  exact (tiltNorm_sub_le_max_sub_sub _ y _).trans_lt (max_lt h2 h6)
theorem pi0_spec : IsResidueProjection (pi0 p) := by
  refine Classical.epsilon_spec (p := IsResidueProjection) ?_
  choose f h1 h2 using exists_residue_rep_tiltNorm_sub_lt_one (p := p)
  have u : ∀ x r, IsFrobeniusPeriodic r → nF (x - r) < 1 → f x = r := fun x r a b => (h1 x).eq a
    ((tiltNorm_sub_le_max_sub_sub _ x _).trans_lt (max_lt (by rw [tiltNorm_sub_comm]; exact h2 x) b))
  refine ⟨⟨⟨⟨f, u _ _ ⟨1, one_pos, by simp⟩ (by simp [tiltNorm_zero])⟩, fun x y => u _ _ ((h1 x).mul (h1 y)) ?_⟩,
    u _ _ ⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩ (by simp [tiltNorm_zero]),
    fun x y => u _ _ ((h1 x).add (h1 y)) ?_⟩, fun x => ⟨h2 x, h1 x⟩⟩
  · refine (tiltNorm_sub_le_max_sub_sub _ (x * f y) _).trans_lt (max_lt ?_ ?_)
    · rw [← mul_sub, tiltNorm_mul₂]
      exact mul_lt_one_of_nonneg_of_lt_one_right (tiltNorm_le_one₃ _) (tiltNorm_nonneg₄ _) (h2 y)
    · rw [← sub_mul, tiltNorm_mul₂]
      exact mul_lt_one_of_nonneg_of_lt_one_left (tiltNorm_nonneg₄ _) (h2 x) (tiltNorm_le_one₃ _)
  · rw [add_sub_add_comm]
    exact (tiltNorm_add_le_max _ _).trans_lt (max_lt (h2 x) (h2 y))
theorem pi0_eq {x r : Fl p} (a : IsFrobeniusPeriodic r) (b : nF (x - r) < 1) : pi0 p x = r :=
  IsFrobeniusPeriodic.eq (pi0_spec x).2 a ((tiltNorm_sub_le_max_sub_sub _ x _).trans_lt (max_lt (by rw [tiltNorm_sub_comm]; exact (pi0_spec x).1) b))
theorem IsFrobeniusPeriodic.σ {x : Fl p} (h : IsFrobeniusPeriodic x) (g : Γ p) : IsFrobeniusPeriodic (σF g x) := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, by rw [← map_pow, h]⟩
theorem C_cont (a : ℂ_[p]) {ε : ℝ} (h : 0 < ε) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, ‖σC g a - a‖ < ε := by
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_norm_sub_lt a h
  refine ⟨MulAction.stabilizer _ b, stabilizer_isOpen_of_isIntegral b, fun g hg => ?_⟩
  have e : σC g a - a = σC g (a - b) + -(a - b) := by
    rw [map_sub, σC_coe, show g b = b from hg]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [norm_σC, norm_neg, max_self]; exact hb)
theorem rt_galois_comm (g : Γ p) (k : ℕ) (x : Fl p) : rt k (σF g x) = σF g (rt k x) := by
  conv_lhs => rw [← tiltRoot_pow₂ k x, map_pow, tiltRoot_apply_pow]
theorem exists_isOpen_pFlat_pow_dvd_galois_sub (x : Fl p) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, pb p ^ k ∣ σF g x - x := by
  obtain ⟨U, hU, h⟩ := C_cont ((rt k x).untilt : ℂ_[p]) (norm_p_padicComplex_pos (p := p))
  refine ⟨U, hU, fun g hg => pb_pow_dvd_sub_of_coeff_eq ?_⟩
  rw [← mk_untilt_tiltRoot₂, ← mk_untilt_tiltRoot₂, mk_eq_iff, rt_galois_comm, untilt_σF]
  exact (h g hg).le

theorem fl1 : T.TiltProperties p where
  mul := tiltNorm_mul₂
  add := tiltNorm_add_le_max
  neg := tiltNorm_neg
  zero := tiltNorm_eq_zero_iff
  dvd := tilt_dvd_iff_nF_le
  coeff := coeff0_iff
  surj := untilt_surj
  pb := untilt_pb_eq_p
  kum := galois_pb_eq_kum_mul_and_untilt_kum
  ep := untilt_epsilonRoot_pow_eq_one_and_ne_one
  epsilonValuation := tiltNorm_sub_one_pow_eq_norm_p
  existsEpsilonPow := exists_padicInt_pFlat_pow_dvd_sub_epsilon_pow
  epsilonGaloisAction := pFlat_pow_dvd_galois_epsilon_sub_pow_cyclotomic
  complete := tilt_isAdicComplete_span_pb
  root := tilt_exists_isRoot_of_monic
  pi0 := pi0_spec
  pi0_fix x n hn h := by
    refine ⟨pi0_eq ⟨n, hn, h⟩ (by simp [tiltNorm_zero]), ?_⟩
    obtain ⟨U, hU, h'⟩ := exists_isOpen_pFlat_pow_dvd_galois_sub x 1
    refine ⟨U, hU, fun g hg => (IsFrobeniusPeriodic.σ ⟨n, hn, h⟩ g).eq ⟨n, hn, h⟩ ?_⟩
    exact ((pb_pow_dvd_iff_nF_le _ _).1 (h' g hg)).trans_lt (by simpa using norm_p_lt)
  pi0_σ g x := pi0_eq (IsFrobeniusPeriodic.σ (pi0_spec x).2 g) (by rw [← map_sub, tiltNorm_galois₃]; exact (pi0_spec x).1)
  cont := exists_isOpen_pFlat_pow_dvd_galois_sub

end
end PadicHodge
end
section

open Ideal

namespace PadicHodge
noncomputable section

theorem prec_seq {R : Type} [CommRing R] (I : Ideal R) [IsPrecomplete I R] (x : ℕ → R)
    (h : ∀ n, x (n + 1) - x n ∈ I ^ n) : ∃ L, ∀ n, L - x n ∈ I ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) x (fun {m n} e => by
    induction e with
    | refl => exact SModEq.rfl
    | step e ih =>
      refine ih.trans (SModEq.symm ?_)
      rw [SModEq.sub_mem, smul_eq_mul, mul_top]
      exact pow_le_pow_right e (h _))
  refine ⟨L, fun n => ?_⟩
  have := (hL n).symm
  rwa [SModEq.sub_mem, smul_eq_mul, mul_top] at this
theorem haus_eq {R : Type} [CommRing R] (I : Ideal R) [IsHausdorff I R] {x : R}
    (h : ∀ n, x ∈ I ^ n) : x = 0 :=
  IsHausdorff.haus' (I := I) x fun n => by simpa [SModEq.zero] using h n
theorem prec_dvd {R : Type} [CommRing R] (π : R) [IsPrecomplete (span {π}) R] (x : ℕ → R)
    (h : ∀ n, π ^ n ∣ x (n + 1) - x n) : ∃ L, ∀ n, π ^ n ∣ L - x n := by
  simpa [span_singleton_pow, mem_span_singleton] using prec_seq (span {π}) x
    (by simpa [span_singleton_pow, mem_span_singleton] using h)
theorem haus_dvd {R : Type} [CommRing R] (π : R) [IsHausdorff (span {π}) R] {x : R}
    (h : ∀ n, π ^ n ∣ x) : x = 0 :=
  haus_eq (span {π}) (by simpa [span_singleton_pow, mem_span_singleton] using h)
theorem complete_of {R : Type} [CommRing R] (I : Ideal R) (h1 : ∀ x : R, (∀ n, x ∈ I ^ n) → x = 0)
    (h2 : ∀ x : ℕ → R, (∀ m n, m ≤ n → x m - x n ∈ I ^ m) → ∃ L, ∀ n, x n - L ∈ I ^ n) :
    IsAdicComplete I R where
  haus' x hx := h1 x (by simpa [SModEq.zero] using hx)
  prec' x hx := by
    simp only [SModEq.sub_mem, smul_eq_mul, mul_top] at hx ⊢
    exact h2 x fun m n h => hx h
theorem solve_iter {R : Type} [CommRing R] (π : R) [IsAdicComplete (span {π}) R] (T : R →+ R)
    (hT' : ∀ x, T (π * x) = π * T x)
    (S : R → Prop) (h : ∀ a, S a → ∃ b a', S a' ∧ a = T b + π * a') (a : R) (ha : S a) :
    ∃ b, a = T b := by
  choose! B A h1 h2 using h
  have hT2 : ∀ n x, T (π ^ n * x) = π ^ n * T x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hT', ih, mul_assoc]
  have hS : ∀ n, S (A^[n] a) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  have e : ∀ n, a = T (∑ i ∈ Finset.range n, π ^ i * B (A^[i] a)) + π ^ n * A^[n] a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, hT2, Function.iterate_succ_apply']
      linear_combination ih + π ^ n * h2 _ (hS n)
  obtain ⟨L, hL⟩ := prec_dvd π (fun n => ∑ i ∈ Finset.range n, π ^ i * B (A^[i] a))
    fun n => by rw [Finset.sum_range_succ, add_sub_cancel_left]; exact dvd_mul_right _ _
  refine ⟨L, sub_eq_zero.1 (haus_dvd π fun n => ?_)⟩
  obtain ⟨c, hc⟩ := hL n
  refine ⟨A^[n] a - T c, ?_⟩
  rw [show L = _ + π ^ n * c from (sub_eq_iff_eq_add'.1 hc), map_add, hT2]
  linear_combination e n
theorem dvd_of_iter {R : Type} [CommRing R] (π x : R) [IsAdicComplete (span {π}) R]
    (S : R → Prop) (h : ∀ a, S a → ∃ b a', S a' ∧ a = x * b + π * a') (a : R) (ha : S a) : x ∣ a :=
  solve_iter π (AddMonoidHom.mulLeft x) (fun y => by
    simp [mul_left_comm]) S h a ha
theorem unit_one_add {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R] {x : R} (h : x ∈ I) :
    IsUnit (1 + x) := by
  have := mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I h) 1
  rwa [mul_one, add_comm] at this

variable {p : ℕ} [Fact p.Prime]
theorem padicInt_ringHom_ext_of_separated {R : Type} [CommRing R] (hR : ∀ x : R, (∀ n, (p : R) ^ n ∣ x) → x = 0)
    (f g : ℤ_[p] →+* R) : f = g := by
  ext a
  refine sub_eq_zero.1 (hR _ fun n => ?_)
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (PadicInt.appr_spec n a)
  refine ⟨f c - g c, ?_⟩
  rw [sub_eq_iff_eq_add'.1 hc]
  simp; ring
abbrev c0 : Ainf p →+* Fl p := WittVector.constantCoeff
theorem coeffZero_teichmuller (x : Fl p) : c0 (tm x) = x := WittVector.teichmuller_coeff_zero p x
theorem tiltTeichmuller_mul (x y : Fl p) : tm (x * y) = tm x * tm y := map_mul _ _ _
theorem tiltTeichmuller_pow (x : Fl p) (n : ℕ) : tm (x ^ n) = tm x ^ n := map_pow _ _ _
theorem tiltTeichmuller_one : tm (1 : Fl p) = 1 := map_one _
theorem c0_p : c0 (p : Ainf p) = 0 := by simp
theorem p_dvd_iff (a : Ainf p) : (p : Ainf p) ∣ a ↔ c0 a = 0 := by
  rw [← mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]; rfl
theorem split_p (a : Ainf p) : ∃ b, a = tm (c0 a) + p * b := by
  obtain ⟨b, hb⟩ := (p_dvd_iff (a - tm (c0 a))).2 (by rw [map_sub, coeffZero_teichmuller, sub_self])
  exact ⟨b, by linear_combination hb⟩
theorem p_ne_A : (p : Ainf p) ≠ 0 := WittVector.p_nonzero p _
theorem p_ne_O : (p : PadicComplexIntegers₃ p) ≠ 0 := fun h => p_ne_zero (by simpa using congrArg Subtype.val h)
theorem theta_teichmuller_eq_untilt₂ (x : Fl p) : θ p (tm x) = x.untilt := WittVector.fontaineTheta_teichmuller x
theorem θ_xi : θ p (xi p) = 0 := by rw [xi, map_sub, theta_teichmuller_eq_untilt₂, untilt_pb_eq_p, map_natCast, sub_self]
theorem c0_xi : c0 (xi p) = - pb p := by rw [xi, map_sub, c0_p, coeffZero_teichmuller, zero_sub]
theorem step_div {x a : Ainf p} (h : c0 x ∣ c0 a) : ∃ b a', a = x * b + p * a' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a', h⟩ := (p_dvd_iff (a - x * tm c)).2 (by rw [map_sub, map_mul, coeffZero_teichmuller, hc, sub_self])
  exact ⟨tm c, a', by linear_combination h⟩
theorem xi_dvd (a : Ainf p) : xi p ∣ a ↔ θ p a = 0 := by
  refine ⟨by rintro ⟨c, rfl⟩; rw [map_mul, θ_xi, zero_mul], 
    dvd_of_iter (p : Ainf p) _ (fun a => θ p a = 0) (fun a ha => ?_) a⟩
  have h1 := WittVector.mk_fontaineTheta a
  rw [ha, map_zero, ← map_zero (PreTilt.coeff 0), eq_comm, coeff0_iff, sub_zero, ← tiltNorm_pFlat₄, ← tilt_dvd_iff_nF_le] at h1
  obtain ⟨b, a', e⟩ := step_div (x := xi p) (a := a) (by rw [c0_xi]; exact h1.neg_left)
  refine ⟨b, a', ?_, e⟩
  rw [e, map_add, map_mul, map_mul, θ_xi, zero_mul, zero_add, map_natCast] at ha
  exact (mul_eq_zero.1 ha).resolve_left p_ne_O
theorem ker_θ : RingHom.ker (θ p) = span {xi p} := by
  ext a; rw [RingHom.mem_ker, mem_span_singleton, xi_dvd]
theorem A_unit (a : Ainf p) : IsUnit a ↔ IsUnit (c0 a) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  obtain ⟨b, a', e⟩ := step_div (x := a) (a := 1) h.dvd
  have := unit_one_add (span {(p : Ainf p)}) (mem_span_singleton.2 (dvd_mul_right _ (-a')))
  rw [show 1 + p * -a' = a * b by linear_combination e] at this
  exact isUnit_of_mul_isUnit_left this
theorem assoc_of_dvd {a b : Ainf p} (h : a ∣ b) (h0 : c0 a ≠ 0) (h' : nF (c0 b) = nF (c0 a)) :
    Associated a b := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, tiltNorm_mul₂] at h'
  have : IsUnit c := (A_unit c).2 ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2
    (mul_left_cancel₀ (tiltNorm_pos h0).ne' (by rw [h', mul_one])))
  exact associated_mul_unit_right _ _ this
theorem xi_gen (a : Ainf p) (h : θ p a = 0) (h' : nF (c0 a) = ‖(p : ℂ_[p])‖) : Associated a (xi p) :=
  (assoc_of_dvd ((xi_dvd a).2 h) (by rw [c0_xi, neg_ne_zero]; exact pFlat_ne_zero₇)
    (by rw [h', c0_xi, tiltNorm_neg, tiltNorm_pFlat₄])).symm
theorem J0_xi : J0 p = span {(p : Ainf p)} ⊔ span {xi p} := by rw [J0, ker_θ]
theorem p_mem_J : (p : Ainf p) ∈ J0 p := mem_sup_left (mem_span_singleton_self _)
theorem xi_mem_J : xi p ∈ J0 p := mem_sup_right θ_xi
theorem tm_pb_mem_J0 : tm (pb p) ∈ J0 p := by simpa [xi] using sub_mem (p_mem_J (p := p)) xi_mem_J
theorem J0_eq : J0 p = span {(p : Ainf p), tm (pb p)} := by
  refine le_antisymm ?_ (span_le.2 (by rintro _ (rfl | rfl); exacts [p_mem_J, tm_pb_mem_J0]))
  rw [J0_xi]
  exact sup_le (span_mono (by simp)) ((span_singleton_le_iff_mem _).2
    (sub_mem (subset_span (by simp)) (subset_span (by simp))))
theorem ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat : J0 p = span {(p : Ainf p)} ⊔ span {tm (pb p)} := by rw [J0_eq, span_insert]
theorem J0_fg : (J0 p).FG := by
  classical
  exact ⟨{(p : Ainf p), tm (pb p)}, by rw [J0_eq]; simp⟩
theorem mem_J (a : Ainf p) : a ∈ J0 p ↔ pb p ∣ c0 a := by
  rw [J0_eq, mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    rw [map_add, map_mul, map_mul, c0_p, coeffZero_teichmuller, mul_zero, zero_add]; exact dvd_mul_left _ _
  · intro h
    obtain ⟨b, a', e⟩ := step_div (x := tm (pb p)) (a := a) (by rwa [coeffZero_teichmuller])
    exact ⟨a', b, by linear_combination -e⟩
theorem sup_pow_mem {R : Type} [CommRing R] {a b x : R} {k m : ℕ}
    (h : x ∈ (span {a} ⊔ span {b}) ^ (k + m)) : ∃ y z, x = a ^ k * y + b ^ m * z := by
  have := sup_pow_add_le_pow_sup_pow h
  rw [span_singleton_pow, span_singleton_pow, ← span_insert, mem_span_pair] at this
  obtain ⟨y, z, e⟩ := this
  exact ⟨y, z, by linear_combination -e⟩
theorem exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow {x : Ainf p} {k m : ℕ} (h : x ∈ J0 p ^ (k + m)) :
    ∃ y z, x = p ^ k * y + tm (pb p) ^ m * z := sup_pow_mem (ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat (p := p) ▸ h)
theorem J_pow_xi {x : Ainf p} {k m : ℕ} (h : x ∈ J0 p ^ (k + m)) :
    ∃ y z, x = p ^ k * y + xi p ^ m * z := sup_pow_mem (J0_xi (p := p) ▸ h)
theorem A_reg (a b : Ainf p) (h0 : c0 a ≠ 0) (h : a ∣ p * b) : a ∣ b := by
  obtain ⟨c, hc⟩ := h
  have h1 := congrArg c0 hc
  rw [map_mul, map_mul, c0_p, zero_mul, eq_comm, mul_eq_zero] at h1
  obtain ⟨d, rfl⟩ := (p_dvd_iff c).2 (h1.resolve_left h0)
  exact ⟨d, mul_left_cancel₀ p_ne_A (by rw [hc]; ring)⟩
theorem exists_dvd_pFlat_pow₂ {x : Fl p} (h : x ≠ 0) : ∃ N, x ∣ pb p ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos h) (norm_p_lt (p := p))
  exact ⟨N, by rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pFlat₄]; exact hN.le⟩
theorem exists_pb_dvd_pow_of_nF_lt_one {x : Fl p} (h : nF x < 1) : ∃ N, pb p ∣ x ^ N := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_p_padicComplex_pos (p := p)) h
  exact ⟨N, by rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pFlat₄]; exact hN.le⟩
theorem A_closed (a b : Ainf p) (h0 : c0 a ≠ 0) (h : ∀ k, b ∈ span {a} ⊔ J0 p ^ k) : a ∣ b := by
  refine dvd_of_iter (p : Ainf p) a (fun b => ∀ k, b ∈ span {a} ⊔ J0 p ^ k) (fun b h => ?_) b h
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ h0
  have H : ∀ {b : Ainf p} k m, b ∈ span {a} ⊔ J0 p ^ (k + m) →
      ∃ x y z, b = a * x + p ^ k * y + tm (pb p) ^ m * z := fun k m hb => by
    obtain ⟨_, hx, j, hj, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨x, rfl⟩ := mem_span_singleton.1 hx
    obtain ⟨y, z, rfl⟩ := exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow hj
    exact ⟨x, y, z, by ring⟩
  obtain ⟨c, b', e⟩ := step_div (x := a) (a := b) (by
    obtain ⟨x, y, z, rfl⟩ := H 1 N (h _)
    simp only [map_add, map_mul, map_pow, c0_p, coeffZero_teichmuller, pow_one, zero_mul, add_zero]
    exact dvd_add (dvd_mul_right _ _) (hN.mul_right _))
  refine ⟨c, b', fun k => ?_, e⟩
  obtain ⟨x, y, z, e'⟩ := H (k + 1) (k + N) (h _)
  obtain ⟨u, w, e2⟩ := step_div (x := a) (a := tm (pb p) ^ N) (by rwa [map_pow, coeffZero_teichmuller])
  have : a ∣ b' - (p ^ k * y + tm (pb p) ^ k * (w * z)) := A_reg _ _ h0
    ⟨x - c + tm (pb p) ^ k * u * z, by
      rw [pow_add (tm _), e2] at e'
      linear_combination e' - e⟩
  rw [← sub_add_cancel b' (p ^ k * y + tm (pb p) ^ k * (w * z))]
  exact Submodule.add_mem_sup (mem_span_singleton.2 this) (add_mem
    (mul_mem_right _ _ (pow_mem_pow p_mem_J _)) (mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 _)))
theorem teichmuller_sub_mem_ainfIdeal_pow_of_pFlat_pow_dvd {x y : Fl p} {k : ℕ} (h : pb p ^ p ^ k ∣ x - y) : tm x - tm y ∈ J0 p ^ (k + 1) := by
  have h1 : tm (rt k x) - tm (rt k y) ∈ J0 p := by
    rw [mem_J, map_sub, coeffZero_teichmuller, coeffZero_teichmuller, ← map_sub]
    simpa [tiltRoot_apply_pow, -map_sub, -map_pow] using map_dvd (rt k) h
  have := SModEq.pow_pow_add_one (p_mem_J (p := p)) (m := k) (SModEq.sub_mem.2 h1)
  rwa [SModEq.sub_mem, ← map_pow, tiltRoot_pow₂, ← map_pow, tiltRoot_pow₂] at this

end
end PadicHodge
end

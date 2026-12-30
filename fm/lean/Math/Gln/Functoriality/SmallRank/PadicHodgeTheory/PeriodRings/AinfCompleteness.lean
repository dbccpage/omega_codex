import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
section

open Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_congr (k m : ℕ) (a b : Ainf p) : (∀ i < k, pb p ^ m ∣ a.coeff i - b.coeff i) ↔
    ∀ i < k, pb p ^ m ∣ (a - b).coeff i := by
  have := WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero (n := k)
    (x := WittVector.map (Ideal.Quotient.mk (span {pb p ^ m})) a)
    (y := WittVector.map (Ideal.Quotient.mk (span {pb p ^ m})) b)
  rw [← map_sub] at this
  simpa only [WittVector.map_coeff, Ideal.Quotient.eq, Ideal.Quotient.eq_zero_iff_mem,
    mem_span_singleton] using this
theorem J_coeff {k m : ℕ} {a : Ainf p} (h : a ∈ J0 p ^ (k + m)) : ∀ i < k, pb p ^ m ∣ a.coeff i := by
  obtain ⟨y, z, rfl⟩ := exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow h
  intro i hi
  have h1 := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero ((p : Ainf p) ^ k * y) k).1
    (mem_span_singleton.2 (dvd_mul_right _ _))
  have h2 := (coeff_congr k m ((p : Ainf p) ^ k * y + tm (pb p) ^ m * z) ((p : Ainf p) ^ k * y)).2 (fun j _ => by
    rw [add_sub_cancel_left, ← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      ← WittVector.map_coeff, map_mul, ← map_pow, WittVector.map_teichmuller,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)]
    simp) i hi
  rwa [h1 i hi, sub_zero] at h2
theorem coeff_J {k : ℕ} {a : Ainf p} (h : ∀ i < k, pb p ^ (k * p ^ k) ∣ a.coeff i) : a ∈ J0 p ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨c, hc⟩ := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff a k
    rw [sub_eq_iff_eq_add.1 hc]
    refine add_mem (mul_mem_right _ _ (pow_mem_pow p_mem_J _)) (sum_mem fun i hi => mul_mem_right _ _ ?_)
    have hi : i ≤ k := by simpa using hi
    obtain ⟨d, hd⟩ := (pow_dvd_pow _ (Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_right
      (Fact.out : p.Prime).pos (hi.trans k.le_succ)))).trans (h i (by omega))
    have : tm (rt i (a.coeff i)) ∈ J0 p ^ (k + 1) := by
      rw [hd, map_mul, pow_mul, tiltRoot_apply_pow, tiltTeichmuller_mul, tiltTeichmuller_pow]
      exact mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 _)
    simpa [rt] using this
theorem A_complete : IsAdicComplete (J0 p) (Ainf p) := by
  have := tilt_isAdicComplete_span_pb (p := p)
  refine complete_of _ (fun x h => ?_) fun x h => ?_
  · ext i
    rw [WittVector.zero_coeff]
    exact haus_dvd (pb p) fun n => J_coeff (h (i + 1 + n)) i i.lt_succ_self
  · have h1 : ∀ i m n n', i + 1 + m ≤ n → n ≤ n' → pb p ^ m ∣ (x n).coeff i - (x n').coeff i :=
      fun i m n n' a b => (coeff_congr (i + 1) m _ _).2
        (J_coeff (pow_le_pow_right a (h n n' b))) i i.lt_succ_self
    choose L hL using fun i => prec_dvd (pb p) (fun m => (x (i + 1 + m)).coeff i)
      fun m => dvd_sub_comm.1 (h1 i m _ _ le_rfl (Nat.le_succ _))
    refine ⟨WittVector.mk p L, fun n => ?_⟩
    rw [← sub_add_sub_cancel _ (x (n + n * p ^ n))]
    refine add_mem (h _ _ (by omega)) (coeff_J ((coeff_congr _ _ _ _).1 fun i hi => ?_))
    rw [WittVector.coeff_mk, ← sub_add_sub_cancel _ ((x (i + 1 + n * p ^ n)).coeff i)]
    exact dvd_add (dvd_sub_comm.1 (h1 i _ _ _ le_rfl (by omega))) (dvd_sub_comm.1 (hL i _))
theorem open_fin {ι : Type} [Finite ι] {P : ι → Γ p → Prop}
    (h : ∀ i, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, P i g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i, P i g := by
  choose U h1 h2 using h
  exact ⟨⨅ i, U i, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite h1,
    fun g hg i => h2 i g (Subgroup.mem_iInf.1 hg i)⟩
theorem A_cont (a : Ainf p) (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, σA g a - a ∈ J0 p ^ k := by
  obtain ⟨U, h1, h2⟩ := open_fin fun i : Fin k => exists_isOpen_pFlat_pow_dvd_galois_sub (a.coeff i) (k * p ^ k)
  exact ⟨U, h1, fun g hg => coeff_J ((coeff_congr _ _ _ _).1 fun i hi => h2 g hg ⟨i, hi⟩)⟩
theorem fix_dom {R : Type} [CommRing R] [IsDomain R] [CharP R p] {x : R} (h : x ^ p = x) :
    ∃ z : ZMod p, ZMod.castHom (dvd_refl p) R z = x := by
  have i := IsFractionRing.injective R (FractionRing R)
  have : CharP (FractionRing R) p := charP_of_injective_algebraMap i p
  have h1 := (Subfield.mem_bot_iff_pow_eq_self (F := FractionRing R) (p := p)
    (x := algebraMap R _ x)).2 (by rw [← map_pow, h])
  obtain ⟨z, hz⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) (FractionRing R)).fieldRange)) h1
  refine ⟨z, i ?_⟩
  rw [← hz]
  exact RingHom.congr_fun (RingHom.ext_zmod ((algebraMap R _).comp _) _) z
theorem fix_W {R : Type} [CommRing R] [IsDomain R] [CharP R p] (a : WittVector p R)
    (h : WittVector.map (frobenius R p) a = a) : ∃ z : ℤ_[p], a = zpW p R z := by
  choose z hz using fun i => fix_dom (x := a.coeff i) (congrArg (fun x => x.coeff i) h)
  refine ⟨WittVector.toPadicInt p (WittVector.mk p z), ?_⟩
  have := WittVector.fromPadicInt_comp_toPadicInt_ext p (WittVector.mk p z)
  rw [zpW, RingHom.comp_apply, show WittVector.fromPadicInt p _ = _ from this]
  ext i
  exact (hz i).symm
def xt (e : Fl p) : Ainf p := ∑ i ∈ Finset.range p, tm e ^ i
theorem tm_sub_one_mul_xt (e : Fl p) : (tm e - 1) * xt e = tm (e ^ p) - 1 := by rw [xt, mul_geom_sum, tiltTeichmuller_pow]
theorem theta_xiOf_eq_zero {e : Fl p} (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) : θ p (xt e) = 0 := by
  have := congrArg (θ p) (tm_sub_one_mul_xt e)
  rw [map_mul, map_sub, map_sub, theta_teichmuller_eq_untilt₂, theta_teichmuller_eq_untilt₂, h1, map_one, sub_self, mul_eq_zero] at this
  exact this.resolve_left (sub_ne_zero.2 h2)
theorem θ_xt' {e : Fl p} (h1 : e.untilt = 1) : θ p (xt e) = p := by simp [xt, h1]
theorem sub_one_ne {e : Fl p} (h2 : e.untilt ≠ 1) : e - 1 ≠ 0 := fun h => h2 (by
  rw [sub_eq_zero.1 h, map_one])
theorem coeffZero_teichmuller_sub_one (e : Fl p) : c0 (tm e - 1) = e - 1 := by rw [map_sub, coeffZero_teichmuller, map_one]
theorem associated_xt_xi {e : Fl p} (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) : Associated (xt e) (xi p) := by
  refine xi_gen _ (theta_xiOf_eq_zero h1 h2) ?_
  have := congrArg (fun x => nF (c0 x)) (tm_sub_one_mul_xt e)
  simp only [map_mul, coeffZero_teichmuller_sub_one, tiltNorm_mul₂] at this
  rw [← one_pow p, ← sub_pow_char, tiltNorm_pow₃, one_pow] at this
  rw [← tiltNorm_sub_one_pow_eq_norm_p e h1 h2]
  refine mul_left_cancel₀ (tiltNorm_pos (sub_one_ne h2)).ne' ?_
  rw [this, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
theorem mu_eq : mu p = mu1 p * xt (ep p) := (tm_sub_one_mul_xt _).symm
theorem mu_assoc : Associated (mu p) (mu1 p * xi p) := by
  rw [mu_eq]; exact (associated_xt_xi untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).mul_left _
theorem teichmuller_sub_one_dvd_teichmuller_sub_one {e e' : Fl p} (h0 : e' - 1 ≠ 0) (h : ∀ k, ∃ n, pb p ^ k ∣ e - e' ^ n) :
    tm e' - 1 ∣ tm e - 1 := by
  refine A_closed _ _ (by rwa [coeffZero_teichmuller_sub_one]) fun k => ?_
  obtain ⟨n, hn⟩ := h (p ^ k)
  rw [← sub_add_sub_cancel (tm e) (tm (e' ^ n)) 1, add_comm]
  exact Submodule.add_mem_sup (mem_span_singleton.2 (by rw [tiltTeichmuller_pow]; exact sub_one_dvd_pow_sub_one _ _))
    (pow_le_pow_right k.le_succ (teichmuller_sub_mem_ainfIdeal_pow_of_pFlat_pow_dvd hn))
theorem associated_teichmuller_sub_one_mu (e : Fl p) (h1 : (e ^ p).untilt = 1) (h2 : e.untilt ≠ 1) :
    Associated (tm e - 1) (mu1 p) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a, ha⟩ := exists_padicInt_pFlat_pow_dvd_sub_epsilon_pow _ h1
  refine (assoc_of_dvd (teichmuller_sub_one_dvd_teichmuller_sub_one (sub_one_ne untilt_epsilonRoot_pow_eq_one_and_ne_one.2) fun k => ?_) (by
    rw [coeffZero_teichmuller_sub_one]; exact sub_one_ne untilt_epsilonRoot_pow_eq_one_and_ne_one.2) ?_).symm
  · refine ⟨(PadicInt.toZModPow (k * p) a).val, ?_⟩
    have := ha (k * p)
    rwa [← pow_mul, mul_comm p, pow_mul (ep p), ← sub_pow_char, pow_mul, tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pow₃,
      pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _) hp.ne_zero, ← tilt_dvd_iff_nF_le] at this
  · rw [coeffZero_teichmuller_sub_one, coeffZero_teichmuller_sub_one]
    exact (pow_left_inj₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _) (Nat.sub_ne_zero_of_lt hp.one_lt)).1
      ((tiltNorm_sub_one_pow_eq_norm_p e h1 h2).trans (tiltNorm_sub_one_pow_eq_norm_p _ untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).symm)
theorem eps_ne : ep p ^ p - 1 ≠ 0 := by
  rw [← one_pow p, ← sub_pow_char]; exact pow_ne_zero _ (sub_one_ne untilt_epsilonRoot_pow_eq_one_and_ne_one.2)
theorem mu_dvd {e : Fl p} (h : e.untilt = 1) : mu p ∣ tm e - 1 := by
  obtain ⟨a, ha⟩ := exists_padicInt_pFlat_pow_dvd_sub_epsilon_pow _ h
  exact teichmuller_sub_one_dvd_teichmuller_sub_one eps_ne fun k => ⟨_, ha k⟩
theorem frobenius_teichmuller_ainf₂ (x : Fl p) : φA (tm x) = tm (x ^ p) := WittVector.map_teichmuller _ _ _
theorem galois_teichmuller_ainf (g : Γ p) (x : Fl p) : σA g (tm x) = tm (σF g x) := WittVector.map_teichmuller _ _ _
def Φ (m : ℕ) : Ainf p →+* Ainf p := WittVector.map (iterateFrobenius (Fl p) p m)
def Ψ (m : ℕ) : Ainf p →+* Ainf p := WittVector.map (rt m)
theorem Φ_eq (m : ℕ) (a : Ainf p) : φA^[m] a = Φ m a := by
  induction m with
  | zero => ext i; simp [Φ]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    exact (pow_mul _ _ _).symm
theorem ΨΦ (m : ℕ) (a : Ainf p) : Ψ m (Φ m a) = a := WittVector.ext fun _ => tiltRoot_apply_pow _ _
theorem ΦΨ (m : ℕ) (a : Ainf p) : Φ m (Ψ m a) = a := WittVector.ext fun _ => tiltRoot_pow₂ _ _
theorem iterFrobenius_teichmuller (m : ℕ) (x : Fl p) : Φ m (tm x) = tm (x ^ p ^ m) := WittVector.map_teichmuller _ _ _
theorem iterFrobeniusInv_teichmuller (m : ℕ) (x : Fl p) : Ψ m (tm x) = tm (rt m x) := WittVector.map_teichmuller _ _ _
theorem iterFrobenius_xiOf (m : ℕ) (x : Fl p) : Φ m (xt x) = xt (x ^ p ^ m) := by simp [xt, iterFrobenius_teichmuller]
theorem iterFrobeniusInv_xiOf (m : ℕ) (x : Fl p) : Ψ m (xt x) = xt (rt m x) := by simp [xt, iterFrobeniusInv_teichmuller]
theorem tiltNorm_le_of_forall_mul_root_le {x a : Fl p} (hx : x ≠ 0) (h : ∀ m, nF a * nF (rt m x) ≤ nF x) : nF a ≤ nF x := by
  by_contra h1
  rw [not_le] at h1
  have h2 := tiltNorm_pos hx
  have h3 : nF x / nF a < 1 := (div_lt_one (h2.trans h1)).2 h1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h2 h3
  have h4 : nF (rt m x) ≤ nF x / nF a := (le_div_iff₀' (h2.trans h1)).2 (h m)
  have h5 := pow_le_pow_left₀ (tiltNorm_nonneg₄ _) h4 (p ^ m)
  rw [tiltNorm_tiltRoot_pow] at h5
  have := pow_le_pow_of_le_one (div_nonneg h2.le (tiltNorm_nonneg₄ a)) h3.le (self_le_prime_pow (p := p) m)
  linarith
theorem step1 (a : Ainf p) (h : ∀ m, θ p (Φ m a) = 0) : mu p ∣ a := by
  refine dvd_of_iter (p : Ainf p) _ (fun a => ∀ m, θ p (Φ m a) = 0) (fun a h => ?_) a h
  have key : ∀ m, ∃ c, (∀ j, θ p (Φ (m + j) c) = 0) ∧ a * (tm (rt m (ep p ^ p)) - 1) = mu p * c := by
    intro m
    induction m with
    | zero => exact ⟨a, by simpa using h, mul_comm _ _⟩
    | succ m ih =>
      obtain ⟨c, h1, h2⟩ := ih
      obtain ⟨d, hd⟩ := map_dvd (Ψ m) ((associated_xt_xi untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).dvd.trans ((xi_dvd _).2 (h1 0)))
      rw [add_zero, ΨΦ, iterFrobeniusInv_xiOf] at hd
      have e : rt (m + 1) (ep p ^ p) = rt m (ep p) := by rw [map_pow, tiltRoot_succ_pow]
      refine ⟨d, fun j => ?_, ?_⟩
      · have := h1 (j + 1)
        rw [hd, map_mul, map_mul, iterFrobenius_xiOf, pow_add, pow_mul, tiltRoot_pow₂, θ_xt' (by
          rw [pow_succ', pow_mul, map_pow, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, one_pow])] at this
        rw [add_assoc, add_comm 1]
        exact (mul_eq_zero.1 this).resolve_left p_ne_O
      · have h3 : xt (rt m (ep p)) ≠ 0 := fun h => (associated_xt_xi (p := p) untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).ne_zero_iff.2
          (fun h => pFlat_ne_zero₇ (p := p) (neg_eq_zero.1 (by rw [← c0_xi, h, map_zero])))
          (by rw [← tiltRoot_pow₂ m (ep p), ← iterFrobenius_xiOf, h, map_zero])
        refine mul_right_cancel₀ h3 ?_
        rw [e, mul_assoc, tm_sub_one_mul_xt, ← map_pow, h2, hd]; ring
  obtain ⟨b, a', e⟩ := step_div (x := mu p) (a := a) (by
    rw [mu, coeffZero_teichmuller_sub_one, tilt_dvd_iff_nF_le]
    refine tiltNorm_le_of_forall_mul_root_le eps_ne fun m => ?_
    obtain ⟨c, -, hc⟩ := key m
    have := congrArg (fun x => nF (c0 x)) hc
    simp only [map_mul, mu, coeffZero_teichmuller_sub_one, tiltNorm_mul₂] at this
    rw [map_sub, map_one, this]
    exact mul_le_of_le_one_right (tiltNorm_nonneg₄ _) (tiltNorm_le_one₃ _))
  refine ⟨b, a', fun m => ?_, e⟩
  have := h m
  rw [e, mu] at this
  simp only [map_add, map_mul, map_sub, iterFrobenius_teichmuller, theta_teichmuller_eq_untilt₂, map_one, map_natCast] at this
  rw [map_pow, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, one_pow, sub_self, zero_mul, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_left p_ne_O
theorem θ_alg (a : ℤ_[p]) : (θ p (algebraMap _ _ a) : ℂ_[p]) = algebraMap _ _ a := by
  have h : ∀ a : ℤ_[p], algebraMap ℤ_[p] ℂ_[p] a ∈ 𝓞_ℂ_[p] := fun a => (mem_padicComplexInt_iff_norm_le_one₃ _).2
    ((PadicComplex.norm_extends' p (a : ℚ_[p])).le.trans a.2)
  exact congrArg Subtype.val (RingHom.congr_fun (padicInt_ringHom_ext_of_separated (fun x => haus_dvd (p : PadicComplexIntegers₃ p))
    ((θ p).comp (algebraMap _ _)) ((algebraMap ℤ_[p] ℂ_[p]).codRestrict _ h)) a)
theorem θ_surj : Function.Surjective (θ p) := surjective_fontaineTheta fun x => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := ex_root a (Fact.out : p.Prime).pos
  exact ⟨Ideal.Quotient.mk _ b, by simp [frobenius_def]⟩
theorem pi_J : ∀ a ∈ J0 p, piA p a ∈ J0 p := fun a ha => by
  obtain ⟨c, hc⟩ := (mem_J a).1 ha
  rw [mem_J, show c0 (piA p a) = pi0 p (c0 a) from rfl, hc, map_mul,
    pi0_eq (r := 0) ⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩
      (by rw [sub_zero, tiltNorm_pFlat₄]; exact norm_p_lt)]
  simp

theorem ai : T.Ai p where
  surj := θ_surj
  θ_alg := θ_alg
  ker := ker_θ
  gen := xi_gen
  mu := mu_assoc
  mu' := associated_teichmuller_sub_one_mu
  J := J0_eq
  complete := A_complete
  unit := A_unit
  reg := A_reg
  closed := A_closed
  pow k κ x hx := by
    obtain ⟨y, z, rfl⟩ := J_pow_xi hx
    exact mem_span_pair.2 ⟨y, z, by ring⟩
  cont := A_cont
  fix := fix_W
  fixW := fix_W
  pi := pi_J
  step1 a h := step1 a fun m => Φ_eq m a ▸ h m

end
end PadicHodge
end
section

open Ideal

namespace PadicHodge
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

structure IsAdicCompletionMap (f : R →+* S) (I : Ideal R) (K : Ideal S) : Prop where
  map : I.map f = K
  complete : IsAdicComplete K S
  dense : ∀ s n, ∃ r, s - f r ∈ K ^ n
  mem : ∀ r n, f r ∈ K ^ n → r ∈ I ^ n
theorem ev_eq_zero (I : Ideal R) (h : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ I n x = 0 ↔ x ∈ (I.map (algebraMap R _)) ^ n := by
  have h1 : x ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n ↔ AdicCompletion.eval I R n x = 0 := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval h, smul_top_eq_map, Ideal.map_pow]
    rfl
  rw [h1]
  constructor
  · intro e
    rw [← AdicCompletion.factor_evalₐ_eq_eval I x (by simp), e, map_zero]
  · intro e
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (by simp), e, map_zero]
theorem ev_alg (I : Ideal R) (n : ℕ) (r : R) :
    AdicCompletion.evalₐ I n (algebraMap R _ r) = Ideal.Quotient.mk _ r := AlgHom.commutes _ r
theorem ev_eq_mk (I : Ideal R) (h : I.FG) (n : ℕ) (x : AdicCompletion I R) (r : R) :
    AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ r ↔
      x - algebraMap R _ r ∈ (I.map (algebraMap R _)) ^ n := by
  rw [← ev_eq_zero I h, map_sub, ev_alg, sub_eq_zero]
theorem isCpl (I : Ideal R) (h : I.FG) :
    IsAdicCompletionMap (algebraMap R (AdicCompletion I R)) I (I.map (algebraMap R _)) where
  map := rfl
  complete := (IsAdicComplete.map_algebraMap_iff _ _).2 (AdicCompletion.isAdicComplete h)
  dense s n := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n s)
    exact ⟨r, (ev_eq_mk I h n s r).1 hr.symm⟩
  mem r n e := by rwa [← ev_eq_zero I h, ev_alg, Ideal.Quotient.eq_zero_iff_mem] at e
theorem isAdicCompletionMap_span (π : R) : IsAdicCompletionMap (algebraMap R (AdicCompletion (span {π}) R)) (span {π})
    (span {algebraMap R _ π}) := by
  have := isCpl (span {π}) (Submodule.fg_span_singleton π)
  rwa [map_span, Set.image_singleton] at this
theorem mem_span_singleton_pow_iff_pow_dvd {π x : R} {n : ℕ} : x ∈ span {π} ^ n ↔ π ^ n ∣ x := by
  rw [span_singleton_pow, mem_span_singleton]
theorem map_mem_pow (f : R →+* S) {I : Ideal R} {K : Ideal S} (h : ∀ x ∈ I, f x ∈ K) {n : ℕ} {x : R}
    (hx : x ∈ I ^ n) : f x ∈ K ^ n :=
  ((Ideal.pow_right_mono (show I ≤ K.comap f from h) n).trans (Ideal.le_comap_pow f n)) hx
namespace IsAdicCompletionMap
variable {f : R →+* S} {I : Ideal R} {K : Ideal S} (h : IsAdicCompletionMap f I K)
include h
theorem mem' {r : R} {n : ℕ} (e : r ∈ I ^ n) : f r ∈ K ^ n :=
  map_mem_pow f (fun _ hx => h.map ▸ mem_map_of_mem f hx) e
theorem dense' {s : S} {n : ℕ} (e : s ∈ K ^ n) (m : ℕ) : ∃ r ∈ I ^ n, s - f r ∈ K ^ m := by
  obtain ⟨r, hr⟩ := h.dense s (n + m)
  refine ⟨r, h.mem _ _ ?_, pow_le_pow_right (by omega) hr⟩
  simpa using sub_mem e (pow_le_pow_right (by omega) hr)
theorem ext_add {T : Type} [CommRing T] (L : Ideal T) [IsAdicComplete L T] (g : R →+ T)
    (hg : ∀ n r, r ∈ I ^ n → g r ∈ L ^ n) :
    ∃ G : S →+ T, ∀ n s r, s - f r ∈ K ^ n → G s - g r ∈ L ^ n := by
  have c : ∀ {n s r r'}, s - f r ∈ K ^ n → s - f r' ∈ K ^ n → g r' - g r ∈ L ^ n := fun a b => by
    rw [← map_sub]
    refine hg _ _ (h.mem _ _ ?_)
    simpa using sub_mem a b
  have : ∀ s, ∃ t, ∀ n r, s - f r ∈ K ^ n → t - g r ∈ L ^ n := fun s => by
    choose r hr using h.dense s
    obtain ⟨t, ht⟩ := prec_seq L (fun n => g (r n)) fun n =>
      c (hr n) (pow_le_pow_right n.le_succ (hr (n + 1)))
    exact ⟨t, fun n r' e => by simpa using add_mem (ht n) (c e (hr n))⟩
  choose G hG using this
  refine ⟨AddMonoidHom.mk' G fun a b => sub_eq_zero.1 (haus_eq L fun n => ?_), fun n s r => hG s n r⟩
  obtain ⟨x, hx⟩ := h.dense a n
  obtain ⟨y, hy⟩ := h.dense b n
  have := hG (a + b) n (x + y) (by rw [map_add, add_sub_add_comm]; exact add_mem hx hy)
  have := sub_mem this (add_mem (hG a n x hx) (hG b n y hy))
  rw [map_add] at this
  convert this using 1; ring
end IsAdicCompletionMap
theorem IsAdicCompletionMap.nzd {f : R →+* S} {π : R} (h : IsAdicCompletionMap f (span {π}) (span {f π}))
    (hπ : ∀ x, π * x = 0 → x = 0) (s : S) (e : f π * s = 0) : s = 0 := by
  have := h.complete
  refine haus_dvd (f π) fun n => ?_
  obtain ⟨r, hr⟩ := h.dense s (n + 1)
  rw [mem_span_singleton_pow_iff_pow_dvd] at hr
  obtain ⟨c, hc⟩ := mem_span_singleton_pow_iff_pow_dvd.1 (h.mem (π * r) (n + 1) (mem_span_singleton_pow_iff_pow_dvd.2 (by
    obtain ⟨d, hd⟩ := hr
    exact ⟨-(f π * d), by rw [map_mul]; linear_combination e - f π * hd⟩)))
  have : r = π ^ n * c := sub_eq_zero.1 (hπ _ (by linear_combination hc))
  rw [← sub_add_cancel s (f r)]
  exact dvd_add ((pow_dvd_pow _ n.le_succ).trans hr) (by
    rw [this, map_mul, map_pow]; exact dvd_mul_right _ _)

theorem complete_span (J : Ideal R) [IsAdicComplete J R] {π : R} (h : π ∈ J) :
    IsAdicComplete (span {π}) R := by
  refine complete_of _ (fun x hx => haus_eq J fun n => ?_) fun x hx => ?_
  · exact Ideal.pow_right_mono ((span_singleton_le_iff_mem _).2 h) n (hx n)
  choose d hd using fun n => mem_span_singleton_pow_iff_pow_dvd.1 (hx n (n + 1) n.le_succ)
  have H : ∀ m, ∃ L, ∀ n, L - ∑ i ∈ Finset.range n, π ^ i * d (m + i) ∈ J ^ n := fun m =>
    prec_seq J _ fun n => by
      rw [Finset.sum_range_succ, add_sub_cancel_left]; exact mul_mem_right _ _ (pow_mem_pow h _)
  choose L hL using H
  have e : ∀ m n, x m - x (m + n) = π ^ m * ∑ i ∈ Finset.range n, π ^ i * d (m + i) := fun m n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc]; linear_combination ih + hd (m + n)
  refine ⟨x 0 - L 0, fun m => mem_span_singleton_pow_iff_pow_dvd.2 ⟨L m, sub_eq_zero.1 (haus_eq J fun n => ?_)⟩⟩
  have := sub_mem (pow_le_pow_right (by omega : n ≤ 0 + m + n) (by simpa using hL 0 (m + n)))
    (mul_mem_left _ (π ^ m) (hL m n))
  convert this using 1
  have e1 := e 0 (m + n)
  simp only [zero_add] at e1
  linear_combination e m n - e1
theorem surj_iter {P : Type} [AddCommGroup P] (π : S) [IsHausdorff (span {π}) S] (u : P →+ P)
    (hP : ∀ x : ℕ → P, ∃ L, ∀ n, ∃ c, L = ∑ i ∈ Finset.range n, u^[i] (x i) + u^[n] c)
    (T : P →+ S) (hT : ∀ x, T (u x) = π * T x) (Q : S → Prop)
    (h : ∀ a, Q a → ∃ b a', Q a' ∧ a = T b + π * a') (a : S) (ha : Q a) : ∃ b, a = T b := by
  choose! B A h1 h2 using h
  have hT2 : ∀ n x, T (u^[n] x) = π ^ n * T x := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hT, ih, pow_succ', mul_assoc]
  have hS : ∀ n, Q (A^[n] a) := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  have e : ∀ n, a = T (∑ i ∈ Finset.range n, u^[i] (B (A^[i] a))) + π ^ n * A^[n] a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, hT2, Function.iterate_succ_apply']
      linear_combination ih + π ^ n * h2 _ (hS n)
  obtain ⟨L, hL⟩ := hP fun i => B (A^[i] a)
  refine ⟨L, sub_eq_zero.1 (haus_dvd π fun n => ?_)⟩
  obtain ⟨c, hc⟩ := hL n
  refine ⟨A^[n] a - T c, ?_⟩
  rw [hc, map_add, hT2]
  linear_combination e n
theorem sum_lim (π : R) [IsPrecomplete (span {π}) R] (x : ℕ → R) :
    ∃ L, ∀ n, ∃ c, L = ∑ i ∈ Finset.range n, π ^ i * x i + π ^ n * c := by
  obtain ⟨L, hL⟩ := prec_dvd π (fun n => ∑ i ∈ Finset.range n, π ^ i * x i)
    fun n => by rw [Finset.sum_range_succ, add_sub_cancel_left]; exact dvd_mul_right _ _
  exact ⟨L, fun n => (hL n).imp fun c hc => sub_eq_iff_eq_add'.1 hc⟩
theorem surj_iter₂ (a : R) (b : S) [IsPrecomplete (span {a}) R] [IsAdicComplete (span {b}) S]
    (T₁ : R →+ S) (T₂ : S →+ S) (h1 : ∀ x, T₁ (a * x) = b * T₁ x) (h2 : ∀ x, T₂ (b * x) = b * T₂ x)
    (Q : S → Prop) (h : ∀ z, Q z → ∃ r s z', Q z' ∧ z = T₁ r + T₂ s + b * z') (z : S) (hz : Q z) :
    ∃ r s, z = T₁ r + T₂ s := by
  have i : ∀ n (x : R × S), ((AddMonoidHom.mulLeft a).prodMap (AddMonoidHom.mulLeft b))^[n] x =
      (a ^ n * x.1, b ^ n * x.2) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [pow_succ', mul_assoc]
  obtain ⟨⟨r, s⟩, e⟩ := surj_iter b ((AddMonoidHom.mulLeft a).prodMap (AddMonoidHom.mulLeft b))
    (fun x => by
      obtain ⟨L, hL⟩ := sum_lim a fun i => (x i).1
      obtain ⟨L', hL'⟩ := sum_lim b fun i => (x i).2
      refine ⟨(L, L'), fun n => ?_⟩
      obtain ⟨c, hc⟩ := hL n
      obtain ⟨c', hc'⟩ := hL' n
      refine ⟨(c, c'), ?_⟩
      simp only [i]
      ext
      · simpa [Prod.fst_sum] using hc
      · simpa [Prod.snd_sum] using hc')
    (T₁.coprod T₂) (fun x => by simp [h1, h2, mul_add]) Q
    (fun z hz => by
      obtain ⟨r, s, z', a, e⟩ := h z hz
      exact ⟨(r, s), z', a, e⟩) z hz
  exact ⟨r, s, e⟩

structure Reg (a b : R) : Prop where
  nzd : ∀ x, a * x = 0 → x = 0
  reg : ∀ x, a ∣ b * x → a ∣ x
namespace Reg
variable {a b : R} (h : Reg a b)
include h
theorem cancel {x y : R} (e : a * x = a * y) : x = y := sub_eq_zero.1 (h.nzd _ (by linear_combination e))
theorem eq_zero_of_pow_mul_eq_zero₃ (n : ℕ) (x : R) (e : a ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using e
  | succ n ih => exact ih (h.nzd _ (by linear_combination e))
theorem reg_pow (n : ℕ) (x : R) (e : a ∣ b ^ n * x) : a ∣ x := by
  induction n with
  | zero => simpa using e
  | succ n ih => exact ih (h.reg _ (by rwa [← mul_assoc, ← pow_succ']))
theorem pow_reg (m n : ℕ) (x : R) (e : a ^ m ∣ b ^ n * x) : a ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨y, rfl⟩ := h.reg_pow n x ((dvd_pow_self a m.succ_ne_zero).trans e)
    obtain ⟨c, hc⟩ := e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨c, h.cancel (by linear_combination hc)⟩)
theorem symm (hb : ∀ x, b * x = 0 → x = 0) : Reg b a := ⟨hb, fun x ⟨c, hc⟩ => by
  obtain ⟨d, rfl⟩ := h.reg c ⟨x, hc.symm⟩
  exact ⟨d, h.cancel (by linear_combination hc)⟩⟩
theorem eq_zero_of_mul_eq_zero_of_separated (hs : ∀ x, (∀ n, a ^ n ∣ x) → x = 0) (x : R) (e : b * x = 0) : x = 0 :=
  hs x fun n => h.pow_reg n 1 x (by rw [pow_one, e]; exact dvd_zero _)
theorem mem (k : ℕ) (x : R) (e : a * x ∈ (span {a} ⊔ span {b}) ^ (k + 1)) :
    x ∈ (span {a} ⊔ span {b}) ^ k := by
  have H : ∀ k, (span {a} ⊔ span {b}) ^ (k + 1) ≤
      span {a} * (span {a} ⊔ span {b}) ^ k ⊔ span {b ^ (k + 1)} := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' _ (k + 1), Ideal.sup_mul]
      refine sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)
      rw [Ideal.mul_sup, span_singleton_mul_span_singleton, ← pow_succ', mul_left_comm, pow_succ' _ k]
      exact sup_le_sup_right (Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)) _
  obtain ⟨_, hy, _, hz, e'⟩ := Submodule.mem_sup.1 (H k e)
  obtain ⟨y, hy', rfl⟩ := mem_span_singleton_mul.1 hy
  obtain ⟨z, rfl⟩ := mem_span_singleton.1 hz
  obtain ⟨w, rfl⟩ := h.reg_pow (k + 1) z ⟨x - y, by linear_combination e'⟩
  rw [h.cancel (show a * x = a * (y + b ^ k * (b * w)) by linear_combination -e')]
  exact add_mem hy' (mul_mem_right _ _ (pow_mem_pow (mem_sup_right (mem_span_singleton_self b)) _))
theorem mem_pow (n k : ℕ) (x : R) (e : a ^ n * x ∈ (span {a} ⊔ span {b}) ^ (k + n)) :
    x ∈ (span {a} ⊔ span {b}) ^ k := by
  induction n generalizing x with
  | zero => simpa using e
  | succ n ih => exact ih x (h.mem _ _ (by rwa [← mul_assoc, ← pow_succ']))
end Reg
theorem closed_of (J : Ideal R) [IsAdicComplete J R] (c : R) (N : ℕ)
    (hc : ∀ k x, c * x ∈ J ^ (k + N) → x ∈ J ^ k) (r : R) (h : ∀ k, ∃ s, r - c * s ∈ J ^ k) : c ∣ r := by
  choose s hs using h
  obtain ⟨L, hL⟩ := prec_seq J (fun k => s (k + N)) fun k => hc _ _ (by
    have := sub_mem (hs (k + N)) (pow_le_pow_right (by omega : k + N ≤ k + 1 + N) (hs (k + 1 + N)))
    convert this using 1; ring)
  refine ⟨L, sub_eq_zero.1 (haus_eq J fun k => ?_)⟩
  have := sub_mem (pow_le_pow_right (by omega : k ≤ k + N) (hs (k + N))) (mul_mem_left _ c (hL k))
  convert this using 1; ring

end
end PadicHodge
end
section

open Ideal
open scoped TensorProduct Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem padicInt_exists_eq_toZMod_val_add_p_mul (z : ℤ_[p]) : ∃ w, z = (PadicInt.toZMod z).val + p * w := by
  have : z - (PadicInt.toZMod z).val ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, mem_span_singleton] at this
  exact this.imp fun w h => by linear_combination h
theorem ex_basis1 (K V : Type) [Field K] [AddCommGroup V] [Module K V] : ∃ (I : Type) (b : I → V)
    (l : I → V →+ K), (∀ i j, l i (b j) = if j = i then 1 else 0) ∧
    ∀ v, ∃ f : I →₀ K, v = f.sum fun i z => z • b i := by
  let b := Module.Basis.ofVectorSpace K V
  refine ⟨_, b, fun i => (b.coord i).toAddMonoidHom, fun i j => by simp [Finsupp.single_apply],
    fun v => ⟨b.repr v, ?_⟩⟩
  conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
theorem ex_basis0 {V : Type} [AddCommGroup V] (hp : ∀ x : V, p • x = 0) : ∃ (I : Type) (b : I → V)
    (l : I → V →+ ZMod p), (∀ i j, l i (b j) = if j = i then 1 else 0) ∧
    ∀ v, ∃ f : I →₀ ZMod p, v = f.sum fun i z => z.val • b i := by
  letI : Module (ZMod p) V := AddCommGroup.zmodModule hp
  obtain ⟨I, b, l, h1, h2⟩ := ex_basis1 (ZMod p) V
  refine ⟨I, b, l, h1, fun v => (h2 v).imp fun f hf => hf.trans (Finsupp.sum_congr fun i _ => ?_)⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
theorem ex_basis (ϖ : A) (h : ϖ ∣ p) : ∃ (I : Type) (e : I → A) (l : I → A →+ ZMod p),
    (∀ i a, l i (ϖ * a) = 0) ∧ (∀ i z a, l i (z • a) = PadicInt.toZMod z * l i a) ∧
    (∀ i j, l i (e j) = if j = i then 1 else 0) ∧
    ∀ a, ∃ f : I →₀ ℤ_[p], ϖ ∣ a - Finsupp.linearCombination ℤ_[p] e f := by
  have hp : ∀ x : A ⧸ span {ϖ}, p • x = 0 := fun x => by
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 h), zero_mul]
  obtain ⟨I, b, l0, hb1, hb2⟩ := ex_basis0 hp
  choose e he using fun i => Ideal.Quotient.mk_surjective (b i)
  let l : _ → A →+ ZMod p := fun i =>
    (l0 i).comp (Ideal.Quotient.mk (span {ϖ})).toAddMonoidHom
  have h1 : ∀ i a, l i (ϖ * a) = 0 := fun i a => by
    simp [l, Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self ϖ)]
  refine ⟨_, e, l, h1, fun i z a => ?_, fun i j => by simp [l, he, hb1], fun a => ?_⟩
  · obtain ⟨w, hw⟩ := padicInt_exists_eq_toZMod_val_add_p_mul z
    obtain ⟨c, hc⟩ := h
    conv_lhs => rw [hw, add_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul, mul_smul,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul p (w • a), hc, mul_assoc, h1]
    rw [add_zero, nsmul_eq_mul, ZMod.natCast_zmod_val]
  · obtain ⟨f, hf⟩ := hb2 (Ideal.Quotient.mk _ a)
    refine ⟨f.mapRange (fun z => (z.val : ℤ_[p])) (by simp), ?_⟩
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp), map_finsuppSum, hf]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, he]
theorem padicInt_isAdicComplete_span_p : IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] := by
  rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance
theorem ex_coord (hA : Coef p A) : ∃ (I : Type) (e : I → A) (l : I → A →ₗ[ℤ_[p]] ℤ_[p]),
    (∀ i j, l i (e j) = if j = i then 1 else 0) ∧
    ∀ k a, ∃ f : I →₀ ℤ_[p], (p : A) ^ k ∣ a - Finsupp.linearCombination ℤ_[p] e f := by
  obtain ⟨I, e, l, h1, h2, h3, h4⟩ := ex_basis (p : A) dvd_rfl
  set L := Finsupp.linearCombination ℤ_[p] e
  have sm : ∀ (k : ℕ) (a : A), (p : ℤ_[p]) ^ k • a = p ^ k * a := fun k a => by simp [Algebra.smul_def]
  have s : ∀ k a, ∃ f, (p : A) ^ k ∣ a - L f := fun k a => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨f, c, hc⟩ := ih
      obtain ⟨g, d, hd⟩ := h4 c
      exact ⟨f + (p : ℤ_[p]) ^ k • g, d, by
        rw [map_add, map_smul, sm]; linear_combination hc + p ^ k * hd⟩
  have i1 : ∀ i f, l i (L f) = PadicInt.toZMod (f i) := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z => simp [L, h2, h3, Finsupp.single_apply, apply_ite PadicInt.toZMod]
  have i2 : ∀ k f, (p : A) ^ k ∣ L f → ∀ i, (p : ℤ_[p]) ^ k ∣ f i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rintro f ⟨c, hc⟩ i
      have : ∀ j, ∃ w, f j = p * w := fun j => by
        obtain ⟨w, hw⟩ := padicInt_exists_eq_toZMod_val_add_p_mul (f j)
        rw [← i1, hc, pow_succ', mul_assoc, h1] at hw
        exact ⟨w, by simpa using hw⟩
      choose w hw using this
      let g : I →₀ ℤ_[p] := Finsupp.onFinset f.support w fun j hj => by
        rw [Finsupp.mem_support_iff, hw]; exact mul_ne_zero (by simp [(Fact.out : p.Prime).ne_zero]) hj
      have e : f = (p : ℤ_[p]) ^ 1 • g := by ext j; simp [g, hw]
      rw [hw, pow_succ']
      refine mul_dvd_mul_left _ (ih g ⟨c, sub_eq_zero.1 (hA.1 _ ?_)⟩ i)
      rw [e, map_smul, sm] at hc
      linear_combination hc
  have := padicInt_isAdicComplete_span_p (p := p)
  have c : ∀ {k a f g}, (p : A) ^ k ∣ a - L f → (p : A) ^ k ∣ a - L g → ∀ i, (p : ℤ_[p]) ^ k ∣ g i - f i :=
    fun a b => i2 _ (_ - _) (by simpa using dvd_sub a b)
  have ex : ∀ i a, ∃ z, ∀ k f, (p : A) ^ k ∣ a - L f → (p : ℤ_[p]) ^ k ∣ z - f i := fun i a => by
    choose f hf using fun k => s k a
    obtain ⟨z, hz⟩ := prec_dvd (p : ℤ_[p]) (fun k => f k i) fun k =>
      c (hf k) ((pow_dvd_pow _ k.le_succ).trans (hf _)) i
    exact ⟨z, fun k g hg => by simpa using dvd_add (hz k) (c hg (hf k) i)⟩
  choose lam hl using ex
  have u : ∀ i a z, (∀ k, ∃ f, (p : A) ^ k ∣ a - L f ∧ (p : ℤ_[p]) ^ k ∣ z - f i) → lam i a = z :=
    fun i a z h => sub_eq_zero.1 (haus_dvd (p : ℤ_[p]) fun k => by
      obtain ⟨f, a, b⟩ := h k
      simpa using dvd_sub (hl i _ k f a) b)
  refine ⟨I, e, fun i => ⟨⟨lam i, fun a b => u _ _ _ fun k => ?_⟩, fun z a => u _ _ _ fun k => ?_⟩,
    fun i j => u _ _ _ fun k => ⟨Finsupp.single j 1, by simp [L], by simp [Finsupp.single_apply]⟩, s⟩
  · obtain ⟨f, hf⟩ := s k a
    obtain ⟨g, hg⟩ := s k b
    refine ⟨f + g, ?_, ?_⟩
    · rw [map_add, add_sub_add_comm]; exact dvd_add hf hg
    · rw [Finsupp.add_apply, add_sub_add_comm]; exact dvd_add (hl _ _ _ _ hf) (hl _ _ _ _ hg)
  · obtain ⟨f, hf⟩ := s k a
    refine ⟨z • f, ?_, ?_⟩
    · rw [map_smul, ← smul_sub, Algebra.smul_def]; exact hf.mul_left _
    · simpa [mul_sub] using (hl i _ _ _ hf).mul_left z

variable (p A) in
abbrev CompletedAinfIdeal : Ideal (AinfWithCoefficients p A) := (J0 p).map (iR p A)
theorem isCpl_algebraMap_JA_JR : IsAdicCompletionMap (algebraMap (A ⊗[ℤ_[p]] Ainf p) (AinfWithCoefficients p A)) (TensorAinfIdeal p A) (CompletedAinfIdeal p A) := by
  have := isCpl (TensorAinfIdeal p A) (J0_fg.map _)
  have e : (TensorAinfIdeal p A).map (algebraMap _ (AinfWithCoefficients p A)) = CompletedAinfIdeal p A := map_map _ _
  exact e ▸ this
theorem alg_tmul (a : A) (b : Ainf p) :
    algebraMap _ (AinfWithCoefficients p A) (a ⊗ₜ[ℤ_[p]] b) = aR p A a * iR p A b := by
  simp [aR, iR, ← map_mul]
theorem iR_mem_JR_pow {b : Ainf p} {k : ℕ} (h : b ∈ J0 p ^ k) : iR p A b ∈ CompletedAinfIdeal p A ^ k :=
  map_mem_pow _ (fun _ => mem_map_of_mem _) h
theorem Mor.R_mem {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') {k : ℕ} {r : AinfWithCoefficients p A}
    (h : r ∈ CompletedAinfIdeal p A ^ k) : m.R r ∈ CompletedAinfIdeal p A' ^ k :=
  map_mem_pow m.R (fun _ hx => (map_le_iff_le_comap.2 fun b hb => by
    rw [mem_comap, mem_comap, m.morphism_map_ainf]; exact mem_map_of_mem _ (m.hf b hb) :
      CompletedAinfIdeal p A ≤ (CompletedAinfIdeal p A').comap m.R) hx) h
theorem p_mem_completedAinfIdeal : (p : AinfWithCoefficients p A) ∈ CompletedAinfIdeal p A := by simpa using mem_map_of_mem (iR p A) (p_mem_J (p := p))

section
variable {I : Type} (e : I → A)
def cE : (I →₀ Ainf p) →+ A ⊗[ℤ_[p]] Ainf p :=
  Finsupp.liftAddHom fun i => (TensorProduct.mk ℤ_[p] A (Ainf p) (e i)).toAddMonoidHom
theorem cE_single_eq_tmul (i : I) (b : Ainf p) : cE e (Finsupp.single i b) = e i ⊗ₜ b := by simp [cE]
theorem exists_eq_cE_add_tmul_mul (π : A) (h : ∀ a, ∃ f : I →₀ ℤ_[p], π ∣ a - Finsupp.linearCombination ℤ_[p] e f)
    (x : A ⊗[ℤ_[p]] Ainf p) : ∃ s y, x = cE e s + (π ⊗ₜ 1) * y := by
  induction x with
  | add x y a b =>
    obtain ⟨s, u, rfl⟩ := a
    obtain ⟨t, v, rfl⟩ := b
    exact ⟨s + t, u + v, by rw [map_add]; ring⟩
  | tmul a b =>
    obtain ⟨f, c, hc⟩ := h a
    have : ∀ f : I →₀ ℤ_[p], ∃ s, Finsupp.linearCombination ℤ_[p] e f ⊗ₜ b = cE e s := fun f => by
      induction f using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add f g a b =>
        obtain ⟨s, a⟩ := a
        obtain ⟨t, b⟩ := b
        exact ⟨s + t, by simp [TensorProduct.add_tmul, a, b]⟩
      | single j z => exact ⟨Finsupp.single j (z • b), by simp [cE_single_eq_tmul, TensorProduct.smul_tmul]⟩
    obtain ⟨s, hs⟩ := this f
    exact ⟨s, c ⊗ₜ b, by simp [sub_eq_iff_eq_add'.1 hc, TensorProduct.add_tmul, hs]⟩
theorem algebraMap_cE_mem_JR_pow {s : I →₀ Ainf p} {k : ℕ} (h : ∀ i, s i ∈ J0 p ^ k) :
    algebraMap _ (AinfWithCoefficients p A) (cE e s) ∈ CompletedAinfIdeal p A ^ k := by
  rw [cE, Finsupp.liftAddHom_apply, map_finsuppSum]
  exact sum_mem fun i _ => by
    simpa [alg_tmul] using mul_mem_left _ (aR p A (e i)) (iR_mem_JR_pow (A := A) (h i))
variable {S : Type} [CommRing S] [Algebra ℤ_[p] S] (l : I → A →ₗ[ℤ_[p]] S) (q : Ainf p →ₐ[ℤ_[p]] S)
def cT (i : I) : A ⊗[ℤ_[p]] Ainf p →+ S :=
  ((LinearMap.mul' ℤ_[p] S).comp (TensorProduct.map (l i) q.toLinearMap)).toAddMonoidHom
theorem cT_tmul_eq_mul (i a b) : cT l q i (a ⊗ₜ b) = l i a * q b := by simp [cT]
theorem cT_one_tmul_mul (i b x) : cT l q i ((1 ⊗ₜ b) * x) = q b * cT l q i x := by
  induction x with
  | add x y a b => simp [mul_add, a, b]
  | tmul a c => simp [cT_tmul_eq_mul]; ring
theorem cT_cE_of_dual_family (h : ∀ i j, l i (e j) = if j = i then 1 else 0) (i s) : cT l q i (cE e s) = q (s i) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g a b => simp [a, b]
  | single j z => simp [cE_single_eq_tmul, cT_tmul_eq_mul, h, Finsupp.single_apply, apply_ite q]
def IsContinuousCoordExtension (L : Ideal S) (G : AinfWithCoefficients p A →+ I → S) : Prop :=
  ∀ i n r x, r - algebraMap _ _ x ∈ CompletedAinfIdeal p A ^ n → G r i - cT l q i x ∈ L ^ n
theorem ex_G (L : Ideal S) [IsAdicComplete L S] (hL : ∀ b ∈ J0 p, q b ∈ L) : ∃ G, IsContinuousCoordExtension l q L G := by
  have : ∀ i n x, x ∈ TensorAinfIdeal p A ^ n → cT l q i x ∈ L ^ n := fun i n x hx => by
    rw [TensorAinfIdeal, ← Ideal.map_pow] at hx
    suffices ∀ y, cT l q i (x * y) ∈ L ^ n by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro y
      rw [Algebra.TensorProduct.includeRight_apply, cT_one_tmul_mul]
      exact mul_mem_right _ _ (map_mem_pow (q : Ainf p →+* S) hL hb)
    | zero => simp
    | add x y _ _ a b => intro z; rw [add_mul, map_add]; exact add_mem (a z) (b z)
    | smul c x _ a => intro z; rw [smul_eq_mul, mul_comm c, mul_assoc]; exact a _
  choose G hG using fun i => isCpl_algebraMap_JA_JR.ext_add L (cT l q i) (this i)
  exact ⟨AddMonoidHom.pi G, fun i => hG i⟩
variable {l q} {L : Ideal S} [IsAdicComplete L S] {G : AinfWithCoefficients p A →+ I → S} (hG : IsContinuousCoordExtension l q L G)
include hG
theorem IsContinuousCoordExtension.alg (x i) : G (algebraMap _ _ x) i = cT l q i x :=
  sub_eq_zero.1 (haus_eq L fun n => hG i n _ x (by simp))
theorem IsContinuousCoordExtension.mem {r n} (h : r ∈ CompletedAinfIdeal p A ^ n) (i) : G r i ∈ L ^ n := by
  simpa using hG i n r 0 (by simpa using h)
theorem IsContinuousCoordExtension.ext (F : AinfWithCoefficients p A →+ AinfWithCoefficients p A) (ψ : S →+ S) (hF : ∀ n r, r ∈ CompletedAinfIdeal p A ^ n → F r ∈ CompletedAinfIdeal p A ^ n)
    (hψ : ∀ n r, r ∈ L ^ n → ψ r ∈ L ^ n) (i)
    (h : ∀ a b, G (F (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] b))) i = ψ (l i a * q b)) (r) :
    G (F r) i = ψ (G r i) := by
  have h' : ∀ x : A ⊗[ℤ_[p]] Ainf p, G (F (algebraMap _ _ x)) i = ψ (G (algebraMap _ _ x) i) := fun x => by
    induction x with
    | add x y a b => simp only [map_add, Pi.add_apply, a, b]
    | tmul a b => rw [h, hG.alg, cT_tmul_eq_mul]
  refine sub_eq_zero.1 (haus_eq L fun n => ?_)
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r n
  have := sub_mem (hG.mem (hF _ _ hx) i) (hψ _ _ (hG.mem hx i))
  simpa only [map_sub, Pi.sub_apply, h', sub_sub_sub_cancel_right] using this
theorem IsContinuousCoordExtension.lin (b r i) : G (iR p A b * r) i = q b * G r i :=
  hG.ext (AddMonoidHom.mulLeft (iR p A b)) (AddMonoidHom.mulLeft (q b))
    (fun _ _ => mul_mem_left _ _) (fun _ _ => mul_mem_left _ _) i (fun a c => by
      have := hG.alg (a ⊗ₜ (b * c)) i
      rw [alg_tmul, cT_tmul_eq_mul, map_mul (iR p A), map_mul q] at this
      simp only [AddMonoidHom.coe_mulLeft, alg_tmul]
      rw [mul_left_comm, this, mul_left_comm]) r
theorem IsContinuousCoordExtension.mor (m : Mor p A A) (hm : m.x = AlgHom.id _ _) (ψ : S →+* S) (hψ : ∀ r ∈ L, ψ r ∈ L)
    (h1 : ∀ i a, ψ (l i a) = l i a) (h2 : ∀ b, q (m.f b) = ψ (q b)) (r i) : G (m.R r) i = ψ (G r i) :=
  hG.ext m.R.toAddMonoidHom ψ.toAddMonoidHom (fun _ _ => m.R_mem) (fun _ _ => map_mem_pow ψ hψ) i
    (fun a c => by
      change G (m.R _) i = ψ _
      rw [m.R_tmul, hG.alg, cT_tmul_eq_mul, hm, map_mul, h1, h2]; rfl) r
theorem IsContinuousCoordExtension.surj (h : ∀ i j, l i (e j) = if j = i then 1 else 0) (hL : ∀ b ∈ J0 p, q b ∈ L)
    (b : I → Ainf p) (hb : ∀ k, {i | b i ∉ J0 p ^ k}.Finite) : ∃ r, ∀ i, G r i = q (b i) := by
  let s : ℕ → I →₀ Ainf p := fun k => Finsupp.onFinset (hb k).toFinset
    (fun i => if b i ∈ J0 p ^ k then 0 else b i) fun i hi => by
      by_contra h; simp at h; simp [h] at hi
  have hs : ∀ k i, b i - s k i ∈ J0 p ^ k := fun k i => by
    by_cases h : b i ∈ J0 p ^ k <;> simp [s, h]
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  obtain ⟨r, hr⟩ := prec_seq (CompletedAinfIdeal p A) (fun k => algebraMap _ _ (cE e (s k))) fun k => by
    rw [← map_sub, ← map_sub]
    refine algebraMap_cE_mem_JR_pow e fun i => ?_
    simpa using sub_mem (hs k i) (pow_le_pow_right k.le_succ (hs (k + 1) i))
  refine ⟨r, fun i => sub_eq_zero.1 (haus_eq L fun n => ?_)⟩
  have h1 := hG i n r _ (hr n)
  rw [cT_cE_of_dual_family e l q h] at h1
  simpa using sub_mem h1 (map_mem_pow (q : Ainf p →+* S) hL (hs n i))
end

end
end PadicHodge
end
section

open Ideal
open scoped TensorProduct Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem A_Reg {b : Ainf p} (h : c0 b ≠ 0) : Reg (p : Ainf p) b :=
  ⟨fun _ e => (mul_eq_zero.1 e).resolve_left p_ne_A, fun x e => by
    rw [p_dvd_iff] at e ⊢
    rw [map_mul] at e
    exact (mul_eq_zero.1 e).resolve_left h⟩
theorem c0_xi_ne : c0 (xi p) ≠ 0 := by rw [c0_xi, neg_ne_zero]; exact pFlat_ne_zero₇
theorem p_mul_J {k : ℕ} {x : Ainf p} (h : p * x ∈ J0 p ^ (k + 1)) : x ∈ J0 p ^ k := by
  rw [J0_xi] at h ⊢; exact (A_Reg c0_xi_ne).mem _ _ h
theorem p_pow_mul_J {k n : ℕ} {x : Ainf p} (h : p ^ n * x ∈ J0 p ^ (k + n)) : x ∈ J0 p ^ k := by
  rw [J0_xi] at h ⊢; exact (A_Reg c0_xi_ne).mem_pow _ _ _ h
theorem mul_J {β : Ainf p} (h : c0 β ≠ 0) (k : ℕ) : ∃ k', ∀ x, β * x ∈ J0 p ^ k' → x ∈ J0 p ^ k := by
  obtain ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ h
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨k', ih⟩ := ih
    refine ⟨1 + (N + (k' + 1 + (k + 1))), fun x hx => ?_⟩
    have h1 : pb p ^ _ ∣ c0 (β * x) := J_coeff hx 0 one_pos
    rw [map_mul, pow_add] at h1
    obtain ⟨y, x', rfl⟩ := step_div (x := tm (pb p) ^ (k' + 1 + (k + 1))) (a := x) (by
      rw [map_pow, coeffZero_teichmuller]
      exact (mul_dvd_mul_iff_left h).1 ((mul_dvd_mul_right hN _).trans h1))
    have h2 : ∀ j, j ≤ k' + 1 + (k + 1) → tm (pb p) ^ (k' + 1 + (k + 1)) * y ∈ J0 p ^ j := fun j hj =>
      mul_mem_right _ _ (pow_le_pow_right hj (pow_mem_pow tm_pb_mem_J0 _))
    refine add_mem (h2 _ (by omega)) ?_
    rw [pow_succ']
    refine mul_mem_mul p_mem_J (ih _ (p_mul_J ?_))
    have := sub_mem (pow_le_pow_right (by omega) hx) (mul_mem_left _ β (h2 (k' + 1) (by omega)))
    convert this using 1; ring
theorem one_notMem_J : (1 : Ainf p) ∉ J0 p := fun h => by
  have := (tilt_dvd_iff_nF_le _ _).1 ((mem_J _).1 h)
  rw [map_one, tiltNorm_one₃, tiltNorm_pFlat₄] at this
  exact absurd norm_p_lt (not_lt.2 this)
theorem p_pow_dvd_of_mul_mem_ainfIdeal_pow {β : Ainf p} {c : ℕ} (hβ : β ∉ J0 p ^ (c + 1)) (k : ℕ) (z : ℤ_[p])
    (h : β * algebraMap _ _ z ∈ J0 p ^ (k + c)) : (p : ℤ_[p]) ^ k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    by_cases hz : IsUnit z
    · exact absurd (pow_le_pow_right (by omega) ((mul_unit_mem_iff_mem _ (hz.map _)).1 h)) hβ
    obtain ⟨w, rfl⟩ : (p : ℤ_[p]) ∣ z := by
      rwa [← mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih w (p_mul_J ?_))
    rw [map_mul, map_natCast, mul_left_comm] at h
    rwa [add_right_comm] at h
theorem p_pow_dvd_of_algebraMap_mem_ainfIdeal_pow {k : ℕ} {z : ℤ_[p]} (h : algebraMap _ (Ainf p) z ∈ J0 p ^ k) : (p : ℤ_[p]) ^ k ∣ z :=
  p_pow_dvd_of_mul_mem_ainfIdeal_pow (β := 1) (c := 0) (by simpa using one_notMem_J) k z (by simpa using h)
theorem aR_alg (z : ℤ_[p]) : aR p A (algebraMap _ _ z) = iR p A (algebraMap _ _ z) := by
  simp only [aR, iR, RingHom.comp_apply]
  congr 1
  exact (IsScalarTower.algebraMap_apply ℤ_[p] A _ z).symm.trans (AlgHom.commutes _ z).symm
theorem coeffToCompletedAinf_eq_tmul_one (a : A) : aR p A a = algebraMap _ _ (a ⊗ₜ[ℤ_[p]] (1 : Ainf p)) := by simp [alg_tmul]

theorem coord_ex (hA : Coef p A) : (∃ (I : Type) (e : I → A) (c : AinfWithCoefficients p A →+ I → Ainf p),
    T.IsCoord p A e c ∧ ∀ k a, (∀ i z, c (aR p A a) i = algebraMap _ _ z → (p : ℤ_[p]) ^ k ∣ z) →
      (p : A) ^ k ∣ a) := by
  obtain ⟨I, e, lam, h1, h2⟩ := ex_coord hA
  have := A_complete (p := p)
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  let l : I → A →ₗ[ℤ_[p]] Ainf p := fun i => (Algebra.linearMap _ _).comp (lam i)
  have hl : ∀ i j, l i (e j) = if j = i then 1 else 0 := fun i j => by
    simp [l, h1, apply_ite (algebraMap ℤ_[p] (Ainf p))]
  obtain ⟨G, hG⟩ := ex_G l (AlgHom.id _ _) (J0 p) fun _ h => h
  have D : ∀ r k, ∃ s, r - algebraMap _ _ (cE e s) ∈ CompletedAinfIdeal p A ^ k ∧ ∀ i, G r i - s i ∈ J0 p ^ k := by
    intro r k
    obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r k
    obtain ⟨s, y, rfl⟩ := exists_eq_cE_add_tmul_mul e _ (h2 k) x
    have h : r - algebraMap _ _ (cE e s) ∈ CompletedAinfIdeal p A ^ k := by
      rw [map_add, map_mul, alg_tmul, map_one, mul_one, map_pow, map_natCast] at hx
      convert add_mem hx (mul_mem_right (algebraMap _ _ y) _ (pow_mem_pow p_mem_completedAinfIdeal k)) using 1; ring
    exact ⟨s, h, fun i => by simpa [cT_cE_of_dual_family e l _ hl] using hG i k r _ h⟩
  have mem : ∀ r k, r ∈ CompletedAinfIdeal p A ^ k ↔ ∀ i, G r i ∈ J0 p ^ k := fun r k => ⟨hG.mem, fun h => by
    obtain ⟨s, a, b⟩ := D r k
    convert add_mem a (algebraMap_cE_mem_JR_pow e (s := s) fun i => by simpa using sub_mem (h i) (b i)) using 1; ring⟩
  have inj : Function.Injective G := (injective_iff_map_eq_zero G).2 fun r h =>
    haus_eq (CompletedAinfIdeal p A) fun k => (mem r k).2 fun i => by simp [h]
  have Ga : ∀ a i, G (aR p A a) i = algebraMap _ _ (lam i a) := fun a i => by
    rw [coeffToCompletedAinf_eq_tmul_one, hG.alg, cT_tmul_eq_mul]; simp [l]
  have lL : ∀ i f, lam i (Finsupp.linearCombination ℤ_[p] e f) = f i := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z => simp [h1, Finsupp.single_apply]
  have lp : ∀ {k a} i, (p : A) ^ k ∣ a → (p : ℤ_[p]) ^ k ∣ lam i a := by
    rintro k _ i ⟨c, rfl⟩
    exact ⟨lam i c, by rw [← smul_eq_mul ((p : ℤ_[p]) ^ k), ← map_smul]; simp [Algebra.smul_def]⟩
  have Lp : ∀ {k} {f : I →₀ ℤ_[p]}, (∀ i, (p : ℤ_[p]) ^ k ∣ f i) →
      (p : A) ^ k ∣ Finsupp.linearCombination ℤ_[p] e f := fun h => by
    rw [Finsupp.linearCombination_apply]
    exact Finset.dvd_sum fun i _ => by
      simp only [Algebra.smul_def]; exact Dvd.dvd.mul_right (by simpa using map_dvd (algebraMap _ A) (h i)) _
  refine ⟨I, e, G, ⟨inj, hG.lin, fun m hm => hG.mor m hm m.f m.hf (fun i a => m.f.commutes _)
    fun _ => rfl, fun r k => ?_, fun b hb => (hG.surj e hl (fun _ h => h) b hb).imp fun _ => funext,
    fun i => ?_, fun r => ⟨fun h => ?_, ?_⟩, mem⟩, fun k a h => ?_⟩
  · obtain ⟨s, -, hs⟩ := D r k
    refine s.support.finite_toSet.subset fun i hi => ?_
    by_contra h
    exact hi (by simpa [Finsupp.notMem_support_iff.1 h] using hs i)
  · funext j
    rw [Ga, h1, Pi.single_apply]; simp [apply_ite (algebraMap ℤ_[p] (Ainf p)), eq_comm]
  · choose z hz using h
    have H : ∀ k, ∃ f : I →₀ ℤ_[p], ∀ i, (p : ℤ_[p]) ^ k ∣ z i - f i := fun k => by
      obtain ⟨s, -, hs⟩ := D r k
      refine ⟨Finsupp.onFinset s.support (fun i => if i ∈ s.support then z i else 0)
        fun i hi => by by_contra h; simp only [h, if_false, ne_eq, not_true] at hi, fun i => ?_⟩
      by_cases h : i ∈ s.support
      · simp only [Finsupp.onFinset_apply, h, if_true, sub_self, dvd_zero]
      · simp only [Finsupp.onFinset_apply, h, if_false, sub_zero]
        exact p_pow_dvd_of_algebraMap_mem_ainfIdeal_pow (by simpa [Finsupp.notMem_support_iff.1 h, hz] using hs i)
    choose f hf using H
    have := hA.2
    have := padicInt_isAdicComplete_span_p (p := p)
    obtain ⟨a, ha⟩ := prec_dvd (p : A) (fun k => Finsupp.linearCombination ℤ_[p] e (f k)) fun k => by
      rw [← map_sub]
      exact Lp fun i => by simpa using dvd_sub (hf k i) ((pow_dvd_pow _ k.le_succ).trans (hf _ i))
    refine ⟨a, inj (funext fun i => ?_)⟩
    rw [hz, Ga]
    refine congrArg _ (sub_eq_zero.1 (haus_dvd (p : ℤ_[p]) fun k => ?_))
    simpa [lL] using dvd_sub (hf k i) (lp i (ha k))
  · rintro ⟨a, rfl⟩ i
    exact ⟨_, Ga a i⟩
  · obtain ⟨f, hf⟩ := h2 k a
    simpa using dvd_add hf (Lp (f := f) fun i => by
      simpa [lL] using dvd_sub (h i _ (Ga a i)) (lp i hf))
theorem T.IsCoord.dvd {I : Type} {e : I → A} {c : AinfWithCoefficients p A →+ I → Ainf p} (h : T.IsCoord p A e c)
    {β : Ainf p} (hβ : ∀ k, ∃ k', ∀ x, β * x ∈ J0 p ^ k' → x ∈ J0 p ^ k) (r : AinfWithCoefficients p A) :
    iR p A β ∣ r ↔ ∀ i, β ∣ c r i := by
  refine ⟨by rintro ⟨s, rfl⟩ i; rw [h.lin]; exact dvd_mul_right _ _, fun H => ?_⟩
  choose b hb using H
  obtain ⟨s, rfl⟩ := h.surj b fun k => by
    obtain ⟨k', hk⟩ := hβ k
    exact (h.null r k').subset fun i hi e => hi (hk _ (hb i ▸ e))
  exact ⟨s, h.inj (funext fun i => by rw [h.lin, hb])⟩
theorem R_Reg (hA : Coef p A) {β : Ainf p} (hβ : c0 β ≠ 0) : Reg (p : AinfWithCoefficients p A) (iR p A β) := by
  obtain ⟨I, e, c, h, -⟩ := coord_ex hA
  have d := h.dvd (β := p) fun k => ⟨k + 1, fun _ => p_mul_J⟩
  rw [map_natCast] at d
  refine ⟨fun x hx => h.inj (funext fun i => ?_), fun x hx => (d x).2 fun i => (A_Reg hβ).reg _ ?_⟩
  · have := h.lin p x i
    rw [map_natCast, hx, map_zero] at this
    rw [map_zero]
    exact (A_Reg hβ).nzd _ this.symm
  · rw [← h.lin]; exact (d _).1 hx i
theorem JR_eq_span_p_sup_span_xi : CompletedAinfIdeal p A = span {(p : AinfWithCoefficients p A)} ⊔ span {iR p A (xi p)} := by
  simp [CompletedAinfIdeal, J0_xi, Ideal.map_sup, map_span]
theorem mem_completedAinfIdeal_pow_of_p_pow_mul_mem (hA : Coef p A) {k n : ℕ} {x : AinfWithCoefficients p A} (h : p ^ n * x ∈ CompletedAinfIdeal p A ^ (k + n)) :
    x ∈ CompletedAinfIdeal p A ^ k := by
  rw [JR_eq_span_p_sup_span_xi] at h ⊢; exact (R_Reg hA c0_xi_ne).mem_pow _ _ _ h
theorem coeffToCompletedAinf_injective (hA : Coef p A) : Function.Injective (aR p A) := by
  obtain ⟨I, e, c, h, h'⟩ := coord_ex hA
  have := hA.2
  refine (injective_iff_map_eq_zero _).2 fun a ha => haus_dvd (p : A) fun k => h' k a fun i z hz => ?_
  rw [ha, map_zero] at hz
  exact p_pow_dvd_of_algebraMap_mem_ainfIdeal_pow (by rw [← hz]; exact zero_mem _)
theorem algebraMap_integerTilt_eq_castHom_toZMod (z : ℤ_[p]) : algebraMap _ (Fl p) z = ZMod.castHom (dvd_refl p) _ (PadicInt.toZMod z) :=
  RingHom.congr_fun (padicInt_ringHom_ext_of_separated (fun x h => by simpa using h 1) _
    ((ZMod.castHom (dvd_refl p) (Fl p)).comp PadicInt.toZMod)) z
theorem exists_completedAinf_tilt_coordinates (hA : Coef p A) (ϖ : A) (hϖ : ϖ ∣ p) :
    ∃ (I : Type) (c : AinfWithCoefficients p A →+ I → Fl p), T.IsCoordW p A ϖ c := by
  obtain ⟨I, e, lam, h0, h1, h2, h3⟩ := ex_basis ϖ hϖ
  have := tilt_isAdicComplete_span_pb (p := p)
  have := (isCpl_algebraMap_JA_JR (p := p) (A := A)).complete
  let l : I → A →ₗ[ℤ_[p]] Fl p := fun i => ⟨⟨fun a => ZMod.castHom (dvd_refl p) _ (lam i a), by simp⟩,
    fun z a => by simp only [h1, map_mul, Algebra.smul_def z (_ : Fl p), algebraMap_integerTilt_eq_castHom_toZMod, RingHom.id_apply]⟩
  have hl : ∀ i j, l i (e j) = if j = i then 1 else 0 := fun i j => by
    change ZMod.castHom (dvd_refl p) (Fl p) (lam i (e j)) = _
    rw [h2]; split_ifs <;> simp
  let q : Ainf p →ₐ[ℤ_[p]] Fl p := ⟨c0, fun _ => rfl⟩
  have hq : ∀ b ∈ J0 p, q b ∈ span {pb p} := fun b hb => mem_span_singleton.2 ((mem_J b).1 hb)
  obtain ⟨G, hG⟩ := ex_G l q (span {pb p}) hq
  have G0 : ∀ r i, G (aR p A ϖ * r) i = 0 := fun r i =>
    hG.ext (AddMonoidHom.mulLeft (aR p A ϖ)) 0 (fun _ _ => mul_mem_left _ _) (by simp) i (fun a b => by
      have := hG.alg ((ϖ * a) ⊗ₜ b) i
      rw [alg_tmul, cT_tmul_eq_mul, map_mul (aR p A), show l i (ϖ * a) = 0 from
        (congrArg (ZMod.castHom (dvd_refl p) (Fl p)) (h0 i a)).trans (map_zero _)] at this
      simpa [alg_tmul, mul_assoc] using this) r
  have D : ∀ r k, ∃ s y, r - algebraMap _ _ (cE e s) - aR p A ϖ * y ∈ CompletedAinfIdeal p A ^ k ∧
      ∀ i, pb p ^ k ∣ G r i - c0 (s i) := by
    intro r k
    obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r k
    obtain ⟨s, y, rfl⟩ := exists_eq_cE_add_tmul_mul e _ h3 x
    rw [map_add, map_mul, ← coeffToCompletedAinf_eq_tmul_one, ← sub_sub] at hx
    refine ⟨s, _, hx, fun i => ?_⟩
    have := hG.mem hx i
    rwa [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, G0, sub_zero, hG.alg, cT_cE_of_dual_family e l q hl, mem_span_singleton_pow_iff_pow_dvd] at this
  have null : ∀ r k, {i | ¬ pb p ^ k ∣ G r i}.Finite := fun r k => by
    obtain ⟨s, -, -, hs⟩ := D r k
    refine s.support.finite_toSet.subset fun i hi => ?_
    by_contra h
    exact hi (by simpa [Finsupp.notMem_support_iff.1 h] using hs i)
  have tmJ : ∀ {k x}, pb p ^ k ∣ x → tm x ∈ J0 p ^ k := by
    rintro k _ ⟨y, rfl⟩
    rw [tiltTeichmuller_mul, tiltTeichmuller_pow]; exact mul_mem_right _ _ (pow_mem_pow tm_pb_mem_J0 _)
  have ker : ∀ r, G r = 0 ↔ aR p A ϖ ∣ r := fun r => ⟨fun h => ?_, by
    rintro ⟨s, rfl⟩; exact funext (G0 s)⟩
  swap
  · obtain ⟨ϖ', hϖ'⟩ := hϖ
    have hp : (p : AinfWithCoefficients p A) = aR p A ϖ * aR p A ϖ' := by rw [← map_mul, ← hϖ', map_natCast]
    refine closed_of (CompletedAinfIdeal p A) _ 1 (fun k x hx => mem_completedAinfIdeal_pow_of_p_pow_mul_mem hA (n := 1) ?_) r fun k => ?_
    · rw [pow_one, hp, mul_right_comm]; exact mul_mem_right _ _ hx
    obtain ⟨s, y, a, b⟩ := D r k
    choose w hw using fun i => split_p (s i)
    let w' : I →₀ Ainf p := Finsupp.onFinset s.support w fun i hi => by
      by_contra h
      have := hw i
      rw [Finsupp.notMem_support_iff.1 h, map_zero, tm, WittVector.teichmuller_zero, zero_add] at this
      exact hi ((A_Reg c0_xi_ne).nzd _ this.symm)
    refine ⟨y + aR p A ϖ' * algebraMap _ _ (cE e w'), ?_⟩
    have := add_mem a (algebraMap_cE_mem_JR_pow e (s := s - p • w') (k := k) fun i => by
      rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, hw i, Finsupp.onFinset_apply,
        add_sub_cancel_right]
      exact tmJ (by simpa [h] using b i))
    rw [map_sub, map_nsmul, map_sub, map_nsmul, nsmul_eq_mul, hp] at this
    convert this using 1; ring
  refine ⟨I, G, ker, hG.lin, hG.mor (mφ p A) rfl (frobenius _ p) (fun r h => pow_mem_of_mem _ h _
    (Fact.out : p.Prime).pos) (fun i a => ?_) fun _ => rfl, null, fun b hb => ?_, fun r h => ?_⟩
  · exact RingHom.congr_fun (RingHom.ext_zmod ((frobenius (Fl p) p).comp (ZMod.castHom (dvd_refl p) (Fl p)))
      (ZMod.castHom (dvd_refl p) (Fl p))) _
  · obtain ⟨r, hr⟩ := hG.surj e hl hq (fun i => tm (b i)) fun k =>
      (hb k).subset fun i hi e => hi (tmJ e)
    exact ⟨r, funext fun i => (hr i).trans (coeffZero_teichmuller _)⟩
  · choose z hz using fun i => fix_dom (h i)
    let s : I →₀ ℕ := Finsupp.onFinset (null r 1).toFinset (fun i => (z i).val) fun i hi => by
      have hu := (IsUnit.mk0 (z i) fun h => hi (by simp [h])).map (ZMod.castHom (dvd_refl p) (Fl p))
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, pb_pow_dvd_iff_nF_le, ← hz, (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 hu]
      simpa using norm_p_lt
    refine ⟨s.sum fun i n => n • e i, (ker _).1 (funext fun i => ?_)⟩
    have : ∀ s : I →₀ ℕ, G (aR p A (s.sum fun i n => n • e i)) i = s i := fun s => by
      induction s using Finsupp.induction_linear with
      | zero => simp
      | add f g a b => rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), map_add, map_add, Pi.add_apply, a, b]; simp
      | single j n =>
        rw [Finsupp.sum_single_index (by simp), map_nsmul, map_nsmul, Pi.smul_apply, coeffToCompletedAinf_eq_tmul_one, hG.alg,
          cT_tmul_eq_mul, hl]
        simp [Finsupp.single_apply]
    rw [map_sub, Pi.sub_apply, this, ← hz]
    simp [s]

theorem coord : T.Coord p := fun A _ _ hA =>
  { ex := let ⟨I, e, c, h, _⟩ := coord_ex hA; ⟨I, e, c, h⟩
    exW := fun ϖ h _ => exists_completedAinf_tilt_coordinates hA ϖ h
    complete := isCpl_algebraMap_JA_JR.complete
    dense := isCpl_algebraMap_JA_JR.dense
    inj := coeffToCompletedAinf_injective hA
    alg := aR_alg }

end
end PadicHodge
end
section

open Ideal
open scoped TensorProduct Classical

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem pigeonE (u : ℕ → OE E) {ε : ℝ} (hε : 0 < ε) : ∃ m n, m < n ∧ ‖(u m : Qp p) - u n‖ < ε := by
  have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹_›
  have := FiniteDimensional.proper ℚ_[p] E.toSubmodule
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := 0) (r := 1))
    (x := fun n => (⟨u n, (u n).2.1⟩ : E.toSubmodule)) fun n => mem_closedBall_zero_iff.2 (u n).2.2
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
  have := hN N le_rfl (N + 1) N.le_succ
  rw [dist_eq_norm] at this
  exact ⟨φ N, φ (N + 1), hφ N.lt_succ_self, this⟩
theorem npQ : ‖(p : Qp p)‖ = ‖(p : ℂ_[p])‖ := by rw [← PadicComplex.norm_extends]; simp
omit [FiniteDimensional ℚ_[p] E] in
theorem p_pow_dvd_integers_iff_norm_le (n : ℕ) (x : OE E) : (p : OE E) ^ n ∣ x ↔ ‖(x : Qp p)‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp : 0 < ‖(p : ℂ_[p])‖ ^ n := pow_pos norm_p_padicComplex_pos n
  have h0 : (p : Qp p) ^ n ≠ 0 := by rw [← norm_pos_iff, norm_pow, npQ]; exact hp
  constructor
  · rintro ⟨a, rfl⟩
    push_cast
    rw [norm_mul, norm_pow, npQ]
    exact mul_le_of_le_one_right hp.le a.2.2
  · intro h
    refine ⟨⟨x / p ^ n, div_mem x.2.1 (pow_mem (natCast_mem _ _) _), ?_⟩, Subtype.ext ?_⟩
    · rwa [norm_div, norm_pow, npQ, div_le_one hp]
    · push_cast
      exact (mul_div_cancel₀ _ h0).symm
theorem integers_isCoefficientRing : Coef p (OE E) := by
  refine ⟨fun a h => (mul_eq_zero.1 h).resolve_left (by
    exact_mod_cast (Fact.out : p.Prime).ne_zero), complete_of _ (fun x hx => ?_) fun x hx => ?_⟩
  · simp only [mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integers_iff_norm_le] at hx
    have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) hx
    exact Subtype.ext (norm_le_zero_iff.1 this)
  · simp only [mem_span_singleton_pow_iff_pow_dvd, p_pow_dvd_integers_iff_norm_le] at hx ⊢
    have hc : CauchySeq fun n => (x n : Qp p) :=
      cauchySeq_of_le_tendsto_0' (fun n => ‖(p : ℂ_[p])‖ ^ n)
        (fun n m h => by rw [dist_eq_norm]; exact_mod_cast hx n m h)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt)
    have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹_›
    obtain ⟨L, hE, hL⟩ := cauchySeq_tendsto_of_isComplete E.toSubmodule.complete_of_finiteDimensional
      (fun n => (x n).2.1) hc
    refine ⟨⟨L, hE, le_of_tendsto' hL.norm fun n => (x n).2.2⟩, fun n => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds (x := (x n : Qp p))).sub hL).norm ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact_mod_cast hx n m hm
theorem ex_unif : ∃ ϖ, IsUnif E ϖ := by
  by_contra h
  have h1 : ∀ a : {a : OE E // ‖(p : ℂ_[p])‖ ≤ ‖(a : Qp p)‖ ∧ ‖(a : Qp p)‖ < 1},
      ∃ b : {a : OE E // ‖(p : ℂ_[p])‖ ≤ ‖(a : Qp p)‖ ∧ ‖(a : Qp p)‖ < 1}, ‖(a : Qp p)‖ < ‖(b : Qp p)‖ := by
    rintro ⟨a, h1, h2⟩
    by_contra h3
    refine h ⟨a, a.2.1, norm_pos_iff.1 (norm_p_padicComplex_pos.trans_le h1), h2, fun b hb hb' => ?_⟩
    by_contra h4
    exact h3 ⟨⟨⟨b, hb, hb'.le⟩, h1.trans (not_le.1 h4).le, hb'⟩, not_le.1 h4⟩
  choose f hf using h1
  let a0 : {a : OE E // ‖(p : ℂ_[p])‖ ≤ ‖(a : Qp p)‖ ∧ ‖(a : Qp p)‖ < 1} :=
    ⟨p, by simp [npQ], by simpa [npQ] using norm_p_lt⟩
  have hm : StrictMono fun n => ‖((f^[n] a0).1 : Qp p)‖ := strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply']; exact hf _
  obtain ⟨m, n, hmn, e⟩ := pigeonE E (fun n => (f^[n] a0).1) (norm_p_padicComplex_pos (p := p))
  have h2 := IsUltrametricDist.norm_add_le_max ((f^[m] a0).1 : Qp p) (-((f^[m] a0).1 - (f^[n] a0).1))
  rw [norm_neg, neg_sub, add_sub_cancel, max_eq_left (e.le.trans (f^[m] a0).2.1)] at h2
  exact absurd (hm hmn) (not_lt.2 h2)
theorem integersTensorAinf_to_completedAinf_bijective : Function.Bijective (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) := by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (integers_isCoefficientRing E)
  have : Finite I := by
    by_contra hI
    rw [not_finite_iff_infinite] at hI
    let u := Infinite.natEmbedding I
    obtain ⟨m, n, hmn, h1⟩ := pigeonE E (fun n => e (u n)) (norm_p_padicComplex_pos (p := p))
    obtain ⟨d, hd⟩ := (p_pow_dvd_integers_iff_norm_le E 1 (e (u m) - e (u n))).2 (by simpa using h1.le)
    have h2 := h.lin p (aR p _ d) (u m)
    rw [map_natCast, ← map_natCast (aR p (OE E)), ← map_mul, ← pow_one (p : OE E), ← hd, map_sub, map_sub,
      h.base, h.base, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (u.injective.ne hmn.ne),
      sub_zero] at h2
    exact one_notMem_J (h2 ▸ mul_mem_right _ _ p_mem_J)
  have h1 : ∀ s, c (algebraMap _ _ (cE e s)) = s := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z =>
      funext i
      rw [cE_single_eq_tmul, alg_tmul, mul_comm, h.lin, h.base]
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h2 : ∀ r, ∃ s, r = algebraMap _ _ (cE e s) := fun r =>
    ⟨Finsupp.equivFunOnFinite.symm (c r), h.inj (by rw [h1]; rfl)⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun r => let ⟨s, hs⟩ := h2 r; ⟨_, hs.symm⟩⟩
  obtain ⟨s, y, rfl⟩ := exists_eq_cE_add_tmul_mul e 0 (fun a => by
    choose z hz using (h.coef (aR p _ a)).2 ⟨a, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm z, ?_⟩
    rw [zero_dvd_iff, sub_eq_zero]
    refine coeffToCompletedAinf_injective (integers_isCoefficientRing E) (h.inj (funext fun i => ?_))
    have : ∀ f : I →₀ ℤ_[p], c (aR p _ (Finsupp.linearCombination ℤ_[p] e f)) i = algebraMap _ _ (f i) := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g a b => simp [a, b]
      | single j z =>
        rw [Finsupp.linearCombination_single, Algebra.smul_def, map_mul, aR_alg, h.lin, h.base]
        simp [Finsupp.single_apply, Pi.single_apply, eq_comm, apply_ite (algebraMap ℤ_[p] (Ainf p))]
    rw [this, hz]; rfl) x
  simp only [TensorProduct.zero_tmul, zero_mul, add_zero] at hx ⊢
  have := h1 s
  rw [hx, map_zero] at this
  rw [show s = 0 from DFunLike.coe_injective this.symm, map_zero]

theorem nat_fin : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → Coef p (OE E) ∧
    Function.Bijective (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) ∧ ∃ ϖ, IsUnif E ϖ :=
  fun E _ => ⟨integers_isCoefficientRing E, integersTensorAinf_to_completedAinf_bijective E, ex_unif E⟩

end
end PadicHodge
end
section

open Ideal

namespace PadicHodge
noncomputable section
section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
theorem sup_pow_dec {a b x : R} {k : ℕ} (h : x ∈ (span {a} ⊔ span {b}) ^ (k + 1)) :
    ∃ y, ∃ z ∈ (span {a} ⊔ span {b}) ^ k, x = a ^ (k + 1) * y + b * z := by
  induction k generalizing x with
  | zero =>
    rw [zero_add, pow_one, ← span_insert, mem_span_pair] at h
    obtain ⟨y, z, rfl⟩ := h
    exact ⟨y, z, by simp, by ring⟩
  | succ k ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun u hu v hv => ?_) ?_
    · obtain ⟨y, z, hz, rfl⟩ := ih hu
      have hv' := hv
      rw [← span_insert, mem_span_pair] at hv'
      obtain ⟨c, d, e⟩ := hv'
      refine ⟨y * c, a ^ (k + 1) * (y * d) + z * v, add_mem (mul_mem_right _ _ (pow_mem_pow
        (mem_sup_left (mem_span_singleton_self a)) _)) (by rw [pow_succ]; exact mul_mem_mul hz hv), ?_⟩
      linear_combination -(a ^ (k + 1) * y) * e
    · rintro _ _ ⟨y, z, hz, rfl⟩ ⟨y', z', hz', rfl⟩
      exact ⟨y + y', z + z', add_mem hz hz', by ring⟩
theorem Reg.key {a b : R} (h : Reg a b) (h' : Reg b a) (m n : ℕ) (j w : R)
    (hj : j ∈ (span {a} ⊔ span {b}) ^ n)
    (e : a ^ m * j - b ^ (n + 1) * w ∈ (span {a} ⊔ span {b}) ^ (n + m + 1)) :
    j ∈ (span {a} ⊔ span {b}) ^ (n + 1) := by
  have ha : a ∈ span {a} ⊔ span {b} := mem_sup_left (mem_span_singleton_self a)
  have hb : b ∈ span {a} ⊔ span {b} := mem_sup_right (mem_span_singleton_self b)
  have z : ∀ m j w, a ^ m * j - b * w ∈ (span {a} ⊔ span {b}) ^ (m + 1) → j ∈ span {a} ⊔ span {b} := by
    intro m j w e
    obtain ⟨y, z, -, e⟩ := sup_pow_dec e
    obtain ⟨c, hc⟩ := h'.reg_pow m (j - a * y) ⟨w + z, by linear_combination e⟩
    rw [sub_eq_iff_eq_add.1 hc]
    exact add_mem (mul_mem_right _ _ hb) (mul_mem_right _ _ ha)
  induction n generalizing j w with
  | zero => simpa using z m j w (by simpa using e)
  | succ n ih =>
    obtain ⟨y, u, hu, rfl⟩ := sup_pow_dec hj
    have h1 := z (n + 1 + m) y (b ^ (n + 1) * w - a ^ m * u) (by convert e using 1; ring)
    have h2 : a ^ (n + 1) * y ∈ (span {a} ⊔ span {b}) ^ (n + 1 + 1) := by
      rw [pow_succ _ (n + 1)]; exact mul_mem_mul (pow_mem_pow ha _) h1
    refine add_mem h2 ?_
    rw [pow_succ']
    refine mul_mem_mul hb (ih u w hu ?_)
    rw [sup_comm]
    refine h'.mem _ _ ?_
    rw [sup_comm]
    have h3 : a ^ m * (a ^ (n + 1) * y) ∈ (span {a} ⊔ span {b}) ^ (m + (n + 1 + 1)) := by
      rw [pow_add]; exact mul_mem_mul (pow_mem_pow ha _) h2
    convert sub_mem e (by convert h3 using 2; ring) using 2 <;> ring
theorem ext_ring (f : R →+* S) (a : S) (g : R →+* T) (b : T) [IsAdicComplete (span {b}) T]
    (hd : ∀ s n, ∃ r, a ^ n ∣ s - f r) (hg : ∀ n r, a ^ n ∣ f r → b ^ n ∣ g r) :
    ∃ G : S →+* T, ∀ n s r, a ^ n ∣ s - f r → b ^ n ∣ G s - g r := by
  have c : ∀ {n s r r'}, a ^ n ∣ s - f r → a ^ n ∣ s - f r' → b ^ n ∣ g r' - g r := fun x y => by
    rw [← map_sub]
    exact hg _ _ (by simpa using dvd_sub x y)
  have : ∀ s, ∃ t, ∀ n r, a ^ n ∣ s - f r → b ^ n ∣ t - g r := fun s => by
    choose r hr using hd s
    obtain ⟨t, ht⟩ := prec_dvd b (fun n => g (r n)) fun n =>
      c (hr n) ((pow_dvd_pow _ n.le_succ).trans (hr (n + 1)))
    exact ⟨t, fun n r' e => by simpa using dvd_add (ht n) (c e (hr n))⟩
  choose G hG using this
  have u : ∀ s t, (∀ n, ∃ r, a ^ n ∣ s - f r ∧ b ^ n ∣ t - g r) → G s = t := fun s t h =>
    sub_eq_zero.1 (haus_dvd b fun n => by
      obtain ⟨r, x, y⟩ := h n
      simpa using dvd_sub (hG s n r x) y)
  refine ⟨⟨⟨⟨G, u _ _ fun n => ⟨1, by simp⟩⟩, fun x y => u _ _ fun n => ?_⟩, u _ _ fun n => ⟨0, by simp⟩,
    fun x y => u _ _ fun n => ?_⟩, fun n s r => hG s n r⟩
  all_goals
    obtain ⟨r, hr⟩ := hd x n
    obtain ⟨s, hs⟩ := hd y n
  · refine ⟨r * s, ?_, ?_⟩
    · convert dvd_add (hr.mul_right y) (hs.mul_left (f r)) using 1; simp; ring
    · convert dvd_add ((hG _ _ _ hr).mul_right (G y)) ((hG _ _ _ hs).mul_left (g r)) using 1; simp; ring
  · refine ⟨r + s, ?_, ?_⟩
    · convert dvd_add hr hs using 1; simp; ring
    · convert dvd_add (hG _ _ _ hr) (hG _ _ _ hs) using 1; simp; ring
theorem unit_of_pow (π : R) [IsAdicComplete (span {π}) R] {x : R} {N : ℕ} (h : π ∣ x ^ N) (w w' : R) :
    IsUnit (1 + (x * w + π * w')) := by
  have h1 : ∀ y ∈ span {π}, y ∈ (⊥ : Ideal R).jacobson := IsAdicComplete.le_jacobson_bot _
  have h2 : x ∈ (⊥ : Ideal R).jacobson := isRadical_jacobson _ ⟨N, h1 _ (mem_span_singleton.2 h)⟩
  have := mem_jacobson_bot.1 (add_mem (mul_mem_right w _ h2)
    (h1 _ (mem_span_singleton.2 (dvd_mul_right π w')))) 1
  rwa [mul_one, add_comm] at this
end

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable (p A) in
abbrev xR : AinfWithCoefficients p A := iR p A (xi p)
theorem isAdicComplete_completedAinfIdeal : IsAdicComplete (CompletedAinfIdeal p A) (AinfWithCoefficients p A) := isCpl_algebraMap_JA_JR.complete
theorem isAdicComplete_span_p : IsAdicComplete (span {(p : AinfWithCoefficients p A)}) (AinfWithCoefficients p A) :=
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A); complete_span (CompletedAinfIdeal p A) p_mem_completedAinfIdeal
theorem Rpx (hA : Coef p A) : Reg (p : AinfWithCoefficients p A) (xR p A) := R_Reg hA c0_xi_ne
theorem R_Reg' (hA : Coef p A) {β : Ainf p} (hβ : c0 β ≠ 0) : Reg (iR p A β) (p : AinfWithCoefficients p A) :=
  have := isAdicComplete_span_p (p := p) (A := A)
  (R_Reg hA hβ).symm ((R_Reg hA hβ).eq_zero_of_mul_eq_zero_of_separated fun _ => haus_dvd _)
theorem Rxp (hA : Coef p A) : Reg (xR p A) (p : AinfWithCoefficients p A) := R_Reg' hA c0_xi_ne
theorem mem_completedAinfIdeal_pow_of_xi_pow_mul_mem (hA : Coef p A) {k n : ℕ} {x : AinfWithCoefficients p A} (h : xR p A ^ n * x ∈ CompletedAinfIdeal p A ^ (k + n)) :
    x ∈ CompletedAinfIdeal p A ^ k := by
  rw [JR_eq_span_p_sup_span_xi, sup_comm] at h ⊢; exact (Rxp hA).mem_pow _ _ _ h
theorem xR_mem_JR : xR p A ∈ CompletedAinfIdeal p A := mem_map_of_mem _ xi_mem_J
theorem x_closed (hA : Coef p A) (κ : ℕ) (r : AinfWithCoefficients p A) (h : ∀ m, ∃ s, (p : AinfWithCoefficients p A) ^ m ∣ r - xR p A ^ κ * s) :
    xR p A ^ κ ∣ r :=
  have := isAdicComplete_completedAinfIdeal (p := p) (A := A)
  closed_of (CompletedAinfIdeal p A) _ κ (fun _ _ => mem_completedAinfIdeal_pow_of_xi_pow_mul_mem hA) r fun k => (h k).imp fun _ ⟨_, e⟩ =>
    e ▸ mul_mem_right _ _ (pow_mem_pow p_mem_completedAinfIdeal k)
variable (p A) in
abbrev aP : AinfWithCoefficients p A →+* RP p A := algebraMap _ _
theorem isUnit_p_completedAinfInvP : IsUnit (p : RP p A) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := RP p A) (p : AinfWithCoefficients p A)
theorem completedAinfInvP_p_pow_mul_cancel {n : ℕ} {x y : RP p A} (h : (p : RP p A) ^ n * x = p ^ n * y) : x = y :=
  (isUnit_p_completedAinfInvP.pow n).mul_left_cancel h
theorem exists_p_pow_mul_eq_aP (y : RP p A) : ∃ n r, (p : RP p A) ^ n * y = aP p A r := by
  obtain ⟨⟨r, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : AinfWithCoefficients p A)) y
  exact ⟨n, r, by simpa [mul_comm] using e⟩
theorem completedAinf_to_invP_injective (hA : Coef p A) : Function.Injective (aP p A) :=
  IsLocalization.injective (RP p A) (M := Submonoid.powers (p : AinfWithCoefficients p A)) (by
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_left.2 (Rpx hA).nzd) k)
theorem pow_dvd_of_pow_dvd_invP_of_coeffZero_ne_zero (hA : Coef p A) {β : Ainf p} (hβ : c0 β ≠ 0) {κ : ℕ} {r : AinfWithCoefficients p A}
    (h : aP p A (iR p A β) ^ κ ∣ aP p A r) : iR p A β ^ κ ∣ r := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨n, s, e⟩ := exists_p_pow_mul_eq_aP y
  refine (R_Reg' hA hβ).pow_reg κ n r ⟨s, completedAinf_to_invP_injective hA ?_⟩
  simp only [map_mul, map_pow, map_natCast]
  rw [hy, ← e]; ring
variable (p A) in
abbrev a0 : AinfWithCoefficients p A →+* M0 p A := algebraMap _ _
theorem ex_div {j : AinfWithCoefficients p A} {n : ℕ} (h : j ∈ CompletedAinfIdeal p A ^ n) : ∃ y : M0 p A, p ^ n * y = a0 p A j := by
  induction n generalizing j with
  | zero => exact ⟨a0 p A j, by simp⟩
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun u hu v hv => ?_) ?_
    · obtain ⟨y, hy⟩ := ih hu
      obtain ⟨z, hz⟩ : ∃ z : M0 p A, p * z = a0 p A v := by
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨b, hb, rfl⟩ := hx
          obtain ⟨u, hu⟩ := isUnit_p_completedAinfInvP (p := p) (A := A)
          have : (p : RP p A) * (u⁻¹ * aP p A (iR p A b)) = aP p A (iR p A b) := by
            rw [← hu, Units.mul_inv_cancel_left]
          exact ⟨⟨_, Algebra.subset_adjoin ⟨b, hb, this⟩⟩, Subtype.ext this⟩
        | zero => exact ⟨0, by simp⟩
        | add x y _ _ a b =>
          obtain ⟨z, a⟩ := a
          obtain ⟨w, b⟩ := b
          exact ⟨z + w, by rw [mul_add, a, b, map_add]⟩
        | smul c x _ a =>
          obtain ⟨z, a⟩ := a
          exact ⟨a0 p A c * z, by rw [smul_eq_mul, map_mul, ← a]; ring⟩
      exact ⟨y * z, by rw [map_mul, ← hy, ← hz]; ring⟩
    · rintro _ _ ⟨y, hy⟩ ⟨z, hz⟩
      exact ⟨y + z, by rw [mul_add, hy, hz, map_add]⟩
theorem M0_rep (y : M0 p A) : ∃ n, ∀ m, n ≤ m → ∃ j ∈ CompletedAinfIdeal p A ^ m, p ^ m * y = a0 p A j := by
  suffices ∃ n, ∃ j ∈ CompletedAinfIdeal p A ^ n, p ^ n * y = a0 p A j by
    obtain ⟨n, j, hj, e⟩ := this
    refine ⟨n, fun m h => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨j * p ^ k, by rw [pow_add]; exact mul_mem_mul hj (pow_mem_pow p_mem_completedAinfIdeal _), by
      rw [map_mul, ← e, map_pow, map_natCast]; ring⟩
  obtain ⟨y, hy⟩ := y
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, e⟩ := hy
    exact ⟨1, iR p A x, by simpa using mem_map_of_mem _ hx, Subtype.ext (by simpa using e)⟩
  | algebraMap r => exact ⟨0, r, by simp, Subtype.ext (by simp)⟩
  | add x y hx hy a b =>
    obtain ⟨n, j, hj, e⟩ := a
    obtain ⟨m, k, hk, e'⟩ := b
    refine ⟨n + m, j * p ^ m + p ^ n * k, ?_, ?_⟩
    · rw [pow_add]
      exact add_mem (mul_mem_mul hj (pow_mem_pow p_mem_completedAinfIdeal _)) (mul_mem_mul (pow_mem_pow p_mem_completedAinfIdeal _) hk)
    · change _ * ((⟨x, hx⟩ : M0 p A) + ⟨y, hy⟩) = _
      simp only [map_add, map_mul, map_pow, map_natCast, ← e, ← e']; ring
  | mul x y hx hy a b =>
    obtain ⟨n, j, hj, e⟩ := a
    obtain ⟨m, k, hk, e'⟩ := b
    refine ⟨n + m, j * k, by rw [pow_add]; exact mul_mem_mul hj hk, ?_⟩
    change _ * ((⟨x, hx⟩ : M0 p A) * ⟨y, hy⟩) = _
    simp only [map_mul, ← e, ← e']; ring
theorem p0_cancel {n : ℕ} {x y : M0 p A} (h : (p : M0 p A) ^ n * x = p ^ n * y) : x = y :=
  Subtype.ext (completedAinfInvP_p_pow_mul_cancel (n := n) (by simpa using congrArg Subtype.val h))
theorem a0_inj (hA : Coef p A) : Function.Injective (a0 p A) := fun _ _ h =>
  completedAinf_to_invP_injective hA (congrArg Subtype.val h)
theorem M0_dvd' {y : M0 p A} {n k : ℕ} {j : AinfWithCoefficients p A} (e : p ^ n * y = a0 p A j) (h : j ∈ CompletedAinfIdeal p A ^ (n + k)) :
    (p : M0 p A) ^ k ∣ y := by
  obtain ⟨z, hz⟩ := ex_div h
  exact ⟨z, p0_cancel (n := n) (by rw [e, ← hz]; ring)⟩
theorem M0_dvd (hA : Coef p A) {y : M0 p A} {n k : ℕ} {j : AinfWithCoefficients p A} (e : p ^ n * y = a0 p A j)
    (h : (p : M0 p A) ^ k ∣ y) : j ∈ CompletedAinfIdeal p A ^ (n + k) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨m, hm⟩ := M0_rep z
  obtain ⟨i, hi, e'⟩ := hm m le_rfl
  refine mem_completedAinfIdeal_pow_of_p_pow_mul_mem hA (n := m) ?_
  rw [show p ^ m * j = p ^ (n + k) * i from a0_inj hA (by
    simp only [map_mul, map_pow, map_natCast, ← e, ← e']; ring), pow_add (CompletedAinfIdeal p A)]
  exact mul_mem_mul (pow_mem_pow p_mem_completedAinfIdeal _) hi
variable (p A) in
def T0 : M0 p A := (ex_div (n := 1) (j := xR p A) (by simpa using xR_mem_JR (p := p) (A := A))).choose
theorem T0_spec : p * T0 p A = a0 p A (xR p A) := by
  have := (ex_div (n := 1) (j := xR p A) (by simpa using xR_mem_JR (p := p) (A := A))).choose_spec
  exact (congrArg (· * T0 p A) (pow_one _)).symm.trans this
theorem M0_dec (y : M0 p A) : ∃ r y', y = a0 p A r + T0 p A * y' := by
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, hj, e⟩ := hn (n + 1) n.le_succ
  rw [JR_eq_span_p_sup_span_xi] at hj
  obtain ⟨r, z, hz, rfl⟩ := sup_pow_dec hj
  rw [← JR_eq_span_p_sup_span_xi] at hz
  obtain ⟨w, hw⟩ := ex_div hz
  refine ⟨r, w, p0_cancel (n := n + 1) ?_⟩
  simp only [e, map_add, map_mul, map_pow, map_natCast, ← hw, ← T0_spec]; ring
theorem M0_sep (hA : Coef p A) (y : M0 p A) (h : ∀ κ, ∃ w, (p : M0 p A) ∣ y - T0 p A ^ κ * w) :
    (p : M0 p A) ∣ y := by
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, hj, e⟩ := hn n le_rfl
  obtain ⟨w, hw⟩ := h (n + 1)
  obtain ⟨m, hm⟩ := M0_rep w
  obtain ⟨i, -, e'⟩ := hm m le_rfl
  have := M0_dvd hA (y := y - T0 p A ^ (n + 1) * w) (n := n + (m + 1)) (k := 1) (j := p ^ (m + 1) * j - xR p A ^ (n + 1) * i) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, ← e, ← e', ← T0_spec]; ring) (by simpa using hw)
  rw [JR_eq_span_p_sup_span_xi] at hj this
  have := (Rpx hA).key (Rxp hA) _ _ _ _ hj this
  rw [← JR_eq_span_p_sup_span_xi] at this
  simpa using M0_dvd' e this
theorem M0_xi (hA : Coef p A) (y : M0 p A) (κ : ℕ) (h : aP p A (xR p A) ^ κ ∣ y.1) : T0 p A ^ κ ∣ y := by
  obtain ⟨n, hn⟩ := M0_rep y
  obtain ⟨j, hj, e⟩ := hn (n + κ) (by omega)
  obtain ⟨i, rfl⟩ := pow_dvd_of_pow_dvd_invP_of_coeffZero_ne_zero hA c0_xi_ne (r := j) (κ := κ) (by
    rw [show aP p A j = _ from (congrArg Subtype.val e).symm]; exact h.mul_left _)
  obtain ⟨z, hz⟩ := ex_div (mem_completedAinfIdeal_pow_of_xi_pow_mul_mem hA hj)
  refine ⟨z, p0_cancel (n := n + κ) ?_⟩
  simp only [e, map_mul, map_pow, ← hz, ← T0_spec]; ring
theorem M0_decP (κ : ℕ) (y : M0 p A) : ∃ r y', p ^ κ * y = a0 p A r + a0 p A (xR p A) ^ κ * y' := by
  induction κ generalizing y with
  | zero => exact ⟨0, y, by simp⟩
  | succ κ ih =>
    obtain ⟨r, y', rfl⟩ := M0_dec y
    obtain ⟨s, z, e⟩ := ih y'
    refine ⟨p ^ (κ + 1) * r + xR p A * s, z, ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, pow_succ]
    linear_combination a0 p A (xR p A) * e + p ^ κ * y' * T0_spec (p := p) (A := A)

end
end PadicHodge
end
section

open Ideal Polynomial
open scoped Nat

namespace PadicHodge
noncomputable section
section
variable {R S : Type} [CommRing R] [CommRing S]
def TruncatedLogSeries (N : ℕ) (x : R) : R := ∑ n ∈ Finset.range N, (-1) ^ n * ((N ! / (n + 1) : ℕ) : R) * x ^ (n + 1)
theorem map_truncatedLogSeries (f : R →+* S) (N : ℕ) (x : R) : f (TruncatedLogSeries N x) = TruncatedLogSeries N (f x) := by simp [TruncatedLogSeries]
theorem eval_truncatedLogSeries (N : ℕ) (f : R[X]) (c : R) : (TruncatedLogSeries N f).eval c = TruncatedLogSeries N (f.eval c) :=
  map_truncatedLogSeries (evalRingHom c) N f
theorem LS_apply_zero (N : ℕ) : TruncatedLogSeries N (0 : R) = 0 := by simp [TruncatedLogSeries]
theorem LS_succ_eq_mul_add (N : ℕ) (x : R) : TruncatedLogSeries (N + 1) x = (N + 1) * TruncatedLogSeries N x + (-1) ^ N * N ! * x ^ (N + 1) := by
  rw [TruncatedLogSeries, TruncatedLogSeries, Finset.sum_range_succ, Finset.mul_sum, Nat.factorial_succ, Nat.mul_div_cancel_left _ N.succ_pos]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.mul_div_assoc _ (Nat.dvd_factorial n.succ_pos (Finset.mem_range.1 hn))]
  push_cast; ring
theorem one_add_mul_derivative_LS (N : ℕ) (f : R[X]) :
    (1 + f) * derivative (TruncatedLogSeries N f) = N ! * derivative f * (1 - (-f) ^ N) := by
  induction N with
  | zero => simp [TruncatedLogSeries]
  | succ N ih =>
    rw [LS_succ_eq_mul_add, Nat.factorial_succ, neg_pow f] at *
    simp only [derivative_add, derivative_mul, derivative_natCast, derivative_one, derivative_pow_succ,
      derivative_neg, derivative_pow, map_natCast, map_add, map_one, neg_zero, mul_zero, zero_mul,
      zero_add, add_zero, Nat.add_sub_cancel]
    push_cast
    linear_combination (N + 1 : R[X]) * ih
theorem LS_add_add_mul_sub_mem_pow [IsDomain R] [CharZero R] (I : Ideal R) (N : ℕ) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    TruncatedLogSeries N (x + y + x * y) - TruncatedLogSeries N x - TruncatedLogSeries N y ∈ I ^ (N + 1) := by
  set a : R[X] := C x * X with ha
  set b : R[X] := C y * X with hb
  set g := TruncatedLogSeries N (a + b + a * b) - TruncatedLogSeries N a - TruncatedLogSeries N b with hg
  have h1 : X ^ N ∣ (1 + X * (C x + C y + C x * b)) * derivative g := by
    have e : (1 + X * (C x + C y + C x * b)) * derivative g =
        (N ! : R[X]) * ((1 + b) * derivative a * (-a) ^ N + (1 + a) * derivative b * (-b) ^ N -
          derivative (a + b + a * b) * (-(a + b + a * b)) ^ N) := by
      have h := one_add_mul_derivative_LS N (a + b + a * b)
      have h' : derivative (a + b + a * b) = (1 + b) * derivative a + (1 + a) * derivative b := by
        simp only [derivative_add, derivative_mul]; ring
      rw [h'] at h ⊢
      rw [show 1 + X * (C x + C y + C x * b) = 1 + (a + b + a * b) by rw [ha, hb]; ring, hg,
        derivative_sub, derivative_sub]
      linear_combination h - (1 + b) * one_add_mul_derivative_LS N a - (1 + a) * one_add_mul_derivative_LS N b
    rw [e]
    have d : ∀ f : R[X], X ∣ f → ∀ c, X ^ N ∣ c * (-f) ^ N := fun f h c =>
      (pow_dvd_pow_of_dvd h.neg_right N).mul_left c
    have da : X ∣ a := dvd_mul_left _ _
    have db : X ∣ b := dvd_mul_left _ _
    exact (dvd_sub (dvd_add (d a da _) (d b db _)) (d _ (dvd_add (dvd_add da db) (da.mul_right _)) _)).mul_left _
  have h2 := X_pow_dvd_iff.1 ((isCoprime_one_right.add_mul_left_right _).pow_left.dvd_of_dvd_mul_left h1)
  have h3 : ∀ i < N + 1, g.coeff i = 0 := fun i hi => by
    cases i with
    | zero =>
      rw [coeff_zero_eq_eval_zero]
      simp [hg, eval_truncatedLogSeries, ha, hb, LS_apply_zero]
    | succ i =>
      have := h2 i (by omega)
      rw [coeff_derivative, mul_eq_zero] at this
      exact this.resolve_right (by exact_mod_cast i.succ_ne_zero)
  have hL : ∀ f ∈ reesAlgebra I, TruncatedLogSeries N f ∈ reesAlgebra I := fun f hf =>
    sum_mem fun n _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _)) (pow_mem hf _)
  have ra : a ∈ reesAlgebra I := by rw [ha, C_mul_X_eq_monomial, reesAlgebra.monomial_mem]; simpa
  have rb : b ∈ reesAlgebra I := by rw [hb, C_mul_X_eq_monomial, reesAlgebra.monomial_mem]; simpa
  have rg : g ∈ reesAlgebra I :=
    sub_mem (sub_mem (hL _ (add_mem (add_mem ra rb) (mul_mem ra rb))) (hL _ ra)) (hL _ rb)
  have h4 : g.eval 1 ∈ I ^ (N + 1) := by
    rw [eval_eq_sum, Polynomial.sum]
    refine sum_mem fun i _ => ?_
    rw [one_pow, mul_one]
    by_cases h : i < N + 1
    · rw [h3 i h]; exact zero_mem _
    · exact pow_le_pow_right (not_lt.1 h) (rg i)
  simpa [hg, eval_truncatedLogSeries, ha, hb] using h4
end

variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev ac : Ainf p →+* Acris0 p := algebraMap _ _
variable (p) in
abbrev cc : Acris0 p →+* Acris p := algebraMap _ _
theorem fac_cancel {n : ℕ} {x y : Acris0 p} (h : (n ! : Acris0 p) * x = n ! * y) : x = y :=
  Subtype.ext ((isUnit_factorial n).mul_left_cancel (by simpa using congrArg Subtype.val h))
theorem ex_γ {x : Ainf p} (h : θ p x = 0) (n : ℕ) : ∃ s : Acris0 p, n ! * s = ac p x ^ n := by
  obtain ⟨u, hu⟩ := isUnit_factorial (p := p) n
  have : (n ! : AinfP p) * (u⁻¹ * algebraMap _ _ x ^ n) = algebraMap _ _ x ^ n := by
    rw [← hu, Units.mul_inv_cancel_left]
  exact ⟨⟨_, Algebra.subset_adjoin ⟨x, h, n, this⟩⟩, Subtype.ext this⟩
theorem isCpl_cc_span_p : IsAdicCompletionMap (cc p) (span {(p : Acris0 p)}) (span {cc p p}) := isAdicCompletionMap_span (p : Acris0 p)
theorem acris_isAdicComplete_span_p : IsAdicComplete (span {(p : Acris p)}) (Acris p) := by
  simpa using (isCpl_cc_span_p (p := p)).complete
theorem C_haus {z : Acris p} (h : ∀ n, (p : Acris p) ^ n ∣ z) : z = 0 :=
  have := acris_isAdicComplete_span_p (p := p); haus_dvd _ h
theorem ex_sq {x : Ainf p} (h : θ p x = 0) : ∃ s : ℕ → Acris0 p, (∀ N, N ! * s N = ac p (TruncatedLogSeries N x)) ∧
    ∀ k M N, p ^ k ≤ M → M ≤ N → (p : Acris0 p) ^ k ∣ s N - s M := by
  choose γ hγ using ex_γ h
  refine ⟨fun N => ∑ n ∈ Finset.range N, (-1) ^ n * n ! * γ (n + 1), fun N => ?_, fun k M N a b => ?_⟩
  · induction N with
    | zero => simp [TruncatedLogSeries]
    | succ N ih =>
      have := hγ (N + 1)
      simp only at ih ⊢
      rw [LS_succ_eq_mul_add, Finset.sum_range_succ]
      rw [Nat.factorial_succ] at this ⊢
      simp only [map_add, map_mul, map_pow, map_natCast, map_neg, map_one, ← ih]
      push_cast at this ⊢
      linear_combination (-1) ^ N * N ! * this
  · induction b with
    | refl => simp
    | step b ih =>
      simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, add_sub_right_comm]
      refine dvd_add ih (Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _)
      exact_mod_cast Nat.cast_dvd_cast (α := Acris0 p)
        (Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos k) (a.trans b))
theorem isLog_iff (e : Fl p) (y : Acris p) : IsLog e y ↔ ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ s : Acris0 p,
    N ! * s = ac p (TruncatedLogSeries N (tm e - 1)) ∧ (p : Acris p) ^ k ∣ y - cc p s := by
  refine forall_congr' fun k => exists_congr fun N₀ => forall₂_congr fun N _ => exists_congr fun s =>
    and_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ ?_
  refine (ev_eq_mk _ (Submodule.fg_span_singleton _) k y s).trans ?_
  rw [map_span, Set.image_singleton, map_natCast, mem_span_singleton_pow_iff_pow_dvd]; rfl
theorem theta_teichmuller_sub_one {e : Fl p} (h : e.untilt = 1) : θ p (tm e - 1) = 0 := by rw [map_sub, theta_teichmuller_eq_untilt₂, h]; simp
theorem isLog_logTeichmuller {e : Fl p} (h : e.untilt = 1) : IsLog e (logT e) := by
  refine Classical.epsilon_spec (p := IsLog e) ?_
  obtain ⟨s, h1, h2⟩ := ex_sq (theta_teichmuller_sub_one h)
  have := acris_isAdicComplete_span_p (p := p)
  have h3 : ∀ k M N, p ^ k ≤ M → M ≤ N → (p : Acris p) ^ k ∣ cc p (s N) - cc p (s M) := fun k M N a b => by
    simpa using map_dvd (cc p) (h2 k M N a b)
  obtain ⟨y, hy⟩ := prec_dvd (p : Acris p) (fun k => cc p (s (p ^ k))) fun k =>
    h3 k _ _ le_rfl (Nat.pow_le_pow_right (Fact.out : p.Prime).pos k.le_succ)
  exact ⟨y, (isLog_iff e y).2 fun k => ⟨p ^ k, fun N hN => ⟨s N, h1 N, by
    simpa using dvd_sub (hy k) (h3 k _ _ le_rfl hN)⟩⟩⟩
theorem IsLog.spec {e : Fl p} {y : Acris p} (hy : IsLog e y) (h : e.untilt = 1) {k N : ℕ} (hN : p ^ k ≤ N)
    {s : Acris0 p} (hs : N ! * s = ac p (TruncatedLogSeries N (tm e - 1))) : (p : Acris p) ^ k ∣ y - cc p s := by
  obtain ⟨s', h1, h2⟩ := ex_sq (theta_teichmuller_sub_one h)
  obtain ⟨N₀, h3⟩ := (isLog_iff e y).1 hy k
  obtain ⟨t, h4, h5⟩ := h3 (N + N₀) (by omega)
  rw [fac_cancel (hs.trans (h1 _).symm)]
  rw [fac_cancel (h4.trans (h1 _).symm)] at h5
  convert dvd_add h5 (show _ ∣ cc p (s' (N + N₀)) - cc p (s' N) by
    simpa using map_dvd (cc p) (h2 k N (N + N₀) hN (by omega))) using 1
  ring
theorem eq_logTeichmuller_of_approx {e : Fl p} (h : e.untilt = 1) {y : Acris p} (hy : ∀ k, ∃ N s, p ^ k ≤ N ∧
    N ! * s = ac p (TruncatedLogSeries N (tm e - 1)) ∧ (p : Acris p) ^ k ∣ y - cc p s) : y = logT e :=
  sub_eq_zero.1 (C_haus fun k => by
    obtain ⟨N, s, a, b, c⟩ := hy k
    simpa using dvd_sub c ((isLog_logTeichmuller h).spec h a b))
theorem IsLog.eq {e : Fl p} {y : Acris p} (hy : IsLog e y) (h : e.untilt = 1) : y = logT e :=
  eq_logTeichmuller_of_approx h fun k => let ⟨s, h1, _⟩ := ex_sq (theta_teichmuller_sub_one h); ⟨_, s _, le_rfl, h1 _, hy.spec h le_rfl (h1 _)⟩
theorem logTeichmuller_mul {e e' : Fl p} (h : e.untilt = 1) (h' : e'.untilt = 1) :
    logT (e * e') = logT e + logT e' := by
  have h'' : (e * e').untilt = 1 := by rw [map_mul, h, h', mul_one]
  have : CharZero (Ainf p) := RingHom.charZero (θ p)
  refine (eq_logTeichmuller_of_approx h'' fun k => ?_).symm
  obtain ⟨s, h1, -⟩ := ex_sq (theta_teichmuller_sub_one h)
  obtain ⟨s', h2, -⟩ := ex_sq (theta_teichmuller_sub_one h')
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = 2 * p ^ k :=
    Nat.exists_eq_succ_of_ne_zero (by have := pow_pos (Fact.out : p.Prime).pos k; omega) |>.imp
      fun _ => Eq.symm
  have hk : p ^ k ≤ N := by have := pow_pos (Fact.out : p.Prime).pos k; omega
  obtain ⟨c, hc⟩ := mem_span_singleton_pow_iff_pow_dvd.1 (LS_add_add_mul_sub_mem_pow (span {xi p}) N (mem_span_singleton.2 ((xi_dvd _).2 (theta_teichmuller_sub_one h)))
    (mem_span_singleton.2 ((xi_dvd _).2 (theta_teichmuller_sub_one h'))))
  obtain ⟨γ, hγ⟩ := ex_γ (θ_xi (p := p)) (N + 1)
  rw [show tm e - 1 + (tm e' - 1) + (tm e - 1) * (tm e' - 1) = tm (e * e') - 1 by rw [tiltTeichmuller_mul]; ring] at hc
  refine ⟨N, s N + s' N + (N + 1 : ℕ) * γ * ac p c, hk, ?_, ?_⟩
  · have := congrArg (ac p) hc
    rw [map_sub, map_sub, map_mul, map_pow, ← hγ, ← h1, ← h2, Nat.factorial_succ] at this
    push_cast at this ⊢
    linear_combination -this
  · have := dvd_sub (dvd_add ((isLog_logTeichmuller h).spec h hk (h1 N)) ((isLog_logTeichmuller h').spec h' hk (h2 N)))
      (dvd_mul_right _ (2 * cc p (γ * ac p c)))
    convert this using 1
    simp only [hN, map_add, map_mul, map_natCast]
    push_cast; ring
theorem logTeichmuller_one : logT (1 : Fl p) = 0 := by
  simpa using logTeichmuller_mul (p := p) (e := 1) (e' := 1) (map_one _) (map_one _)
theorem logTeichmuller_pow {e : Fl p} (h : e.untilt = 1) (n : ℕ) : logT (e ^ n) = n * logT e := by
  induction n with
  | zero => simp [logTeichmuller_one]
  | succ n ih => rw [pow_succ, logTeichmuller_mul (by rw [map_pow, h, one_pow]) h, ih]; push_cast; ring
theorem extendAcris_completionMap {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (hf : Good f) (s : Acris0 p) :
    extA hf (cc p s) = cc p ⟨extP f s, hf.mem _ s.2⟩ := compMap_of _ _ _ _ _
theorem extendAcris_logTeichmuller {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (hf : Good f) {e e' : Fl p} (h : e.untilt = 1)
    (h' : e'.untilt = 1) (he : f (tm e) = tm e') : extA hf (logT e) = logT e' := by
  refine eq_logTeichmuller_of_approx h' fun k => ?_
  obtain ⟨s, h1, -⟩ := ex_sq (theta_teichmuller_sub_one h)
  refine ⟨p ^ k, ⟨extP f (s (p ^ k)), hf.mem _ (s _).2⟩, le_rfl, Subtype.ext ?_, ?_⟩
  · have h2 : ((p ^ k)! : AinfP p) * (s (p ^ k)).1 = algebraMap _ _ (TruncatedLogSeries (p ^ k) (tm e - 1)) :=
      congrArg Subtype.val (h1 (p ^ k))
    have := congrArg (extP f) h2
    rw [map_mul, map_natCast, ainfExtension_algebraMap, show f (TruncatedLogSeries _ _) = _ from map_truncatedLogSeries f.toRingHom _ _, map_sub,
      map_one] at this
    exact this.trans (by rw [← he]; rfl)
  · simpa [extendAcris_completionMap] using map_dvd (extA hf) ((isLog_logTeichmuller h).spec h le_rfl (h1 _))
theorem frobenius_logTeichmuller {e : Fl p} (h : e.untilt = 1) : extA good_φ (logT e) = p * logT e := by
  rw [extendAcris_logTeichmuller good_φ h (by rw [map_pow, h, one_pow]) (frobenius_teichmuller_ainf₂ e), logTeichmuller_pow h]
theorem galois_logTeichmuller (g : Γ p) {e : Fl p} (h : e.untilt = 1) : extA (good_σ g) (logT e) = logT (σF g e) :=
  extendAcris_logTeichmuller _ h (by rw [untilt_σF, h, map_one]) (galois_teichmuller_ainf g e)
theorem logTeichmuller_eq_padicInt_mul_t {e : Fl p} (a : ℤ_[p]) (h : ∀ k : ℕ,
    (rt k e).untilt = (rt k ((ep p ^ p) ^ (PadicInt.toZModPow k a).val)).untilt) :
    logT e = algebraMap (Ainf p) _ (algebraMap _ _ a) * tC p := by
  refine sub_eq_zero.1 (C_haus fun k => ?_)
  have h1 := (untilt_epsilonRoot_pow_eq_one_and_ne_one (p := p)).1
  obtain ⟨u, hu⟩ := ((integerTilt_isUnit_iff_tiltNorm_eq_one (ep p ^ p)).2 (by simp [nF, h1, -map_pow])).exists_right_inv
  set n := (PadicInt.toZModPow k a).val with hn
  have h2 : (rt k (e * u ^ n)).untilt = 1 := by
    rw [map_mul, map_mul, h, ← map_mul, ← map_mul, ← mul_pow, hu]; simp
  have h3 : e = (ep p ^ p) ^ n * rt k (e * u ^ n) ^ p ^ k := by
    rw [tiltRoot_pow₂, mul_left_comm, ← mul_pow, hu]; simp
  have h4 : a - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at h4
  obtain ⟨c, hc⟩ := h4
  rw [h3, logTeichmuller_mul (by rw [map_pow, h1, one_pow]) (by rw [map_pow, h2, one_pow]), logTeichmuller_pow h1,
    logTeichmuller_pow h2, sub_eq_iff_eq_add'.1 hc, ← tC]
  exact ⟨logT (rt k (e * u ^ n)) - algebraMap (Ainf p) _ (algebraMap _ _ c) * tC p, by
    simp only [map_add, map_mul, map_pow, map_natCast]; push_cast; ring⟩
theorem extA_frobenius_tC_eq_p_mul : extA good_φ (tC p) = p * tC p := frobenius_logTeichmuller untilt_epsilonRoot_pow_eq_one_and_ne_one.1
theorem extA_galois_tC_eq_cyclotomicCharacter_mul (g : Γ p) : extA (good_σ g) (tC p) = algebraMap (Ainf p) _
    (algebraMap ℤ_[p] _ (cyclotomicCharacter (Qp p) p g.toRingEquiv).val) * tC p :=
  (galois_logTeichmuller g untilt_epsilonRoot_pow_eq_one_and_ne_one.1).trans (logTeichmuller_eq_padicInt_mul_t _ (untilt_rt_galois_ep_pow_eq_cyclotomicCharacter g))

end
end PadicHodge
end
section

open Ideal Polynomial
namespace PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fontaineThetaInvertP_algebraMap (a : Ainf p) : fontaineThetaInvertP (PadicComplexIntegers₃ p) p (algebraMap (Ainf p) (AinfP p) a) =
    algebraMap _ _ (θ p a) := IsLocalization.lift_eq (S := Localization.Away (p : Ainf p)) _ a
theorem thetaAinfP_algebraMap (a : Ainf p) : thP p (algebraMap _ _ a) = θ p a := by
  have h := IsLocalization.Away.lift_eq (S := Localization.Away (p : PadicComplexIntegers₃ p)) (p : PadicComplexIntegers₃ p)
    (g := (𝓞_ℂ_[p]).subtype) (by simpa using p_ne_zero) (θ p a)
  rw [← fontaineThetaInvertP_algebraMap] at h
  exact h
theorem isUnit_p_ainfP : IsUnit (p : AinfP p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
theorem ainfP_exists_p_pow_mul_eq_algebraMap (y : AinfP p) : ∃ (n : ℕ) (r : Ainf p), (p : AinfP p) ^ n * y = algebraMap _ _ r := by
  obtain ⟨⟨r, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : Ainf p)) y
  exact ⟨n, r, by simpa [mul_comm] using e⟩
theorem algebraMap_ainf_ainfP_injective : Function.Injective (algebraMap (Ainf p) (AinfP p)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors p_ne_A)
instance : IsDomain (AinfP p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (p : Ainf p)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors p_ne_A)
theorem xi_dvd_of_thetaAinfP_eq_zero {y : AinfP p} (h : thP p y = 0) : algebraMap _ _ (xi p) ∣ y := by
  obtain ⟨n, r, e⟩ := ainfP_exists_p_pow_mul_eq_algebraMap y
  have h1 := congrArg (thP p) e
  rw [map_mul, h, mul_zero, thetaAinfP_algebraMap] at h1
  exact ((isUnit_p_ainfP.pow n).dvd_mul_left).1 (e ▸ map_dvd _ ((xi_dvd r).2 (Subtype.ext h1.symm)))
theorem kerP_eq : kerP p = span {algebraMap (Ainf p) (AinfP p) (xi p)} := by
  refine le_antisymm (fun y hy => mem_span_singleton.2 (xi_dvd_of_thetaAinfP_eq_zero ?_)) ?_
  · have h : fontaineThetaInvertP (PadicComplexIntegers₃ p) p y = 0 := hy
    unfold thP
    exact (RingHom.comp_apply _ _ _).trans (by erw [h]; exact map_zero _)
  · exact (span_singleton_le_iff_mem _).2 ((fontaineThetaInvertP_algebraMap _).trans (by rw [θ_xi, map_zero]))

variable (p) in
abbrev xiBdRPlus : BdRPlus p := aD p (xi p)
theorem bdRPlus_isAdicCompletion : IsAdicCompletionMap (algebraMap (AinfP p) (BdRPlus p)) (span {algebraMap (Ainf p) (AinfP p) (xi p)})
    (span {xiBdRPlus p}) := by
  have := isCpl (kerP p) (kerP_eq (p := p) ▸ Submodule.fg_span_singleton _)
  have e : (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) = span {xiBdRPlus p} := by
    rw [kerP_eq, map_span, Set.image_singleton]; rfl
  rw [← e, ← kerP_eq]; exact this
instance bdRPlus_isAdicComplete_span_xi : IsAdicComplete (span {xiBdRPlus p}) (BdRPlus p) := bdRPlus_isAdicCompletion.complete
theorem thetaBdR_algebraMap (y : AinfP p) : thD p (algebraMap _ _ y) = thP p y := by
  have : AdicCompletion.evalOneₐ (kerP p) (algebraMap (AinfP p) (BdRPlus p) y) = Ideal.Quotient.mk _ y :=
    AlgHom.commutes _ y
  unfold thD
  exact (RingHom.comp_apply _ _ _).trans (by erw [this]; rfl)
theorem thetaBdR_ainfToBdRPlus (a : Ainf p) : thD p (aD p a) = θ p a := (thetaBdR_algebraMap _).trans (thetaAinfP_algebraMap a)
theorem thetaBdR_xi : thD p (xiBdRPlus p) = 0 := by rw [thetaBdR_ainfToBdRPlus, θ_xi]; rfl
theorem D_dense (x : BdRPlus p) (κ : ℕ) : ∃ r d, x = algebraMap (AinfP p) _ r + xiBdRPlus p ^ κ * d := by
  obtain ⟨r, hr⟩ := bdRPlus_isAdicCompletion.dense x κ
  obtain ⟨d, hd⟩ := mem_span_singleton_pow_iff_pow_dvd.1 hr
  exact ⟨r, d, by linear_combination hd⟩
theorem thetaBdR_eq_zero_iff_xi_dvd (x : BdRPlus p) : thD p x = 0 ↔ xiBdRPlus p ∣ x := by
  refine ⟨fun h => ?_, by rintro ⟨c, rfl⟩; rw [map_mul, thetaBdR_xi, zero_mul]⟩
  obtain ⟨r, d, rfl⟩ := D_dense x 1
  rw [map_add, pow_one, map_mul, thetaBdR_xi, zero_mul, add_zero, thetaBdR_algebraMap] at h
  exact dvd_add (map_dvd (algebraMap (AinfP p) (BdRPlus p)) (xi_dvd_of_thetaAinfP_eq_zero h)) (by simp)
theorem isUnit_p_bdRPlus : IsUnit (p : BdRPlus p) := by simpa using isUnit_p_ainfP.map (algebraMap (AinfP p) (BdRPlus p))
theorem D_bdd (x : BdRPlus p) (κ : ℕ) : ∃ (c : ℕ) (r : Ainf p) (d : BdRPlus p),
    (p : BdRPlus p) ^ c * x = aD p r + xiBdRPlus p ^ κ * d := by
  obtain ⟨r, d, rfl⟩ := D_dense x κ
  obtain ⟨n, r', e⟩ := ainfP_exists_p_pow_mul_eq_algebraMap r
  have := congrArg (algebraMap (AinfP p) (BdRPlus p)) e
  simp only [map_mul, map_pow, map_natCast] at this
  exact ⟨n, r', p ^ n * d, by rw [mul_add, this]; unfold aD; simp only [RingHom.comp_apply]; ring⟩
theorem thetaBdR_surjective : Function.Surjective (thD p) := fun c => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (‖c‖ + 1)⁻¹ by positivity) (norm_p_lt (p := p))
  obtain ⟨a, ha⟩ := θ_surj (p := p) ⟨p ^ n * c, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]; linarith)⟩
  obtain ⟨u, hu⟩ := (isUnit_p_bdRPlus (p := p)).pow n
  refine ⟨u⁻¹ * aD p a, mul_left_cancel₀ (pow_ne_zero n (p_ne_zero (p := p))) ?_⟩
  rw [← map_natCast (thD p), ← map_pow, ← map_mul, ← hu, Units.mul_inv_cancel_left, thetaBdR_ainfToBdRPlus, ha, hu,
    map_pow, map_natCast]
theorem D_unit (x : BdRPlus p) : IsUnit x ↔ thD p x ≠ 0 := by
  refine ⟨fun h => (h.map _).ne_zero, fun h => ?_⟩
  obtain ⟨y, hy⟩ := thetaBdR_surjective (thD p x)⁻¹
  have := unit_one_add (span {xiBdRPlus p}) (x := x * y - 1) (mem_span_singleton.2 ((thetaBdR_eq_zero_iff_xi_dvd _).1 (by
    rw [map_sub, map_mul, hy, map_one, mul_inv_cancel₀ h, sub_self])))
  exact isUnit_of_mul_isUnit_left (by simpa using this)
theorem xi_ne : xi p ≠ 0 := fun h => c0_xi_ne (by rw [h, map_zero])
theorem eq_zero_of_xB_mul_eq_zero (x : BdRPlus p) (h : xiBdRPlus p * x = 0) : x = 0 :=
  IsAdicCompletionMap.nzd bdRPlus_isAdicCompletion (fun _ e => (mul_eq_zero.1 e).resolve_left fun h => xi_ne (algebraMap_ainf_ainfP_injective (by rw [h, map_zero]))) x h
theorem D_fac {x : BdRPlus p} (h : x ≠ 0) : ∃ (n : ℕ) (u : (BdRPlus p)ˣ), x = xiBdRPlus p ^ n * u := by
  classical
  have : ∃ n, ¬ xiBdRPlus p ^ (n + 1) ∣ x := by
    by_contra! h'
    exact h (haus_dvd (xiBdRPlus p) fun n => (pow_dvd_pow _ n.le_succ).trans (h' n))
  obtain ⟨c, hc⟩ : xiBdRPlus p ^ Nat.find this ∣ x := by
    rcases e : Nat.find this with _ | n
    · simp
    · exact not_not.1 (Nat.find_min this (by omega))
  obtain ⟨u, rfl⟩ := (D_unit c).2 fun h0 => Nat.find_spec this (by
    rw [pow_succ]; exact (mul_dvd_mul_left _ ((thetaBdR_eq_zero_iff_xi_dvd _).1 h0)).trans (dvd_of_eq hc.symm))
  exact ⟨_, u, hc⟩
instance : Nontrivial (BdRPlus p) := (thD p).domain_nontrivial
instance : IsDomain (BdRPlus p) := by
  have : NoZeroDivisors (BdRPlus p) := ⟨fun {a b} h => by
    by_contra! h'
    obtain ⟨n, u, rfl⟩ := D_fac h'.1
    have : ∀ n (y : BdRPlus p), xiBdRPlus p ^ n * y = 0 → y = 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => exact fun y e => ih y (eq_zero_of_xB_mul_eq_zero _ (by linear_combination e))
    exact h'.2 (u.isUnit.mul_right_eq_zero.1 (this n _ (by rwa [mul_assoc] at h)))⟩
  exact NoZeroDivisors.to_isDomain _
theorem xB_ne_zero : xiBdRPlus p ≠ 0 := fun h => one_ne_zero (eq_zero_of_xB_mul_eq_zero 1 (by rw [h, zero_mul]))
theorem prime_xB : Prime (xiBdRPlus p) := ⟨xB_ne_zero, fun h => (D_unit _).1 h thetaBdR_xi, fun a b h => by
  simpa only [← thetaBdR_eq_zero_iff_xi_dvd, map_mul, mul_eq_zero] using h⟩
instance : IsDiscreteValuationRing (BdRPlus p) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨_, prime_xB.irreducible, fun h => by
    obtain ⟨n, u, rfl⟩ := D_fac h
    exact ⟨n, u, rfl⟩⟩
theorem xi_dvd_of_xi_dvd_ainfToBdRPlus {r : Ainf p} (h : xiBdRPlus p ∣ aD p r) : xi p ∣ r :=
  (xi_dvd r).2 (Subtype.ext ((thetaBdR_ainfToBdRPlus r).symm.trans ((thetaBdR_eq_zero_iff_xi_dvd _).2 h)))

theorem σDp_alg (g : Γ p) (y : AinfP p) : σDp g (algebraMap _ _ y) = algebraMap _ _ (extP (σA g) y) :=
  compMap_of _ _ _ (ker_σ g) y
theorem galois_ainfToBdRPlus (g : Γ p) (a : Ainf p) : σDp g (aD p a) = aD p (σA g a) :=
  (σDp_alg g _).trans (congrArg _ (ainfExtension_algebraMap _ _))
theorem σDp_one (x) : σDp (1 : Γ p) x = x := compMap_id _ _ _ (fun y =>
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := extP (σA 1)) (k := RingHom.id _) (RingHom.ext fun y => by simp [ainfExtension_algebraMap, σA_one])) y) x
theorem σDp_mul (g h : Γ p) (x) : σDp (g * h) x = σDp g (σDp h x) :=
  (compMap_comp _ _ _ _ _ _ _ _ _ (fun y =>
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (extP (σA g)).comp (extP (σA h))) (k := extP (σA (g * h)))
    (RingHom.ext fun y => by simp [ainfExtension_algebraMap, σA_mul])) y) x).symm
theorem σDp_xi (g : Γ p) : xiBdRPlus p ∣ σDp g (xiBdRPlus p) := by
  rw [galois_ainfToBdRPlus]; exact map_dvd _ ((xi_dvd _).2 (by rw [θ_σA, θ_xi, map_zero]))
theorem thetaBdR_galois (g : Γ p) (x : BdRPlus p) : thD p (σDp g x) = σC g (thD p x) := by
  obtain ⟨c, r, d, e⟩ := D_bdd x 1
  have h1 := congrArg (fun y => thD p (σDp g y)) e
  have h2 := congrArg (fun y => σC g (thD p y)) e
  simp only [map_mul, map_add, map_pow, map_natCast, pow_one, galois_ainfToBdRPlus, thetaBdR_ainfToBdRPlus, θ_σA, θ_xi, map_zero,
    ZeroMemClass.coe_zero, zero_mul] at h1 h2
  exact mul_left_cancel₀ (pow_ne_zero c p_ne_zero) (h1.trans h2.symm)

end
end PadicHodge.G
end

import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.GaussNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.Basic
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_untilt_per {t : Qp p} (h : t ∈ per p (Qp p)) : ∃ x ∈ per p (Fl p), (x.untilt : ℂ_[p]) = t := by
  have t1 := norm_per_le h
  obtain ⟨_ | f, f0, h⟩ := h
  · omega
  obtain ⟨X, hX⟩ := exists_seq (fun n => t ^ p ^ (f * n)) (fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) t1)
    fun n => by conv_rhs => rw [← h]
                ring
  refine ⟨X, ⟨_, f0, tilt_ext_untilt_rt fun n => Subtype.ext ?_⟩, (hX 0).trans ?_⟩
  · rw [map_pow, map_pow, SubmonoidClass.coe_pow, hX, ← map_pow, pow_right_comm, h]
  · rw [mul_zero, pow_zero, pow_one]; rfl

theorem algebraMap_mem_fbar_iff {r : Fl p} : algebraMap _ _ r ∈ algClosurePrimeField p ↔ r ∈ per p (Fl p) :=
  exists_congr fun n => and_congr_right' (by rw [← map_pow, (IsFractionRing.injective (Fl p) (Cfl p)).eq_iff])

theorem tiltGaloisFrobeniusAction_per (w : Weil p) {r : Fl p} (hr : r ∈ per p (Fl p)) : tiltGaloisFrobeniusAction w.1 r = r := by
  obtain ⟨a, b, e, k⟩ := w.2
  have fr (n : ℕ) (x : Fl p) : (frobeniusEquiv (Fl p) p ^ (n : ℤ) : RingAut _) x = x ^ p ^ n := by
    rw [zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]; rfl
  refine (bijective_iterateFrobenius (Fl p) p a).1 ((bijective_iterateFrobenius (Fl p) p b).1 ?_)
  simp only [iterateFrobenius_def]
  rw [pow_right_comm, pow_right_comm r]
  refine congrArg (· ^ p ^ a) ?_
  rw [show tiltGaloisFrobeniusAction w.1 r = σF (gal w) ((frobeniusEquiv (Fl p) p ^ deg w : RingAut _) r) from rfl, ← map_pow, ← fr,
    ← RingAut.mul_apply, ← zpow_add, show deg w = a - b from e, add_sub_cancel, fr]
  refine tilt_ext_untilt_rt fun n => Subtype.ext ?_
  obtain ⟨t, t1, t2⟩ := untilt_per (per_map (rt n) hr)
  simp only [map_pow, rt_galois_comm, untilt_σF]
  change σC (gal w) (rt n r).untilt ^ _ = ((rt n r).untilt : ℂ_[p]) ^ _
  rw [← t2, σC_coe]
  have := congrArg (algebraMap (Qp p) ℂ_[p]) (k t t1)
  rwa [map_pow, map_pow] at this

theorem weil_smul_eq_of_mem_fbar (w : Weil p) {x : Cfl p} (hx : x ∈ algClosurePrimeField p) : w • x = x := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_norm_le_one₂ (norm_per_le (p := p) hx)
  rw [weil_smul_algebraMap_tilt]
  exact congrArg _ (tiltGaloisFrobeniusAction_per w (algebraMap_mem_fbar_iff.1 hx))

theorem coeff_frob (n i : ℕ) (a : Ainf p) : (φA^[n] a).coeff i = a.coeff i ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]; rfl

variable (p) in
def wittFin : Subalgebra ℤ_[p] (Ainf p) where
  carrier := {a | ∃ n > 0, φA^[n] a = a}
  mul_mem' := fun ⟨n, n0, a⟩ ⟨m, m0, b⟩ => ⟨n * m, mul_pos n0 m0, by
    rw [iterate_map_mul, Function.IsPeriodicPt.mul_const a m, Function.IsPeriodicPt.const_mul b n]⟩
  add_mem' := fun ⟨n, n0, a⟩ ⟨m, m0, b⟩ => ⟨n * m, mul_pos n0 m0, by
    rw [iterate_map_add, Function.IsPeriodicPt.mul_const a m, Function.IsPeriodicPt.const_mul b n]⟩
  algebraMap_mem' a := ⟨1, one_pos, φA.commutes a⟩

theorem coeff_per {a : Ainf p} (h : a ∈ wittFin p) (i : ℕ) : a.coeff i ∈ per p (Fl p) :=
  Exists.imp (fun n h => ⟨h.1, by rw [← coeff_frob, h.2]⟩) h

theorem teichmuller_mem_wittFin {r : Fl p} (h : r ∈ per p (Fl p)) : tm r ∈ wittFin p :=
  Exists.imp (fun n h => ⟨h.1, WittVector.ext fun i => by rw [coeff_frob]; cases i <;> simp [h.2, hp.out.ne_zero]⟩) h

theorem p_dvd_iff {a : Ainf p} : (p : Ainf p) ∣ a ↔ a.coeff 0 = 0 := by
  rw [← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]

theorem theta_inj {a b : Ainf p} (ha : a ∈ wittFin p) (hb : b ∈ wittFin p) (e : (θ p a : ℂ_[p]) = θ p b) : a = b := by
  have z (a : Ainf p) (ha : a ∈ wittFin p) (e : θ p a = 0) : a.coeff 0 = 0 :=
    IsFrobeniusPeriodic.eq (coeff_per ha 0) (perRing p (Fl p)).zero_mem
      (((coeff0_iff _ _).1 (by rw [← WittVector.mk_fontaineTheta, e, map_zero, map_zero])).trans_lt norm_p_lt)
  have k (i : ℕ) : ∀ a ∈ wittFin p, θ p a = 0 → a.coeff i = 0 := by
    induction i with
    | zero => exact z
    | succ i ih =>
      intro a ha e
      obtain ⟨b, rfl⟩ := p_dvd_iff.2 (z a ha e)
      rw [mul_comm, WittVector.mul_charP_coeff_succ, ih b ?_ (by simpa [hp.out.ne_zero] using e), zero_pow hp.out.ne_zero]
      obtain ⟨n, n0, h⟩ := ha
      rw [← AlgHom.coe_pow, map_mul, map_natCast, AlgHom.coe_pow] at h
      exact ⟨n, n0, mul_left_cancel₀ (WittVector.p_nonzero p (Fl p)) h⟩
  exact sub_eq_zero.1 (WittVector.ext fun i => (k i _ (sub_mem ha hb) (by rw [map_sub, Subtype.ext e, sub_self])).trans (by simp))

theorem exists_lift (u : Unr p) : ∃ a ∈ wittFin p, (θ p a : ℂ_[p]) = algebraMap (Qp p) _ u.1 := by
  refine Algebra.adjoin_induction (p := fun u _ => ∃ a ∈ wittFin p, (θ p a : ℂ_[p]) = algebraMap (Qp p) _ u) ?_ ?_ ?_ ?_ u.2
  · intro t ht
    obtain ⟨x, a, b⟩ := exists_untilt_per ht
    exact ⟨_, teichmuller_mem_wittFin a, by rw [WittVector.fontaineTheta_teichmuller]; exact b⟩
  · exact fun z => ⟨_, algebraMap_mem _ z, (θ_alg z).trans rfl⟩
  · rintro x y - - ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    exact ⟨_, add_mem a1 b1, by rw [map_add, map_add, ← a2, ← b2]; rfl⟩
  · rintro x y - - ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    exact ⟨_, mul_mem a1 b1, by rw [map_mul, map_mul, ← a2, ← b2]; rfl⟩

theorem exists_liftHom : ∃ f : Unr p →+* Ainf p, ∀ u, Lifts u (f u) := by
  choose f a b using exists_lift (p := p)
  exact ⟨.mk' ⟨⟨f, theta_inj (a 1) (one_mem _) (by simp only [b, map_one, OneMemClass.coe_one])⟩,
    fun x y => theta_inj (a _) (mul_mem (a x) (a y)) (by simp only [b, map_mul, MulMemClass.coe_mul])⟩
    fun x y => theta_inj (a (x + y)) (add_mem (a x) (a y)) (by simp only [b, map_add, AddMemClass.coe_add, MonoidHom.coe_mk, OneHom.coe_mk]),
    fun u => ⟨b u, a u, fun w => WittVector.ext fun i => tiltGaloisFrobeniusAction_per w (coeff_per (a u) i)⟩⟩

def lift : Unr p →+* Ainf p := exists_liftHom.choose

theorem lifts (u : Unr p) : Lifts u (lift u) := exists_liftHom.choose_spec u

theorem lifts_iff {u : Unr p} {a : Ainf p} : Lifts u a ↔ lift u = a :=
  ⟨fun h => theta_inj (lifts u).frob h.frob ((lifts u).theta.trans h.theta.symm), fun h => h ▸ lifts u⟩

theorem exists_lift_eq_teichmuller {r : Fl p} (h : r ∈ per p (Fl p)) : ∃ u, lift u = tm r := by
  obtain ⟨t, a, b⟩ := untilt_per h
  exact ⟨⟨t, Algebra.subset_adjoin a⟩, theta_inj (lifts _).frob (teichmuller_mem_wittFin h)
    ((lifts _).theta.trans (by rw [WittVector.fontaineTheta_teichmuller]; exact b))⟩

theorem isIntegral_unr (u : Unr p) : IsIntegral ℤ_[p] u.1 := by
  refine Algebra.adjoin_le (S := integralClosure ℤ_[p] (Qp p)) ?_ u.2
  rintro t ⟨n, n0, h⟩
  exact ⟨Polynomial.X ^ p ^ n - Polynomial.X, Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow n0.ne' hp.out.one_lt), by simp [h]⟩

theorem isUnit_one_sub {u : Unr p} (h : ‖u.1‖ < 1) : IsUnit (1 - u) := by
  have : (1 - u.1)⁻¹ ∈ Algebra.adjoin ℤ_[p] {u.1} := by
    have : ContinuousSMul ℤ_[p] (Qp p) := continuousSMul_of_algebraMap _ _ (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicInt₆).continuous
    exact (Submodule.isCompact_of_fg (isIntegral_unr u).fg_adjoin_singleton).isClosed.mem_of_tendsto (hasSum_geometric_of_norm_lt_one h)
      (.of_forall fun s => Subalgebra.sum_mem _ fun i _ => pow_mem (Algebra.self_mem_adjoin_singleton _ _) i)
  exact .of_mul_eq_one ⟨_, Algebra.adjoin_le (S := Algebra.adjoin ℤ_[p] (digits p)) (Set.singleton_subset_iff.2 u.2) this⟩
    (Subtype.ext (mul_inv_cancel₀ (a := 1 - u.1) fun e => by simp [← sub_eq_zero.1 e] at h))

theorem p_dvd_unr {u : Unr p} (h : ‖u.1‖ < 1) : (p : Unr p) ∣ u := by
  let I : Ideal (Unr p) := .span {(p : Unr p)}
  obtain ⟨n, n0, e⟩ : Ideal.Quotient.mk I u ∈ per p (Unr p ⧸ I) := by
    rcases subsingleton_or_nontrivial (Unr p ⧸ I) with _ | _
    · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
    have : CharP (Unr p ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    refine Algebra.adjoin_induction (R := ℤ_[p]) (s := digits p) (p := fun u hu => Ideal.Quotient.mk I ⟨u, hu⟩ ∈ perRing p (Unr p ⧸ I))
      ?_ (fun z => ?_) (fun _ _ _ _ a b => (perRing p (Unr p ⧸ I)).add_mem a b) (fun _ _ _ _ a b => (perRing p (Unr p ⧸ I)).mul_mem a b) u.2
    · rintro t ⟨n, n0, h⟩
      exact ⟨n, n0, by rw [← map_pow]; exact congrArg _ (Subtype.ext h)⟩
    · let f : ℤ_[p] →+* Unr p ⧸ I := (Ideal.Quotient.mk I).comp
        ((algebraMap ℤ_[p] (Qp p)).codRestrict (Unr p) (Algebra.adjoin ℤ_[p] (digits p)).algebraMap_mem)
      change f z ∈ _
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (z.appr_spec 1)
      rw [sub_eq_iff_eq_add.1 hw]
      simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow n0.ne' hp.out.one_lt)
  rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton, hm] at e
  refine (isUnit_one_sub (u := u ^ (m + 1)) ?_).dvd_mul_right.1 (e.trans (dvd_of_eq (by ring)))
  rw [Subring.coe_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h m.succ_ne_zero

theorem p_dvd_of_coeff {u : Unr p} (h : (lift u).coeff 0 = 0) : (p : Unr p) ∣ u := by
  obtain ⟨b, hb⟩ := p_dvd_iff.2 h
  apply p_dvd_unr
  rw [← PadicComplex.norm_extends, ← (lifts u).theta, hb, map_mul, map_natCast]
  push_cast
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nOC _)).trans_lt norm_p_lt

end ArtinSoluble.L.Blk.Tilt

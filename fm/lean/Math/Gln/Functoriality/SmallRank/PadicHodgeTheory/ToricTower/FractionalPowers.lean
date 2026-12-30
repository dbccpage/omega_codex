import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
abbrev ε₀ : Fl p := ep p ^ p
def rtF (k : ℕ) : Fl p →+* Fl p := (Pf.O p).rt k
theorem tiltRoot_add_pow (k m : ℕ) (x : Fl p) : rtF (k + m) x ^ p ^ m = rtF k x :=
  (Pf.O p).iterateRoot_add_pow k m x
theorem tiltRoot_pow (k : ℕ) (x : Fl p) : rtF k x ^ p ^ k = x := (Pf.O p).iterateRoot_pow_self k x
theorem Pf.structureMap_tiltRoot (B : Pf p) (k : ℕ) (x : Fl p) : B.s (rtF k x) = B.rt k (B.s x) :=
  (Pf.O p).map_iterateRoot (C := B) B.s k x
variable (p) in
def zeta (k : ℕ) : PadicComplexIntegers₃ p := (rtF k (ε₀ p)).untilt
theorem coeff_zero_tiltRoot (k : ℕ) (x : Fl p) : PreTilt.coeff 0 (rtF k x) = PreTilt.coeff k x := by
  have := PreTilt.coeff_iterate_frobenius 0 k (rtF k x)
  rw [zero_add, ← coe_iterateFrobenius, iterateFrobenius_def, tiltRoot_pow] at this
  exact this.symm
theorem mk_untilt_tiltRoot (k : ℕ) (x : Fl p) :
    Ideal.Quotient.mk _ (rtF k x).untilt = PreTilt.coeff k x :=
  (PreTilt.mk_untilt_eq_coeff_zero _).trans (coeff_zero_tiltRoot k x)
theorem untilt_tiltRoot_add_pow (k m : ℕ) (x : Fl p) :
    (rtF (k + m) x).untilt ^ p ^ m = (rtF k x).untilt := by
  rw [← map_pow, tiltRoot_add_pow]
theorem zeta_pow (k : ℕ) : zeta p k ^ p ^ k = 1 := by
  have := untilt_tiltRoot_add_pow 0 k (ε₀ p)
  rw [zero_add] at this
  exact this.trans (fl1 (p := p)).ep.1
theorem zeta_add (k m : ℕ) : zeta p (k + m) ^ p ^ m = zeta p k := untilt_tiltRoot_add_pow k m _
theorem L.pow_val {M : Type} [Monoid M] {z : M} {k m : ℕ} (h : z ^ p ^ k = 1) (a : ℤ_[p]) :
    z ^ (PadicInt.toZModPow (k + m) a).val = z ^ (PadicInt.toZModPow k a).val := by
  rw [← PadicInt.zmod_cast_comp_toZModPow k (k + m) (Nat.le_add_right _ _), RingHom.comp_apply,
    ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ h]
theorem L.coeff_epsilon_pow_eq_one (k : ℕ) : PreTilt.coeff k (ε₀ p) ^ p ^ k = 1 := by
  rw [← mk_untilt_tiltRoot, ← map_pow]; exact (congrArg _ (zeta_pow k)).trans (map_one _)
def eps (a : ℤ_[p]) : Fl p :=
  (⟨fun k => PreTilt.coeff k (ε₀ p) ^ (PadicInt.toZModPow k a).val, fun k => by
    rw [← pow_mul, mul_comm, pow_mul, PreTilt.coeff_pow_p, L.pow_val (L.coeff_epsilon_pow_eq_one k)]⟩ :
    Perfection (ModP (PadicComplexIntegers₃ p) p) p)
theorem coeff_eps (a : ℤ_[p]) (k : ℕ) :
    PreTilt.coeff k (eps a) = PreTilt.coeff k (ε₀ p) ^ (PadicInt.toZModPow k a).val := rfl
theorem eps_zero : eps (0 : ℤ_[p]) = 1 := Perfection.ext fun k => by
  change PreTilt.coeff k _ = PreTilt.coeff k _
  rw [coeff_eps, map_zero, ZMod.val_zero, pow_zero, map_one]
theorem eps_add (a b : ℤ_[p]) : eps (a + b) = eps a * eps b := Perfection.ext fun k => by
  change PreTilt.coeff k _ = PreTilt.coeff k _
  rw [map_mul, coeff_eps, coeff_eps, coeff_eps, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (L.coeff_epsilon_pow_eq_one k),
    pow_add]
theorem eps_one : eps (1 : ℤ_[p]) = ε₀ p := Perfection.ext fun k => by
  change PreTilt.coeff k _ = PreTilt.coeff k _
  rw [coeff_eps, map_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ (L.coeff_epsilon_pow_eq_one k), pow_one]
theorem untilt_tiltRoot_eps (a : ℤ_[p]) (k : ℕ) :
    (rtF k (eps a)).untilt = zeta p k ^ (PadicInt.toZModPow k a).val := by
  refine sub_eq_zero.1 (haus_dvd (p : PadicComplexIntegers₃ p) fun m => ?_)
  have : (p : PadicComplexIntegers₃ p) ∣ (rtF (k + m) (eps a)).untilt -
      zeta p (k + m) ^ (PadicInt.toZModPow (k + m) a).val := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, mk_untilt_tiltRoot, map_pow, zeta, mk_untilt_tiltRoot, coeff_eps]
  have := dvd_sub_pow_of_dvd_sub this m
  rw [untilt_tiltRoot_add_pow, ← pow_mul, mul_comm, pow_mul, zeta_add, L.pow_val (zeta_pow k)] at this
  exact (pow_dvd_pow _ m.le_succ).trans this
theorem untilt_eps (a : ℤ_[p]) : (eps a).untilt = 1 := by
  have := untilt_tiltRoot_eps a 0
  rwa [show zeta p 0 = 1 by simpa using zeta_pow (p := p) 0, one_pow] at this

variable (p) in
def NatAwayP : AddSubmonoid ℚ where
  carrier := {a | ∃ n m : ℕ, a * p ^ n = m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨n, m, h⟩ ⟨n', m', h'⟩
    exact ⟨n + n', m * p ^ n' + m' * p ^ n, by push_cast; rw [← h, ← h']; ring⟩
def Pf.qp (B : Pf p) (x : B.T) (a : NatAwayP p) : B.T :=
  B.rt a.2.choose (x ^ a.2.choose_spec.choose)
theorem Pf.qp_eq (B : Pf p) (x : B.T) (a : NatAwayP p) {n m : ℕ} (h : (a : ℚ) * p ^ n = m) :
    B.qp x a = B.rt n (x ^ m) := by
  have h' := a.2.choose_spec.choose_spec
  unfold Pf.qp
  generalize a.2.choose_spec.choose = m' at *
  generalize a.2.choose = n' at *
  have e : m' * p ^ n = m * p ^ n' := by
    have : (m' : ℚ) * p ^ n = m * p ^ n' := by rw [← h, ← h']; ring
    exact_mod_cast this
  rw [← B.iterateRoot_add_pow n' n, ← B.iterateRoot_add_pow n n', ← map_pow, ← map_pow, ← pow_mul, ← pow_mul, e,
    add_comm]
theorem Pf.fractionalPow_zero (B : Pf p) (x : B.T) : B.qp x 0 = 1 := by
  rw [B.qp_eq x 0 (n := 0) (m := 0) (by simp), pow_zero, map_one]
theorem Pf.fractionalPow_add (B : Pf p) (x : B.T) (a b : NatAwayP p) : B.qp x (a + b) = B.qp x a * B.qp x b := by
  obtain ⟨n, m, h⟩ := a.2
  obtain ⟨n', m', h'⟩ := b.2
  rw [B.qp_eq x (a + b) (n := n + n') (m := m * p ^ n' + m' * p ^ n)
    (by push_cast; rw [← h, ← h']; ring),
    B.qp_eq x a (n := n + n') (m := m * p ^ n') (by push_cast; rw [← h]; ring),
    B.qp_eq x b (n := n + n') (m := m' * p ^ n) (by push_cast; rw [← h']; ring), pow_add, map_mul]
theorem Pf.mul_fractionalPow (B : Pf p) (x y : B.T) (a : NatAwayP p) : B.qp (x * y) a = B.qp x a * B.qp y a := by
  simp only [Pf.qp, mul_pow, map_mul]
theorem Pf.one_fractionalPow (B : Pf p) (a : NatAwayP p) : B.qp 1 a = 1 := by simp only [Pf.qp, one_pow, map_one]
theorem Pf.map_fractionalPow {B C : Pf p} (f : B.T →+* C.T) (x : B.T) (a : NatAwayP p) :
    f (B.qp x a) = C.qp (f x) a := by rw [Pf.qp, B.map_iterateRoot, map_pow]; rfl
variable (p) in
def iv (n : ℕ) : NatAwayP p := ⟨(p ^ n : ℚ)⁻¹, n, 1, by
  rw [inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)), Nat.cast_one]⟩
theorem Pf.qp_iv_eq_rt (B : Pf p) (x : B.T) (n : ℕ) : B.qp x (iv p n) = B.rt n x := by
  rw [B.qp_eq x _ (n := n) (m := 1) (by
    rw [Nat.cast_one]; exact inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))), pow_one]
variable {d : ℕ}
def Pf.mono (B : Pf p) (τ : Fin d → B.T) : Multiplicative (Fin d → NatAwayP p) →* B.T where
  toFun a := ∏ j, B.qp (τ j) (a.toAdd j)
  map_one' := by simp [B.fractionalPow_zero]
  map_mul' a b := by simp [B.fractionalPow_add, Finset.prod_mul_distrib]
theorem Pf.mono_single (B : Pf p) (τ : Fin d → B.T) (j : Fin d) (n : ℕ) :
    B.mono τ (.ofAdd (Pi.single j (iv p n))) = B.rt n (τ j) := by
  change ∏ i, B.qp (τ i) (Pi.single (M := fun _ => NatAwayP p) j (iv p n) i) = _
  rw [Finset.prod_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, B.fractionalPow_zero]) (by simp),
    Pi.single_eq_same, B.qp_iv_eq_rt]
theorem Pf.map_mono {B C : Pf p} (f : B.T →+* C.T) (τ : Fin d → B.T) (a) :
    f (B.mono τ a) = C.mono (fun j => f (τ j)) a := by
  simp only [Pf.mono, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, Pf.map_fractionalPow]
theorem Pf.mono_mul (B : Pf p) (τ τ' : Fin d → B.T) (a) :
    B.mono (fun j => τ j * τ' j) a = B.mono τ a * B.mono τ' a := by
  simp only [Pf.mono, MonoidHom.coe_mk, OneHom.coe_mk, B.mul_fractionalPow, Finset.prod_mul_distrib]
theorem Pf.mono_one (B : Pf p) (a) : B.mono (fun _ : Fin d => 1) a = 1 := by
  simp only [Pf.mono, MonoidHom.coe_mk, OneHom.coe_mk, B.one_fractionalPow, Finset.prod_const_one]
abbrev Gam (p : ℕ) [Fact p.Prime] (d : ℕ) : Type := Fin d → ℤ_[p]
def tiltMonomial (τ : Fin d → Fl p) : Multiplicative (Fin d → NatAwayP p) →* Fl p := (Pf.O p).mono τ
theorem Pf.structureMap_tiltMonomial (B : Pf p) (τ : Fin d → Fl p) (a) : B.s (tiltMonomial τ a) = B.mono (fun j => B.s (τ j)) a :=
  Pf.map_mono (B := Pf.O p) (C := B) B.s τ a
def chi (γ : Gam p d) : Multiplicative (Fin d → NatAwayP p) →* PadicComplexIntegers₃ p :=
  (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p).comp (tiltMonomial fun j => eps (γ j))
theorem chi_zero (a : Multiplicative (Fin d → NatAwayP p)) : chi (0 : Gam p d) a = 1 := by
  have : tiltMonomial (fun _ : Fin d => (1 : Fl p)) a = 1 :=
    (Pf.O p).mono_one a
  simp only [chi, MonoidHom.comp_apply, Pi.zero_apply, eps_zero, this, map_one]
theorem chi_add (γ γ' : Gam p d) (a) : chi (γ + γ') a = chi γ a * chi γ' a := by
  have : ∀ τ τ' : Fin d → Fl p, tiltMonomial (fun j => τ j * τ' j) a = tiltMonomial τ a * tiltMonomial τ' a :=
    fun τ τ' => (Pf.O p).mono_mul τ τ' a
  simp only [chi, MonoidHom.comp_apply, Pi.add_apply, eps_add, this, map_mul]
theorem chi_single (γ : Gam p d) (j : Fin d) (n : ℕ) :
    chi γ (.ofAdd (Pi.single j (iv p n))) = zeta p n ^ (PadicInt.toZModPow n (γ j)).val :=
  (congrArg (PreTilt.untilt : Fl p →* PadicComplexIntegers₃ p) ((Pf.O p).mono_single (fun j => eps (γ j)) j n)).trans
    (untilt_tiltRoot_eps _ n)

section
variable {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S'']
variable (p) in
abbrev QuotientModP (S : Type) [CommRing S] : Type := S ⧸ span {(p : S)}
omit hp in
theorem QuotientModP.p_zero : (p : QuotientModP p S) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact mem_span_singleton_self _
theorem L.add_pow {A : Type} [CommRing A] (h : (p : A) = 0) (x y : A) : (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp.out x y
  rw [e, h]; ring
theorem L.neg_pow {A : Type} [CommRing A] (h : (p : A) = 0) (x : A) : (-x) ^ p = -x ^ p := by
  have := L.add_pow h x (-x)
  rw [add_neg_cancel, zero_pow hp.out.ne_zero] at this
  linear_combination -this
def QuotientModP.map (g : S →+* S') : QuotientModP p S →+* QuotientModP p S' := Ideal.quotientMap _ g (by simp [span_le])
variable (p) in
def FrobeniusLimitModP (S : Type) [CommRing S] : Subring (ℕ → QuotientModP p S) where
  carrier := {x | ∀ n, x (n + 1) ^ p = x n}
  mul_mem' a b n := by rw [Pi.mul_apply, mul_pow, a, b, Pi.mul_apply]
  one_mem' _ := one_pow _
  add_mem' a b n := by rw [Pi.add_apply, L.add_pow QuotientModP.p_zero, a, b, Pi.add_apply]
  zero_mem' _ := zero_pow hp.out.ne_zero
  neg_mem' a n := by rw [Pi.neg_apply, L.neg_pow QuotientModP.p_zero, a, Pi.neg_apply]
def FrobeniusLimitModP.cf (n : ℕ) : FrobeniusLimitModP p S →+* QuotientModP p S := (Pi.evalRingHom _ n).comp (FrobeniusLimitModP p S).subtype
def tilt (o : PadicComplexIntegers₃ p →+* S) : Pf p where
  T := FrobeniusLimitModP p S
  s := (RingHom.pi fun n => (QuotientModP.map o).comp (PreTilt.coeff n)).codRestrict _ fun x n =>
    (map_pow (QuotientModP.map o) _ _).symm.trans (congrArg _ (PreTilt.coeff_pow_p x n))
  perf := ⟨fun x y h => Subtype.ext (funext fun n => (x.2 n).symm.trans
      ((congrFun (congrArg Subtype.val h) (n + 1)).trans (y.2 n))),
    fun x => ⟨⟨fun n => x.1 (n + 1), fun n => x.2 (n + 1)⟩, Subtype.ext (funext x.2)⟩⟩
  tI := _
  htI := rfl
def tilt.map {o : PadicComplexIntegers₃ p →+* S} {o' : PadicComplexIntegers₃ p →+* S'} (g : S →+* S') (h : g.comp o = o') :
    tilt o ⟶ tilt o' where
  f := (RingHom.pi fun n => (QuotientModP.map g).comp (FrobeniusLimitModP.cf n)).codRestrict _ fun x n =>
    (map_pow (QuotientModP.map g) _ _).symm.trans (congrArg _ (x.2 n))
  hs := by
    subst h
    refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
    change QuotientModP.map g (QuotientModP.map o (PreTilt.coeff n x)) = QuotientModP.map (g.comp o) (PreTilt.coeff n x)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    rw [← hy]; rfl
def tilt.θ (o : PadicComplexIntegers₃ p →+* S) (n : ℕ) : WittVector p (tilt o).T →+* S ⧸ span {(p : S) ^ n} :=
  (Ideal.Quotient.factor (by
    rw [span_singleton_pow]; exact span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))).comp
    ((ghostComponentModPPow n).comp (WittVector.map (FrobeniusLimitModP.cf n)))
def PerfectTestObject.ρ (c : PerfectTestObject p) : c.T →+* QuotientModP p c.A := RingHom.mk' ((Ideal.Quotient.mk _).toMonoidHom.comp c.sh)
  fun x y => by
    change Ideal.Quotient.mk _ (c.sh _) = Ideal.Quotient.mk _ (c.sh _) + Ideal.Quotient.mk _ (c.sh _)
    rw [← map_add, Ideal.Quotient.eq, mem_span_singleton]
    simpa [c.sh_def] using map_dvd c.θ (c.prime_dvd_teichmuller_add_sub x y)
def PerfectTestObject.toTilt₂ (c : PerfectTestObject p) : c.toPf ⟶ tilt c.o where
  f := (RingHom.pi fun n => c.ρ.comp (c.rt n)).codRestrict _ fun x n =>
    (map_pow c.ρ _ _).symm.trans (congrArg _ (c.iterateRoot_succ_pow n x))
  hs := RingHom.ext fun x => Subtype.ext (funext fun n => by
    change Ideal.Quotient.mk _ (c.sh (c.rt n (c.s x))) = QuotientModP.map c.o (PreTilt.coeff n x)
    rw [← c.structureMap_tiltRoot, (basic c).sh_s, ← mk_untilt_tiltRoot]; rfl)
theorem PerfectTestObject.toTilt_bijective (c : PerfectTestObject p) : Function.Bijective c.toTilt₂.f := by
  refine ⟨fun a b h => c.eq_of_sh fun n => mem_span_singleton.1 (Ideal.Quotient.eq.1
    (congrFun (congrArg Subtype.val h) n)), fun x => ?_⟩
  have k : ∀ a b, c.ρ a = c.ρ b ↔ c.t ∣ a - b := fun a b => by
    rw [← c.p_dvd_sh, ← mem_span_singleton]; exact Ideal.Quotient.eq
  have : ∀ n, ∃ v, c.ρ v = x.1 n := fun n => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 n)
    obtain ⟨v, rfl⟩ := (basic c).sh_surj y
    exact ⟨v, hy⟩
  choose v hv using this
  obtain ⟨τ, hτ⟩ := Pf.exists_dvd_iterateRoot_sub_of_compatible c.tp.tz.cpl v fun n => (k _ _).1 (by rw [map_pow, hv, hv, x.2])
  exact ⟨τ, Subtype.ext (funext fun n => ((k _ _).2 (hτ n)).trans (hv n))⟩
def PerfectTestObject.ofTilt (c : PerfectTestObject p) : tilt c.o ⟶ c.toPf where
  f := (RingEquiv.ofBijective _ c.toTilt_bijective).symm.toRingHom
  hs := RingHom.ext fun x => c.toTilt_bijective.1
    (((RingEquiv.ofBijective _ c.toTilt_bijective).apply_symm_apply _).trans
      (RingHom.congr_fun c.toTilt₂.hs x).symm)
def tilt.to {o : PadicComplexIntegers₃ p →+* S} (c : PerfectTestObject p) (g : S →+* c.A) (h : g.comp o = c.o) : tilt o ⟶ c.toPf :=
  tilt.map g h ≫ c.ofTilt
theorem tilt.to_spec {o : PadicComplexIntegers₃ p →+* S} (c : PerfectTestObject p) (g : S →+* c.A) (h : g.comp o = c.o) (x) (n : ℕ) :
    c.ρ (c.rt n ((tilt.to c g h).f x)) = QuotientModP.map g (FrobeniusLimitModP.cf n x) :=
  congrFun (congrArg Subtype.val
    ((RingEquiv.ofBijective _ c.toTilt_bijective).apply_symm_apply ((tilt.map g h).f x))) n
end
end
end PerfectRingCohomology
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime] {c : PerfectTestObject p}
theorem idem_pow {A : Type} [CommRing A] {e : A} (he : IsIdempotentElem e) (x : A) (m : ℕ) :
    (e * x + (1 - e)) ^ m = e * x ^ m + (1 - e) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    linear_combination (x ^ m * x - x ^ m - x + 1) * he.eq
theorem kummer_pow_dvd_sh_mul_dv_of_roots_eq {e τ τ' : c.T} (he : IsIdempotentElem e) (hτ : IsUnit τ) (n : ℕ) (h0 : c.sh τ' = c.sh τ)
    (h : c.sh e * c.sh (c.rt n τ') = c.sh e * c.sh (c.rt n τ)) :
    (p : c.A) ^ n ∣ c.sh e * dv c (c.tm τ' - c.tm τ) := by
  obtain ⟨γ, rfl⟩ : τ ∣ τ' := hτ.dvd
  have u (m) : IsUnit (c.sh (c.rt m τ)) := (hτ.map _).map _
  have h1 : c.sh γ = 1 := (hτ.map c.sh).mul_left_cancel (by rw [← map_mul, h0, mul_one])
  have h2 : c.sh e * c.sh (c.rt n γ) = c.sh e := (u n).mul_left_cancel (by
    rw [map_mul, map_mul] at h; linear_combination h)
  have h3 : c.θ (c.tm γ - 1) = 0 := by rw [map_sub, map_one, ← c.sh_def, h1, sub_self]
  have := divKernelGenerator_pow_sub_one (c := c) (x := c.tm e * c.tm (c.rt n γ) + (1 - c.tm e)) (by
    rw [map_add, map_mul, map_sub, map_one, ← c.sh_def, ← c.sh_def, h2, add_sub_cancel]) (p ^ n)
  rw [idem_pow (he.map c.tm), ← map_pow, c.iterateRoot_pow_self, show c.tm e * c.tm γ + (1 - c.tm e) - 1 =
    c.tm e * (c.tm γ - 1) by ring, divKernelGenerator_mul h3, ← c.sh_def] at this
  rw [map_mul c.tm, ← mul_sub_one, divKernelGenerator_mul h3, mul_left_comm, this]
  push_cast
  exact (dvd_mul_right _ _).mul_left _
theorem pow_dvd_kummerQuotient_of_root_eq {τ τ' : c.T} (hτ : IsUnit τ) (n : ℕ)
    (h : c.sh (c.rt n τ') = c.sh (c.rt n τ)) : (p : c.A) ^ n ∣ dv c (c.tm τ' - c.tm τ) := by
  have := kummer_pow_dvd_sh_mul_dv_of_roots_eq (c := c) IsIdempotentElem.one hτ n (τ' := τ') (by
    rw [← c.iterateRoot_pow_self n τ', ← c.iterateRoot_pow_self n τ, map_pow, map_pow, h]) (by rw [h])
  rwa [map_one, one_mul] at this
open Classical in
def beta (e : Fl p) : PadicComplexIntegers₃ p := if h : xi p ∣ tm e - 1 then θ p h.choose else 0
theorem beta_spec {e : Fl p} (h : e.untilt = 1) : ∃ m, tm e - 1 = xi p * m ∧ θ p m = beta e := by
  have : xi p ∣ tm e - 1 := by
    rw [← Ideal.mem_span_singleton, ← (ai (p := p)).ker, RingHom.mem_ker, map_sub, map_one,
      sub_eq_zero, ← h]
    exact WittVector.fontaineTheta_teichmuller e
  exact ⟨_, this.choose_spec, by rw [beta, dif_pos this]⟩
theorem dv_tm_sub_one {e : Fl p} (h : e.untilt = 1) : dv c (c.tm (c.s e) - 1) = c.o (beta e) := by
  obtain ⟨m, h1, h2⟩ := beta_spec h
  have := congrArg (WittVector.map c.s) h1
  rw [map_sub, map_one, map_mul, c.xi_eq, WittVector.map_teichmuller] at this
  rw [this, divKernelGenerator_generator_mul, ← h2]
  exact (RingHom.congr_fun c.ho m).symm
theorem dv_tm_pow_mul_sub {e : Fl p} (h : e.untilt = 1) (τ : c.T) (b : ℕ) :
    dv c (c.tm (c.s e ^ b * τ) - c.tm τ) = c.sh τ * (b * c.o (beta e)) := by
  have h1 : c.θ (c.tm (c.s e)) = 1 := by rw [← c.sh_def, (basic c).sh_s, h, map_one]
  rw [map_mul, map_pow, ← sub_one_mul, mul_comm, divKernelGenerator_mul (by rw [map_sub, map_pow, h1]; simp),
    divKernelGenerator_pow_sub_one h1, dv_tm_sub_one h, c.sh_def]
theorem pow_dvd_dv_eps_sub {τ : c.T} (hτ : IsUnit τ) (a : ℤ_[p]) (n : ℕ) : (p : c.A) ^ n ∣
    dv c (c.tm (c.s (eps a) * τ) - c.tm τ) -
      c.sh τ * (((PadicInt.toZModPow n a).val : ℕ) * c.o (beta (ε₀ p))) := by
  have h : (ε₀ p).untilt = 1 := (fl1 (p := p)).ep.1
  have k (e : Fl p) (m) : c.sh (c.rt m (c.s e)) = c.o ((Pf.O p).rt m e : Fl p).untilt :=
    (congrArg c.sh ((Pf.O p).map_iterateRoot (C := c.toPf) c.s m e).symm).trans ((basic c).sh_s _)
  have s1 : c.sh (c.s (ε₀ p)) = 1 := by rw [(basic c).sh_s, h, map_one]
  rw [← dv_tm_pow_mul_sub h, ← dv_sub_eq_dv_sub_sub_dv_sub (by rw [← c.sh_def, ← c.sh_def, map_mul, (basic c).sh_s, untilt_eps]; simp)
    (by rw [← c.sh_def, ← c.sh_def, map_mul, map_pow, s1]; simp)]
  refine pow_dvd_kummerQuotient_of_root_eq (IsUnit.mul (IsUnit.pow _ (((basic c).sh_unit _).1 (s1 ▸ isUnit_one))) hτ) n ?_
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, k, k]
  exact congrArg (· * _) ((congrArg c.o (untilt_tiltRoot_eps a n)).trans (map_pow _ _ _))
end
end PerfectRingCohomology.K
end

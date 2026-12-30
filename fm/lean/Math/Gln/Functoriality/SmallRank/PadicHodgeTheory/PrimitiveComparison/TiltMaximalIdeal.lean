import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.BarComplex
section

open Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_nonneg₃ (x : Fl p) : 0 ≤ nF x := norm_nonneg _
theorem tiltNorm_one₂ : nF (1 : Fl p) = 1 := by
  have h := (fl1 (p := p)).mul 1 1; rw [mul_one] at h
  have h0 : nF (1 : Fl p) ≠ 0 := fun e => one_ne_zero (((fl1 (p := p)).zero 1).1 e)
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
theorem tiltNorm_le_one (x : Fl p) : nF x ≤ 1 := by
  have := ((fl1 (p := p)).dvd 1 x).1 (one_dvd x); rwa [tiltNorm_one₂] at this
theorem tiltNorm_pow₂ (x : Fl p) (n : ℕ) : nF (x ^ n) = nF x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tiltNorm_one₂]
  | succ n ih => rw [pow_succ, (fl1 (p := p)).mul, ih, pow_succ]
theorem tiltNorm_lt_one_of_pow {x : Fl p} {n : ℕ} (hn : n ≠ 0) (h : nF x ^ n < 1) : nF x < 1 := by
  by_contra h'
  exact absurd h (not_lt.2 (one_le_pow₀ (not_lt.1 h')))
variable (p) in
def mF : Ideal (Fl p) where
  carrier := {x | nF x < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt ((fl1 (p := p)).add a b) (max_lt ha hb)
  zero_mem' := by
    show nF 0 < 1; rw [((fl1 (p := p)).zero 0).2 rfl]; exact one_pos
  smul_mem' c x hx := by
    show nF (c * x) < 1; rw [(fl1 (p := p)).mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (tiltNorm_nonneg₃ x) (tiltNorm_le_one c)) hx
theorem mem_tiltMaximalIdeal (x : Fl p) : x ∈ mF p ↔ nF x < 1 := Iff.rfl
variable (p) in
def TiltResidueField : Pf p where
  T := Fl p ⧸ mF p
  s := Ideal.Quotient.mk _
  perf := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      dsimp only at h
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← sub_pow_char] at h
      rw [Ideal.Quotient.eq]
      exact tiltNorm_lt_one_of_pow (Fact.out : p.Prime).ne_zero (by rw [← tiltNorm_pow₂]; exact h)
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ ((frobeniusEquiv (Fl p) p).symm y), by
        dsimp only; rw [← map_pow]; congr 1; exact (frobeniusEquiv (Fl p) p).apply_symm_apply y⟩
  tI := span {Ideal.Quotient.mk (mF p) (pb p)}
  htI := rfl
theorem dec (N : ℕ) : ∀ a : Ainf p, WittVector.map (Ideal.Quotient.mk (mF p)) a = 0 →
    ∃ c : ℕ → Fl p, (∀ j, c j ∈ mF p) ∧
      (p : Ainf p) ^ N ∣ a - ∑ j ∈ Finset.range N, (p : Ainf p) ^ j * tm (c j) := by
  induction N with
  | zero => intro a _; exact ⟨fun _ => 0, fun _ => zero_mem _, by simp⟩
  | succ N ih =>
    intro a ha
    have h0 : a.coeff 0 ∈ mF p := by
      have := congrArg (fun w => w.coeff 0) ha
      simp only [WittVector.map_coeff, WittVector.zero_coeff] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have key : ∃ a' : Ainf p, a - tm (a.coeff 0) = p * a' := ((Pf.O p).W_dvd (a - tm (a.coeff 0))).2 (by
      show WittVector.constantCoeff (a - tm (a.coeff 0)) = 0
      rw [map_sub]; exact sub_eq_zero.2 (WittVector.teichmuller_coeff_zero p _).symm)
    obtain ⟨a', ha'⟩ := key
    have h' : WittVector.map (Ideal.Quotient.mk (mF p)) a' = 0 := (TiltResidueField p).wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by
      have e := congrArg (WittVector.map (Ideal.Quotient.mk (mF p))) ha'
      rw [map_sub, ha, WittVector.map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.2 h0,
        WittVector.teichmuller_zero, sub_zero, map_mul, map_natCast] at e
      exact e.symm)
    obtain ⟨c, hc, d, hd⟩ := ih a' h'
    refine ⟨fun j => if j = 0 then a.coeff 0 else c (j - 1), fun j => by
      by_cases hj : j = 0 <;> simp [hj, h0, hc], d, ?_⟩
    rw [Finset.sum_range_succ']
    simp only [if_pos, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, pow_zero, one_mul]
    have e1 : ∑ j ∈ Finset.range N, (p : Ainf p) ^ (j + 1) * tm (c j) =
        p * ∑ j ∈ Finset.range N, (p : Ainf p) ^ j * tm (c j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    linear_combination ha' + (p : Ainf p) * hd
end
end PerfectRingCohomology.Q
end
section

open Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ep_sub_one_mem_mF : ep p - 1 ∈ mF p := by
  have h := (fl1 (p := p)).epsilonValuation (ep p) (fl1 (p := p)).ep.1 (fl1 (p := p)).ep.2
  refine tiltNorm_lt_one_of_pow (n := p - 1) (by have := (Fact.out : p.Prime).two_le; omega) ?_
  rw [h]; exact norm_p_lt
theorem muOne_teichmuller_expansion (N : ℕ) : ∃ c : ℕ → Fl p, (∀ j, c j ∈ mF p) ∧
    (p : Ainf p) ^ N ∣ mu1 p - ∑ j ∈ Finset.range N, (p : Ainf p) ^ j * tm (c j) := by
  refine dec N (mu1 p) ?_
  rw [mu1, map_sub, map_one, WittVector.map_teichmuller,
    show Ideal.Quotient.mk (mF p) (ep p) = 1 from by
      rw [← map_one (Ideal.Quotient.mk (mF p)), Ideal.Quotient.eq]; exact ep_sub_one_mem_mF,
    map_one, sub_self]
variable {R : Type} [CommRing R] [Algebra (Ainf p) R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
theorem muOne_smul_eq_zero_of_almost_zero (n : ℕ) (hp : ∀ y : M, (p : R) ^ n • y = 0) (y : M)
    (hy : ∀ x : Fl p, nF x < 1 → algebraMap (Ainf p) R (tm x) • y = 0) :
    algebraMap (Ainf p) R (mu1 p) • y = 0 := by
  obtain ⟨c, hc, d, hd⟩ := muOne_teichmuller_expansion (p := p) n
  rw [show mu1 p = ∑ j ∈ Finset.range n, (p : Ainf p) ^ j * tm (c j) + p ^ n * d by rw [← hd]; ring,
    map_add, add_smul, map_sum, Finset.sum_smul]
  have h1 : ∀ j ∈ Finset.range n, algebraMap (Ainf p) R ((p : Ainf p) ^ j * tm (c j)) • y = 0 :=
    fun j _ => by rw [map_mul, mul_smul, hy _ (hc j), smul_zero]
  have h2 : algebraMap (Ainf p) R ((p : Ainf p) ^ n * d) • y = 0 := by
    rw [map_mul, mul_comm, mul_smul, map_pow, map_natCast, hp, smul_zero]
  rw [Finset.sum_eq_zero h1, h2, add_zero]
theorem muOne_smul_mem_range_of_almost_surjective (n : ℕ) (f : M →ₗ[R] N) (hp : ∀ z : N, (p : R) ^ n • z = 0)
    (hs : ∀ x : Fl p, nF x < 1 → ∀ z, ∃ y, f y = algebraMap (Ainf p) R (tm x) • z) (z : N) :
    ∃ y, f y = algebraMap (Ainf p) R (mu1 p) • z := by
  obtain ⟨c, hc, d, hd⟩ := muOne_teichmuller_expansion (p := p) n
  choose y hy using fun j => hs (c j) (hc j) z
  refine ⟨∑ j ∈ Finset.range n, (p : R) ^ j • y j, ?_⟩
  rw [show mu1 p = ∑ j ∈ Finset.range n, (p : Ainf p) ^ j * tm (c j) + p ^ n * d by rw [← hd]; ring,
    map_add, add_smul, map_sum (algebraMap (Ainf p) R), Finset.sum_smul, map_sum f]
  rw [show algebraMap (Ainf p) R ((p : Ainf p) ^ n * d) • z = 0 by
    rw [map_mul, mul_comm, mul_smul, map_pow, map_natCast, hp, smul_zero], add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hy j, map_mul, mul_smul, map_pow, map_natCast]
theorem isoUp_muOne_of_almostIso (n : ℕ) (f : M →ₗ[R] N) (hM : ∀ y : M, (p : R) ^ n • y = 0)
    (hN : ∀ z : N, (p : R) ^ n • z = 0) (h : IsAlmostIso p f) : IsoUp (algebraMap (Ainf p) R (mu1 p)) f :=
  ⟨fun y hy => muOne_smul_eq_zero_of_almost_zero n hM y fun x hx => (h x hx).1 y hy, muOne_smul_mem_range_of_almost_surjective n f hN fun x hx => (h x hx).2⟩
end
end PerfectRingCohomology.Q
end
section

open Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {R : Type} [CommRing R]
variable {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type*} [AddCommGroup A1] [Module R A1] [AddCommGroup A2]
  [Module R A2] [AddCommGroup A3] [Module R A3] [AddCommGroup A4] [Module R A4] [AddCommGroup A5]
  [Module R A5] [AddCommGroup B1] [Module R B1] [AddCommGroup B2] [Module R B2] [AddCommGroup B3]
  [Module R B3] [AddCommGroup B4] [Module R B4] [AddCommGroup B5] [Module R B5]
  {a1 : A1 →ₗ[R] A2} {a2 : A2 →ₗ[R] A3} {a3 : A3 →ₗ[R] A4} {a4 : A4 →ₗ[R] A5}
  {b1 : B1 →ₗ[R] B2} {b2 : B2 →ₗ[R] B3} {b3 : B3 →ₗ[R] B4} {b4 : B4 →ₗ[R] B5}
  {f1 : A1 →ₗ[R] B1} {f2 : A2 →ₗ[R] B2} {f3 : A3 →ₗ[R] B3} {f4 : A4 →ₗ[R] B4} {f5 : A5 →ₗ[R] B5}
theorem five_c (c : R)
    (hA2 : ∀ y, a2 (a1 y) = 0) (hA3 : ∀ y, a3 y = 0 → ∃ y', a2 y' = y)
    (hA4 : ∀ y, a4 y = 0 → ∃ y', a3 y' = y) (hB2 : ∀ z, b2 z = 0 → ∃ z', b1 z' = z)
    (hB3 : ∀ z, b3 z = 0 → ∃ z', b2 z' = z) (hB4 : ∀ z, b4 (b3 z) = 0)
    (s1 : ∀ y, f2 (a1 y) = b1 (f1 y)) (s2 : ∀ y, f3 (a2 y) = b2 (f2 y))
    (s3 : ∀ y, f4 (a3 y) = b3 (f3 y)) (s4 : ∀ y, f5 (a4 y) = b4 (f4 y))
    (h1 : ∀ z, ∃ y, f1 y = c • z) (h2 : IsoUp c f2) (h4 : IsoUp c f4)
    (h5 : ∀ y, f5 y = 0 → c • y = 0) : IsoUp (c ^ 3) f3 := by
  refine ⟨fun y hy => ?_, fun z => ?_⟩
  · have e4 : c • a3 y = 0 := h4.1 _ (by rw [s3, hy, map_zero])
    obtain ⟨y2, hy2⟩ := hA3 (c • y) (by rw [map_smul, e4])
    obtain ⟨z1, hz1⟩ := hB2 (f2 y2) (by rw [← s2, hy2, map_smul, hy, smul_zero])
    obtain ⟨y1, hy1⟩ := h1 z1
    have e2 : c • (c • y2 - a1 y1) = 0 := h2.1 _ (by
      rw [map_sub, map_smul, s1, hy1, map_smul, hz1, sub_self])
    have : c ^ 3 • y = c • a2 (c • y2 - a1 y1) := by
      rw [map_sub, hA2, sub_zero, map_smul, hy2, smul_smul, smul_smul]; ring_nf
    rw [this, ← map_smul, e2, map_zero]
  · obtain ⟨y4, hy4⟩ := h4.2 (b3 z)
    have e5 : c • a4 y4 = 0 := h5 _ (by rw [s4, hy4, map_smul, hB4, smul_zero])
    obtain ⟨y3, hy3⟩ := hA4 (c • y4) (by rw [map_smul, e5])
    obtain ⟨z2, hz2⟩ := hB3 (c ^ 2 • z - f3 y3) (by
      rw [map_sub, ← s3, hy3, map_smul, map_smul, hy4, smul_smul, sq, sub_self])
    obtain ⟨y2, hy2⟩ := h2.2 z2
    refine ⟨a2 y2 + c • y3, ?_⟩
    rw [map_add, s2, hy2, map_smul, hz2, map_smul, smul_sub, smul_smul, ← pow_succ', sub_add_cancel]
theorem isoUp_mul {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (d : R) {f : M →ₗ[R] N} (h : IsoUp c f) : IsoUp (c * d) f :=
  ⟨fun y hy => by rw [mul_comm, mul_smul, h.1 y hy, smul_zero], fun z => by
    obtain ⟨y, hy⟩ := h.2 (d • z); exact ⟨y, by rw [hy, smul_smul]⟩⟩
variable {p : ℕ} [Fact p.Prime] [Algebra (Ainf p) R]
theorem root_pow (x : Fl p) : ((frobeniusEquiv (Fl p) p).symm x) ^ p = x :=
  (frobeniusEquiv (Fl p) p).apply_symm_apply x
theorem cube (x : Fl p) (hx : nF x < 1) : ∃ y w : Fl p, nF y < 1 ∧ tm x = tm y ^ 3 * tm w := by
  set y := (frobeniusEquiv (Fl p) p).symm ((frobeniusEquiv (Fl p) p).symm x)
  have hy : y ^ p ^ 2 = x := by rw [sq, pow_mul, root_pow, root_pow]
  refine ⟨y, y ^ (p ^ 2 - 3), tiltNorm_lt_one_of_pow (n := p ^ 2)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) ?_, ?_⟩
  · rw [← tiltNorm_pow₂, hy]; exact hx
  · have h4 : 3 ≤ p ^ 2 := by have := (Fact.out : p.Prime).two_le; nlinarith
    rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_cancel' h4, hy]
theorem five_a
    (hA2 : ∀ y, a2 (a1 y) = 0) (hA3 : ∀ y, a3 y = 0 → ∃ y', a2 y' = y)
    (hA4 : ∀ y, a4 y = 0 → ∃ y', a3 y' = y) (hB2 : ∀ z, b2 z = 0 → ∃ z', b1 z' = z)
    (hB3 : ∀ z, b3 z = 0 → ∃ z', b2 z' = z) (hB4 : ∀ z, b4 (b3 z) = 0)
    (s1 : ∀ y, f2 (a1 y) = b1 (f1 y)) (s2 : ∀ y, f3 (a2 y) = b2 (f2 y))
    (s3 : ∀ y, f4 (a3 y) = b3 (f3 y)) (s4 : ∀ y, f5 (a4 y) = b4 (f4 y))
    (h1 : ∀ x : Fl p, nF x < 1 → ∀ z, ∃ y, f1 y = algebraMap (Ainf p) R (tm x) • z)
    (h2 : IsAlmostIso p f2) (h4 : IsAlmostIso p f4)
    (h5 : ∀ x : Fl p, nF x < 1 → ∀ y, f5 y = 0 → algebraMap (Ainf p) R (tm x) • y = 0) : IsAlmostIso p f3 := by
  intro x hx
  obtain ⟨y, w, hy, e⟩ := cube x hx
  have := five_c (algebraMap (Ainf p) R (tm y)) hA2 hA3 hA4 hB2 hB3 hB4 s1 s2 s3 s4 (h1 y hy)
    (h2 y hy) (h4 y hy) (h5 y hy)
  rw [e, map_mul, map_pow]; exact isoUp_mul _ this
end
end PerfectRingCohomology.Q
end
section

open Function Ideal PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev σZ : ℤ_[p] →+* AmaxRing p := (algebraMap (Ainf p) (AmaxRing p)).comp (algebraMap ℤ_[p] (Ainf p))
variable (p) in
@[reducible] def algebraPadicIntAmax : Algebra ℤ_[p] (AmaxRing p) := (σZ p).toAlgebra
attribute [local instance] algebraPadicIntAmax
section
variable {M N : Type*} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module (AmaxRing p) N]
def aOf (u : M →ₛₗ[σZ p] N) : AmaxRing p ⊗[ℤ_[p]] M →ₗ[AmaxRing p] N where
  toFun := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m : AmaxRing p => AddMonoidHom.mk' (fun x => m • u x) fun x y => by
      rw [map_add, smul_add]) fun m m' => by ext x; simp [add_smul])
    fun r m x => by
      change (r • m) • u x = m • u (r • x)
      rw [Algebra.smul_def, map_smulₛₗ, mul_comm, mul_smul]; rfl
  map_add' := map_add _
  map_smul' c t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      rw [TensorProduct.smul_tmul']
      change (c • m) • u x = c • (m • u x)
      rw [smul_smul]; rfl
    | add t t' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
theorem aOf_tmul (u : M →ₛₗ[σZ p] N) (m : AmaxRing p) (x : M) : aOf u (m ⊗ₜ x) = m • u x := rfl
theorem aOf_one (u : M →ₛₗ[σZ p] N) (x : M) : aOf u (1 ⊗ₜ x) = u x := one_smul _ _
end
theorem Mo_eq_zero_of_p_pow_mul_eq_zero (k : ℕ) (y : AmaxRing p) (h : (p : AmaxRing p) ^ k * y = 0) : y = 0 := G.amax_eq_zero_of_p_pow_mul_eq_zero (Pf.O p) k y h
theorem amaxRing_flat : Module.Flat ℤ_[p] (AmaxRing p) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro y ⟨⟨r, hr⟩, hy⟩
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  change r • y = 0 at hy
  rw [Submodule.mem_bot]
  have e := PadicInt.unitCoeff_spec hr0
  rw [Algebra.smul_def, e, map_mul, map_pow, map_natCast, mul_assoc] at hy
  refine Mo_eq_zero_of_p_pow_mul_eq_zero r.valuation y ?_
  have hu : IsUnit (algebraMap ℤ_[p] (AmaxRing p) (PadicInt.unitCoeff hr0)) := (Units.isUnit _).map _
  exact (hu.mul_right_eq_zero).1 hy
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def aMaxQuotientMulPPow (n m : ℕ) : AmaxModPowFunctor p m ⟶ AmaxModPowFunctor p (n + m) where
  app B := ModuleCat.ofHom (B.pm n m)
  naturality B C f := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective m x
    change C.pm n m (Pf.Mqm f m (B.mq m y)) = Pf.Mqm f (n + m) (B.pm n m (B.mq m y))
    rw [G.pm_mq_eq_mq_pow_mul, Pf.amaxQuotientMap_mk, Pf.amaxQuotientMap_mk, G.pm_mq_eq_mq_pow_mul]
    congr 1
    rw [map_mul, map_pow, map_natCast])
variable (hX : PerfectTestObject p ⥤ Type)
theorem shortExact_amax_mod_pow (n m : ℕ) : FunctorShortExact (Functor.whiskerLeft (CategoryOfElements.π hX)
      (Functor.whiskerLeft (PerfectTestObject.pf p) (aMaxQuotientMulPPow (p := p) n m)))
    (Functor.whiskerLeft (CategoryOfElements.π hX) (Functor.whiskerLeft (PerfectTestObject.pf p)
      (AmaxModPowFunctor.r (p := p) (Nat.le_add_right n m)))) where
  inj c := G.amaxMulPow_injective _ n m
  ex c := G.amaxMulPow_exact_reduction _ n m
  surj c := fun x => by
    obtain ⟨y, rfl⟩ := (c.1.toPf).amaxQuotientMk_surjective n x
    exact ⟨(c.1.toPf).mq (n + m) y, rfl⟩
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)
abbrev MM (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ hX.Elements) (onE hX (AmaxModPowFunctor p n)) i
abbrev whM {k k' : ℕ} (a : AmaxModPowFunctor p k ⟶ AmaxModPowFunctor p k') : onE hX (AmaxModPowFunctor p k) ⟶ onE hX (AmaxModPowFunctor p k') :=
  Functor.whiskerLeft (CategoryOfElements.π hX) (Functor.whiskerLeft (PerfectTestObject.pf p) a)
abbrev whL {k k' : ℕ} (a : Lam p k ⟶ Lam p k') :
    CategoryOfElements.π hX ⋙ Lam p k ⟶ CategoryOfElements.π hX ⋙ Lam p k' :=
  Functor.whiskerLeft (CategoryOfElements.π hX) a
structure CompatibleComparisonMaps where
  u : ∀ n, (ab ℤ_[p]).obj (CategoryOfElements.π hX ⋙ Lam p n) ⟶ (ab (AmaxRing p)).obj (onE hX (AmaxModPowFunctor p n))
  semi : ∀ n, Semi (σZ p) (u n)
  cs : ∀ n m, (ab ℤ_[p]).map (whL hX (locallyConstantMulPow (Nat.le_add_left m n))) ≫ u (n + m) =
    u m ≫ (ab (AmaxRing p)).map (whM hX (aMaxQuotientMulPPow n m))
  cr : ∀ n m, u (n + m) ≫ (ab (AmaxRing p)).map (whM hX (AmaxModPowFunctor.r (Nat.le_add_right n m))) =
    (ab ℤ_[p]).map (whL hX (Lam.r (Nat.le_add_right n m))) ≫ u n
variable {hX} (D : CompatibleComparisonMaps hX)
def CompatibleComparisonMaps.U (i n : ℕ) : LL hX i n →ₛₗ[σZ p] MM hX i n := FunctorExtGroup.semilinearMap₂ (D.u n) (D.semi n)
theorem CompatibleComparisonMaps.U_s (i n m : ℕ) (x : LL hX i m) : D.U i (n + m) (FunctorExtGroup.map (whL hX (locallyConstantMulPow (Nat.le_add_left m n))) x) =
    FunctorExtGroup.map (whM hX (aMaxQuotientMulPPow n m)) (D.U i m x) :=
  (post_post x _ _).trans ((congrArg (fun w => Ext.comp x (Ext.mk₀ w) (add_zero i)) (D.cs n m)).trans
    (post_post x _ _).symm)
theorem CompatibleComparisonMaps.U_r (i n m : ℕ) (x : LL hX i (n + m)) :
    FunctorExtGroup.map (whM hX (AmaxModPowFunctor.r (Nat.le_add_right n m))) (D.U i (n + m) x) =
      D.U i n (FunctorExtGroup.map (whL hX (Lam.r (Nat.le_add_right n m))) x) :=
  (post_post x _ _).trans ((congrArg (fun w => Ext.comp x (Ext.mk₀ w) (add_zero i)) (D.cr n m)).trans
    (post_post x _ _).symm)
theorem CompatibleComparisonMaps.U_δ (i n m : ℕ) (x : LL hX i n) :
    D.U (i + 1) m (FunctorExtGroup.δ (shortExact_zmod_pow hX n m) _ i x) = FunctorExtGroup.δ (shortExact_amax_mod_pow hX n m) _ i (D.U i n x) :=
  FunctorShortExact.nat (shortExact_zmod_pow hX n m) (shortExact_amax_mod_pow hX n m) (D.u m) (D.u (n + m)) (D.u n) (D.cs n m).symm (D.cr n m) x
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.Q
noncomputable section
attribute [local instance] algebraPadicIntAmax
variable {p : ℕ} [Fact p.Prime] {hX : PerfectTestObject p ⥤ Type} (D : CompatibleComparisonMaps hX)
abbrev CompatibleComparisonMaps.A (i n : ℕ) : AmaxRing p ⊗[ℤ_[p]] LL hX i n →ₗ[AmaxRing p] MM hX i n := aOf (D.U i n)
theorem exact_baseChange_amaxRing {N N' N'' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N''] [Module ℤ_[p] N]
    [Module ℤ_[p] N'] [Module ℤ_[p] N''] {f : N →ₗ[ℤ_[p]] N'} {g : N' →ₗ[ℤ_[p]] N''} (h : Exact f g) :
    Exact (f.baseChange (AmaxRing p)) (g.baseChange (AmaxRing p)) := by
  have := amaxRing_flat (p := p)
  exact Module.Flat.lTensor_exact (AmaxRing p) h
theorem sqA {N N' : Type*} [AddCommGroup N] [AddCommGroup N'] [Module ℤ_[p] N] [Module ℤ_[p] N']
    {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module (AmaxRing p) M] [Module (AmaxRing p) M']
    (U : N →ₛₗ[σZ p] M) (U' : N' →ₛₗ[σZ p] M') (f : N →ₗ[ℤ_[p]] N') (g : M →ₗ[AmaxRing p] M')
    (h : ∀ x, U' (f x) = g (U x)) (t : AmaxRing p ⊗[ℤ_[p]] N) : aOf U' (f.baseChange (AmaxRing p) t) = g (aOf U t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m x => rw [LinearMap.baseChange_tmul, aOf_tmul, aOf_tmul, h, map_smul]
  | add t t' a b => rw [map_add, map_add, a, b, map_add (aOf U), map_add g]
theorem kill_tensor {N : Type*} [AddCommGroup N] [Module ℤ_[p] N] (n : ℕ) (hN : ∀ x : N, (p : ℤ_[p]) ^ n • x = 0)
    (t : AmaxRing p ⊗[ℤ_[p]] N) : (p : AmaxRing p) ^ n • t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m x =>
    rw [TensorProduct.smul_tmul', show (p : AmaxRing p) ^ n • m = ((p : ℤ_[p]) ^ n) • m by
      rw [Algebra.smul_def, Algebra.smul_def, map_pow, map_natCast, map_pow, map_natCast],
      TensorProduct.smul_tmul, hN,
      TensorProduct.tmul_zero]
  | add t t' a b => rw [smul_add, a, b, add_zero]
theorem p_pow_smul_id_amaxModPowFunctor (n : ℕ) : ((p : AmaxRing p) ^ n) • 𝟙 (AmaxModPowFunctor p n) = 0 := by
  ext B x
  obtain ⟨y, rfl⟩ := B.amaxQuotientMk_surjective n x
  change (p : AmaxRing p) ^ n • B.mq n y = 0
  rw [← map_smul, Algebra.smul_def, map_pow, map_natCast, G.amaxModPow_mk_eq_zero_iff]
  exact dvd_mul_right _ _
theorem amaxModPow_cohomology_p_pow_smul (i n : ℕ) (x : MM hX i n) : (p : AmaxRing p) ^ n • x = 0 := by
  have hz : Functor.whiskerLeft (CategoryOfElements.π hX) (Functor.whiskerLeft (PerfectTestObject.pf p)
      ((p : AmaxRing p) ^ n • 𝟙 (AmaxModPowFunctor p n))) = (p : AmaxRing p) ^ n • 𝟙 (onE hX (AmaxModPowFunctor p n)) := rfl
  rw [FunctorExtGroup.smul_def, ← hz, p_pow_smul_id_amaxModPowFunctor]
  exact functorExtGroup_map_zero₂ x
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.Q
noncomputable section
attribute [local instance] algebraPadicIntAmax
variable {p : ℕ} [Fact p.Prime] {hX : PerfectTestObject p ⥤ Type} (D : CompatibleComparisonMaps hX)

theorem AIso_succ_of_AIso_of_AIso_one (n : ℕ) (hn : ∀ i, IsAlmostIso p (D.A i n)) (h1 : ∀ i, IsAlmostIso p (D.A i 1)) (i : ℕ) :
    IsAlmostIso p (D.A i (n + 1)) := by
  have hA3 := exact_baseChange_amaxRing (p := p) (FunctorExtGroup.ex₂ (shortExact_zmod_pow hX n 1) (ZZ hX.Elements) i)
  have hA4 := exact_baseChange_amaxRing (p := p) (FunctorExtGroup.ex₃ (shortExact_zmod_pow hX n 1) (ZZ hX.Elements) i)
  have hB3 := FunctorExtGroup.ex₂ (shortExact_amax_mod_pow hX n 1) (ZZ hX.Elements) i
  have hB4 := FunctorExtGroup.ex₃ (shortExact_amax_mod_pow hX n 1) (ZZ hX.Elements) i
  have s2 := sqA (D.U i 1) (D.U i (n + 1)) _ _ (D.U_s i n 1)
  have s3 := sqA (D.U i (n + 1)) (D.U i n) _ _ fun x => (D.U_r i n 1 x).symm
  have s4 := sqA (D.U i n) (D.U (i + 1) 1) _ _ (D.U_δ i n 1)
  have h5 : ∀ x : Fl p, nF x < 1 → ∀ y, D.A (i + 1) 1 y = 0 → algebraMap (Ainf p) (AmaxRing p) (tm x) • y = 0 :=
    fun x hx y hy => (h1 (i + 1) x hx).1 y hy
  cases i with
  | zero =>
    refine five_a (A1 := PUnit.{1}) (B1 := PUnit.{1}) (a1 := 0) (b1 := 0) (f1 := 0)
      (fun _ => by simp) (fun y hy => (hA3 y).1 hy) (fun y hy => (hA4 y).1 hy) (fun z hz => ?_)
      (fun z hz => (hB3 z).1 hz) (fun z => hB4.apply_apply_eq_zero z) (fun _ => by simp) s2 s3 s4
      (fun x _ z => ⟨0, Subsingleton.elim _ _⟩) (h1 0) (hn 0) h5
    exact ⟨PUnit.unit, (FunctorExtGroup.inj₀ (shortExact_amax_mod_pow hX n 1) (ZZ hX.Elements) (hz.trans (map_zero _).symm)).symm ▸ rfl⟩
  | succ j =>
    have hA2 := exact_baseChange_amaxRing (p := p) (FunctorExtGroup.ex₁ (shortExact_zmod_pow hX n 1) (ZZ hX.Elements) j)
    have hB2 := FunctorExtGroup.ex₁ (shortExact_amax_mod_pow hX n 1) (ZZ hX.Elements) j
    have s1 := sqA (D.U j n) (D.U (j + 1) 1) _ _ (D.U_δ j n 1)
    exact five_a (fun y => hA2.apply_apply_eq_zero y) (fun y hy => (hA3 y).1 hy) (fun y hy => (hA4 y).1 hy)
      (fun z hz => (hB2 z).1 hz) (fun z hz => (hB3 z).1 hz) (fun z => hB4.apply_apply_eq_zero z)
      s1 s2 s3 s4 (fun x hx => (hn j x hx).2) (h1 (j + 1)) (hn (j + 1)) h5
theorem almost_iso_all_levels (h1 : ∀ i, IsAlmostIso p (D.A i 1)) : ∀ n i, IsAlmostIso p (D.A i n)
  | 0 => fun i x _ => ⟨fun y _ => by
      have := kill_tensor 0 (zModPow_cohomology_p_pow_smul hX i 0) y; rw [pow_zero, one_smul] at this; rw [this, smul_zero],
    fun z => ⟨0, by have := amaxModPow_cohomology_p_pow_smul (hX := hX) i 0 z; rw [pow_zero, one_smul] at this; rw [this, smul_zero, map_zero]⟩⟩
  | n + 1 => AIso_succ_of_AIso_of_AIso_one D n (almost_iso_all_levels h1 n) h1
theorem iso_of (h1 : ∀ i, IsAlmostIso p (D.A i 1)) (i : ℕ) : ∃ k : ℕ, ∀ n, ∃ a : AmaxRing p ⊗[ℤ_[p]] LL hX i n →ₗ[AmaxRing p] MM hX i n,
    (∀ x, a (1 ⊗ₜ x) = D.U i n x) ∧ IsoUp (algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ k) a :=
  ⟨1, fun n => ⟨D.A i n, aOf_one _, by
    rw [pow_one]; exact isoUp_muOne_of_almostIso n _ (kill_tensor n (zModPow_cohomology_p_pow_smul hX i n)) (amaxModPow_cohomology_p_pow_smul i n) (almost_iso_all_levels D h1 n i)⟩⟩
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p)
def lcM : LocallyConstant (PrimeSpectrum c.A) ℤ →+* c.toPf.M :=
  Classical.choose ((PerfectRingCohomology.lc c).hom c.toPf.M (algebraMap (WittVector p c.T) c.toPf.M) ℤ (Int.castRingHom _))
theorem locallyConstantToAmax_eq (χ) : lcM c χ = c.lc (algebraMap (WittVector p c.T) c.toPf.M) (Int.castRingHom _) χ :=
  Classical.choose_spec ((PerfectRingCohomology.lc c).hom c.toPf.M (algebraMap (WittVector p c.T) c.toPf.M) ℤ
    (Int.castRingHom _)) χ
def tl {n : ℕ} (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) : LocallyConstant (PrimeSpectrum c.A) ℤ :=
  φ.map fun a => (a.val : ℤ)
theorem intLift_cast_zmod {n : ℕ} (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) (q) :
    ((tl c φ q : ℤ) : ZMod (p ^ n)) = φ q := by
  change (((φ q).val : ℤ) : ZMod (p ^ n)) = φ q
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
theorem locallyConstantToAmax_mod_eq_zero (n : ℕ) (χ : LocallyConstant (PrimeSpectrum c.A) ℤ)
    (h : ∀ q, ((χ q : ℤ) : ZMod (p ^ n)) = 0) : c.toPf.mq n (lcM c χ) = 0 := by
  have e : χ = ((p ^ n : ℕ) : LocallyConstant (PrimeSpectrum c.A) ℤ) * χ.map (· / ((p ^ n : ℕ) : ℤ)) :=
    LocallyConstant.ext fun q => by
      change χ q = ((p ^ n : ℕ) : ℤ) * (χ q / ((p ^ n : ℕ) : ℤ))
      exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h q))).symm
  rw [e, map_mul, map_natCast, G.amaxModPow_mk_eq_zero_iff, Nat.cast_pow]
  exact dvd_mul_right _ _
theorem locallyConstantToAmax_mod_congr (n : ℕ) (χ χ' : LocallyConstant (PrimeSpectrum c.A) ℤ)
    (h : ∀ q, ((χ q : ℤ) : ZMod (p ^ n)) = ((χ' q : ℤ) : ZMod (p ^ n))) :
    c.toPf.mq n (lcM c χ) = c.toPf.mq n (lcM c χ') := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact locallyConstantToAmax_mod_eq_zero c n _ fun q => by
    change (((χ q - χ' q : ℤ)) : ZMod (p ^ n)) = 0
    rw [Int.cast_sub, h, sub_self]
def uc (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) : c.toPf.AmaxModPow n :=
  Ideal.Quotient.mk (span {(p : c.toPf.M) ^ n}) (lcM c (tl c φ))
theorem uc_eq_mq_lcM_tl (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    uc c n φ = c.toPf.mq n (lcM c (tl c φ)) := rfl
theorem zModToAmaxModPow_add (n : ℕ) (φ ψ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    uc c n (φ + ψ) = uc c n φ + uc c n ψ := by
  rw [uc_eq_mq_lcM_tl, uc_eq_mq_lcM_tl, uc_eq_mq_lcM_tl, ← map_add, ← map_add]
  exact locallyConstantToAmax_mod_congr c n _ _ fun q => by
    change ((tl c (φ + ψ) q : ℤ) : ZMod (p ^ n)) = (((tl c φ q + tl c ψ q : ℤ)) : ZMod (p ^ n))
    rw [Int.cast_add, intLift_cast_zmod, intLift_cast_zmod, intLift_cast_zmod]; rfl
theorem sigma_cong (n : ℕ) (a : ℤ_[p]) :
    ∃ b : ℤ_[p], a = ((PadicInt.toZModPow n a).val : ℤ_[p]) + (p : ℤ_[p]) ^ n * b := by
  have : a - ((PadicInt.toZModPow n a).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at this
  obtain ⟨b, hb⟩ := this
  exact ⟨b, by rw [← hb]; ring⟩
theorem uc_padicInt_smul (n : ℕ) (a : ℤ_[p]) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
    uc c n (a • φ) = σZ p a • uc c n φ := by
  let _ : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  set N := (PadicInt.toZModPow n a).val
  have h1 : uc c n (a • φ) = c.toPf.mq n ((N : c.toPf.M) * lcM c (tl c φ)) := by
    rw [uc_eq_mq_lcM_tl, ← map_natCast (lcM c), ← map_mul]
    refine locallyConstantToAmax_mod_congr c n _ _ fun q => ?_
    change ((tl c (a • φ) q : ℤ) : ZMod (p ^ n)) = (((N * tl c φ q : ℤ)) : ZMod (p ^ n))
    rw [intLift_cast_zmod, Int.cast_mul, intLift_cast_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
  rw [h1, uc_eq_mq_lcM_tl, ← map_smul (c.toPf.mq n), Algebra.smul_def, G.amaxModPow_mk_eq_iff]
  obtain ⟨b, hb⟩ := sigma_cong (p := p) n a
  have e : algebraMap (AmaxRing p) c.toPf.M (σZ p a) = N + (p : c.toPf.M) ^ n * algebraMap (AmaxRing p) c.toPf.M (σZ p b) := by
    conv_lhs => rw [hb]
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, map_natCast, map_natCast]
  rw [e]
  exact ⟨-(algebraMap (AmaxRing p) c.toPf.M (σZ p b) * lcM c (tl c φ)), by ring⟩
theorem amaxMap_algebraMap {B C : Pf p} (f : B ⟶ C) (w : WittVector p B.T) :
    Pf.AmaxAlgHom f (algebraMap (WittVector p B.T) B.M w) = algebraMap (WittVector p C.T) C.M (WittVector.map f.f w) := by
  change padicCompletionMap₂ p _ (algebraMap B.M0 (PadicCompletionRing₂ p B.M0) (algebraMap (WittVector p B.T) B.M0 w)) =
    algebraMap C.M0 (PadicCompletionRing₂ p C.M0) (algebraMap (WittVector p C.T) C.M0 (WittVector.map f.f w))
  rw [padicCompletionMap₂, compMap_of]
  have e : Pf.mP f.f (algebraMap (WittVector p B.T) B.WittAwayP w) =
      algebraMap (WittVector p C.T) C.WittAwayP (WittVector.map f.f w) := IsLocalization.map_eq _ _
  exact congrArg _ (Subtype.ext e)
theorem locallyConstantToAmax_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') (χ : LocallyConstant (PrimeSpectrum c.A) ℤ) :
    Pf.AmaxAlgHom a.f (lcM c χ) = lcM c' (a.lc χ) := by
  rw [locallyConstantToAmax_eq, locallyConstantToAmax_eq]
  have h := (PerfectRingCohomology.lc c).nat c' a c.toPf.M c'.toPf.M (algebraMap (WittVector p c.T) c.toPf.M)
    (algebraMap (WittVector p c'.T) c'.toPf.M) (Pf.AmaxAlgHom a.f).toRingHom (RingHom.ext fun w => amaxMap_algebraMap a.f w) ℤ
    (Int.castRingHom _) χ
  refine h.trans ?_
  congr 1
  funext k; exact map_intCast _ k
theorem Mqm_uc_eq_uc_Lam_map {c c' : PerfectTestObject p} (a : c ⟶ c') (n : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n))) :
    Pf.Mqm a.f n (uc c n φ) = uc c' n ((Lam p n).map a φ) := by
  rw [uc_eq_mq_lcM_tl, Pf.amaxQuotientMap_mk, locallyConstantToAmax_naturality]; rfl
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p)
theorem uc_map_mulP_eq_pm_uc (n m : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ m))) :
    uc c (n + m) (φ.map (zmodMulPow (Nat.le_add_left m n))) = c.toPf.pm n m (uc c m φ) := by
  rw [uc_eq_mq_lcM_tl, uc_eq_mq_lcM_tl]
  rw [G.pm_mq_eq_mq_pow_mul, ← map_natCast (lcM c), ← map_pow, ← map_mul]
  refine locallyConstantToAmax_mod_congr c (n + m) _ _ fun q => ?_
  change ((tl c (φ.map (zmodMulPow (Nat.le_add_left m n))) q : ℤ) : ZMod (p ^ (n + m))) =
    (((((p : ℕ) : ℤ) ^ n * tl c φ q : ℤ)) : ZMod (p ^ (n + m)))
  rw [intLift_cast_zmod, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  change zmodMulPow (Nat.le_add_left m n) (φ q) = _
  rw [zmodMulPow_apply, Nat.add_sub_cancel]
  change _ = _ * (((φ q).val : ℤ) : ZMod (p ^ (n + m)))
  rw [Int.cast_natCast]
theorem Mqr_uc_eq_uc_map_redP (n m : ℕ) (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ (n + m)))) :
    c.toPf.Mqr (Nat.le_add_right n m) (uc c (n + m) φ) = uc c n (φ.map (zmodPowReduction₃ (Nat.le_add_right n m))) := by
  rw [uc_eq_mq_lcM_tl, uc_eq_mq_lcM_tl]
  rw [Pf.amaxQuotientReduce_mk]
  refine locallyConstantToAmax_mod_congr c n _ _ fun q => ?_
  rw [intLift_cast_zmod]
  change (((φ q).val : ℤ) : ZMod (p ^ n)) = ZMod.cast (φ q)
  rw [Int.cast_natCast, ZMod.cast_eq_val]
variable (hX : PerfectTestObject p ⥤ Type)
def uD : CompatibleComparisonMaps hX where
  u n := semiMk (σ := σZ p) (F := CategoryOfElements.π hX ⋙ Lam p n) (F' := onE hX (AmaxModPowFunctor p n))
    (fun c => { toFun := uc c.1 n, map_add' := zModToAmaxModPow_add c.1 n, map_smul' := uc_padicInt_smul c.1 n })
    (fun {c c'} a x => (Mqm_uc_eq_uc_Lam_map a.1 n x).symm)
  semi n := semiMk_semi _ _
  cs n m := by ext c x; exact congrArg ULift.up (uc_map_mulP_eq_pm_uc c.1 n m x.down)
  cr n m := by ext c x; exact congrArg ULift.up (Mqr_uc_eq_uc_map_redP c.1 n m x.down)
end
end PerfectRingCohomology.Q
end

import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.RamifiedWittVectors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors
theorem smod_span_pow_iff_pow_dvd_sub {R : Type} [CommRing R] (π : R) (c : ℕ) (x y : R) : x ≡ y [SMOD (Ideal.span {π} ^ c • ⊤ : Submodule R R)] ↔ π ^ c ∣ x - y := by
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
theorem pow_dvd_sub_of_successive_pow_dvd {R : Type} [CommRing R] (π : R) (f : ℕ → R) (h : ∀ n, π ^ n ∣ f (n + 1) - f n) {m n : ℕ} (hm : m ≤ n) : π ^ m ∣ f n - f m := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih => simpa using dvd_add ((pow_dvd_pow π hn).trans (h n)) ih
theorem exists_adic_limit_of_pow_dvd_sub {R : Type} [CommRing R] (π : R) [hc : IsAdicComplete (Ideal.span {π}) R] (f : ℕ → R) (h : ∀ n, π ^ n ∣ f (n + 1) - f n) :
    ∃ L, ∀ n, π ^ n ∣ f n - L := by
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := f) fun {m n} hm => (smod_span_pow_iff_pow_dvd_sub ..).2 (dvd_sub_comm.1 (pow_dvd_sub_of_successive_pow_dvd π f h hm))
  exact ⟨L, fun n => (smod_span_pow_iff_pow_dvd_sub ..).1 (hL n)⟩
theorem isAdicComplete_span_singleton_of_limits {R : Type} [CommRing R] (π : R) (h1 : ∀ x, (∀ n, π ^ n ∣ x) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ n, π ^ n ∣ f (n + 1) - f n) → ∃ L, ∀ n, π ^ n ∣ f n - L) : IsAdicComplete (Ideal.span {π}) R where
  haus' x hx := h1 x fun n => by simpa using (smod_span_pow_iff_pow_dvd_sub ..).1 (hx n)
  prec' f hf := by
    obtain ⟨L, hL⟩ := h2 f fun n => dvd_sub_comm.1 ((smod_span_pow_iff_pow_dvd_sub ..).1 (hf (Nat.le_succ n)))
    exact ⟨L, fun n => (smod_span_pow_iff_pow_dvd_sub ..).2 (hL n)⟩
private theorem free {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype ι] (b : Module.Basis ι A B) (π : A)
    [IsAdicComplete (Ideal.span {π}) A] : IsAdicComplete (Ideal.span {algebraMap A B π}) B := by
  have e : ∀ n x, algebraMap A B π ^ n ∣ x ↔ ∀ i, π ^ n ∣ b.repr x i := fun n x => by
    rw [← map_pow]
    constructor
    · rintro ⟨y, rfl⟩ i
      rw [← Algebra.smul_def]; simp
    · intro h
      rw [← b.sum_repr x]
      exact Finset.dvd_sum fun i _ => by rw [Algebra.smul_def]; exact (_root_.map_dvd _ (h i)).mul_right _
  refine isAdicComplete_span_singleton_of_limits _ (fun x hx => b.ext_elem fun i => ?_) fun f hf => ?_
  · simpa using eq_zero_of_forall_pow_dvd_of_isAdicComplete π _ fun n => (e n x).1 (hx n) i
  · choose L hL using fun i => exists_adic_limit_of_pow_dvd_sub π (fun n => b.repr (f n) i) fun n => by simpa using (e n _).1 (hf n) i
    exact ⟨b.equivFun.symm L, fun n => (e n _).2 fun i => by
      rw [map_sub, Finsupp.sub_apply, ← b.equivFun_apply (b.equivFun.symm L), LinearEquiv.apply_symm_apply]; exact hL i n⟩
private theorem root {B : Type} [CommRing B] (π l : B) (d : ℕ) (h : π ∣ l ^ d) (h' : l ∣ π) (hd : 1 ≤ d)
    [IsAdicComplete (Ideal.span {π}) B] : IsAdicComplete (Ideal.span {l}) B := by
  have e : ∀ n, π ^ n ∣ l ^ (d * n) := fun n => by rw [pow_mul]; exact pow_dvd_pow_of_dvd h n
  refine isAdicComplete_span_singleton_of_limits _ (fun x hx => eq_zero_of_forall_pow_dvd_of_isAdicComplete π x fun n => (e n).trans (hx _)) fun f hf => ?_
  obtain ⟨L, hL⟩ := exists_adic_limit_of_pow_dvd_sub π (fun n => f (d * n)) fun n => (e n).trans (pow_dvd_sub_of_successive_pow_dvd l f hf (by nlinarith))
  refine ⟨L, fun n => ?_⟩
  simpa using dvd_sub ((pow_dvd_pow_of_dvd h' n).trans (hL n)) (pow_dvd_sub_of_successive_pow_dvd l f hf (Nat.le_mul_of_pos_left n hd))
private theorem dom {B : Type} [CommRing B] (l : B) (hp : Prime l) (hr : ∀ x, l * x = 0 → x = 0)
    [IsAdicComplete (Ideal.span {l}) B] : IsDomain B := by
  have : Nontrivial B := ⟨_, _, hp.ne_zero⟩
  have hr' : ∀ n x, l ^ n * x = 0 → x = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun x hx => hr x (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  have e : ∀ x, x ≠ 0 → ∃ n y, x = l ^ n * y ∧ ¬ l ∣ y := fun x hx => by
    by_contra hc
    refine hx (eq_zero_of_forall_pow_dvd_of_isAdicComplete l x fun c => ?_)
    induction c with
    | zero => simp
    | succ c ih =>
      obtain ⟨y, rfl⟩ := ih
      rw [pow_succ]
      refine mul_dvd_mul_left _ ?_
      by_contra hy
      exact hc ⟨c, y, rfl, hy⟩
  have : NoZeroDivisors B := ⟨fun {a b} h => by
    by_contra hc
    rw [not_or] at hc
    obtain ⟨n, x, rfl, hx⟩ := e a hc.1
    obtain ⟨m, y, rfl, hy⟩ := e b hc.2
    have := hr' (n + m) (x * y) (by rw [← h]; ring)
    exact (hp.dvd_or_dvd (this ▸ dvd_zero l)).elim hx hy⟩
  exact NoZeroDivisors.to_isDomain B
theorem d1_holds : D1 := by
  intro p hp E ⟨hm, hd, hE⟩ R _ _ _ _
  have hM := hm.map (Int.castRingHom (WittVector p R))
  let b := (AdjoinRoot.powerBasis' hM).basis
  have c1 := free b (p : WittVector p R)
  rw [map_natCast] at c1
  obtain ⟨G, hG⟩ : C (p : ℤ) ∣ X ^ E.natDegree - E := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    rw [coeff_sub, coeff_X_pow]
    rcases lt_trichotomy i E.natDegree with h | rfl | h
    · simpa [h.ne] using Ideal.mem_span_singleton.1 (hE.mem h)
    · simp [hm.coeff_natDegree]
    · simp [h.ne', coeff_eq_zero_of_natDegree_lt h]
  have g0 : E.coeff 0 = -(p * G.coeff 0) := by
    have := congrArg (coeff · 0) hG
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, if_neg (by omega : ¬ 0 = E.natDegree)] at this
    linear_combination -this
  have g1 : IsCoprime (p : ℤ) (G.coeff 0) := (Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd.2 fun h => hE.notMem (by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, g0, dvd_neg, sq]; exact mul_dvd_mul_left _ h)
  have e1 : la p E R ^ E.natDegree = p * aeval (la p E R) G := by
    have := congrArg (aeval (la p E R)) hG
    simpa [aeval_ramifiedRoot_eq_zero] using this
  have j1 : (p : RamifiedWittVector₂ p E R) ∈ (⊥ : Ideal _).jacobson := IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
  have j2 : la p E R ∈ (⊥ : Ideal _).jacobson := Ideal.isRadical_jacobson _ ⟨_, e1 ▸ Ideal.mul_mem_right _ _ j1⟩
  have u : IsUnit (aeval (la p E R) G) := by
    obtain ⟨a, c, h⟩ := g1
    have h2 := congrArg (Int.cast : ℤ → RamifiedWittVector₂ p E R) h
    have h3 := congrArg (aeval (la p E R)) (X_mul_divX_add G)
    simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at h3
    push_cast at h2
    have := Ideal.mem_jacobson_bot.1 (sub_mem (Ideal.mul_mem_right (c * aeval (la p E R) G.divX) _ j2) (Ideal.mul_mem_right (a : RamifiedWittVector₂ p E R) _ j1)) 1
    refine isUnit_of_mul_isUnit_right (x := (c : RamifiedWittVector₂ p E R)) ?_
    convert this using 1
    rw [← h3]; linear_combination h2
  have as : Associated (la p E R ^ E.natDegree) p := by rw [e1]; exact associated_mul_unit_left _ _ u
  have lp : la p E R ∣ p := (dvd_pow_self _ (by omega)).trans as.dvd
  have c2 := root _ _ _ as.symm.dvd lp hd
  have rg : ∀ x, la p E R * x = 0 → x = 0 := fun x hx => b.ext_elem fun i => by
    obtain ⟨y, hy⟩ := lp
    have : (p : WittVector p R) • x = 0 := by rw [Algebra.smul_def, map_natCast, hy, mul_right_comm, hx, zero_mul]
    have := congrArg (b.repr · i) this
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at this ⊢
    exact WittVector.eq_zero_of_p_mul_eq_zero _ (by rwa [mul_comm])
  have h0 : aeval (0 : R) E = 0 := by rw [← coeff_zero_eq_aeval_zero', g0]; simp
  have k : RingHom.ker (lf E (WittVector.constantCoeff (p := p) (R := R)) 0 h0) = Ideal.span {la p E R} := by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 (ramifiedWittLift_root ..))
    induction x using AdjoinRoot.induction_on with
    | ih g =>
      rw [← X_mul_divX_add g, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hx ⊢
      rw [RingHom.mem_ker, map_add, map_mul, ramifiedWittLift_root, ramifiedWittLift_of, zero_mul, zero_add, ← RingHom.mem_ker, WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hx
      refine Ideal.mem_span_singleton.2 (dvd_add (Dvd.intro _ rfl) (lp.trans ?_))
      simpa using map_dvd (AdjoinRoot.of _) hx
  have nt : Nontrivial (RamifiedWittVector₂ p E R) := (lf E (WittVector.constantCoeff (p := p) (R := R)) 0 h0).domain_nontrivial
  have n0 : la p E R ≠ 0 := fun h => one_ne_zero (rg 1 (by rw [h, zero_mul]))
  refine ⟨fun R' _ f => ⟨mp E f, ovr_mp E f, fun F hF => ext' E (hF.1.trans (ramifiedWittMap_root ..).symm) fun w => (hF.2 w).trans (mp_of ..).symm⟩,
    dom _ ((Ideal.span_singleton_prime n0).1 (k ▸ RingHom.ker_isPrime _)) rg, n0, c2, as, _, fun x => ?_, k⟩
  rw [ramifiedWittLift_of]; simp
end PadicSections.G.FunctionFieldLanglands.DworkTheory

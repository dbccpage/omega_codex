import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.SplitInertPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.EulerPolynomialLogarithm
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.Holomorphy
set_option autoImplicit false
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open DworkFamily.St ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

theorem natpow_cpow (N m : ℕ) (s : ℂ) : (((N ^ m : ℕ) : ℂ)) ^ s = ((N : ℂ) ^ s) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

theorem sqrt_sq_c (x : ℝ) (hx : 0 ≤ x) : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

variable {k : Fld} [NumberField k] [IsCMField k]

def Tm (a : (places k).P → ℂ) (u : ℂ) (p : (places k).P) : ℂ :=
  mu p * sh a u p / (Real.sqrt (deg p) : ℂ) + sh a u p * sh a u (bar p) / 2

def pt (w : (places k).V) (b : Bool) (hb : b = true → (places k).split w) (m : ℕ+) : (places k).P :=
  ⟨(w, b, m), hb⟩

theorem X_eq (N : ℕ) (hN : 0 < N) (u : ℂ) : (N : ℂ) ^ (-(1 + 2 * u)) = ((N : ℂ))⁻¹ * ((N : ℂ) ^ (-u)) ^ 2 := by
  have h0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show -(1 + 2 * u) = (-1 : ℂ) + (-u + -u) by ring, Complex.cpow_add _ _ h0, Complex.cpow_add _ _ h0,
    Complex.cpow_neg_one, sq]

theorem sq_sqrt_mul (m N : ℕ) : ((Real.sqrt ((m : ℝ) * (N : ℝ) ^ m) : ℝ) : ℂ) ^ 2 = (m : ℂ) * (N : ℂ) ^ m := by
  rw [sqrt_sq_c _ (by positivity)]; push_cast; ring

theorem alg_split (PA PB Y s : ℂ) (m : ℕ) (Nc : ℂ) (hs : s ^ 2 = (m : ℂ) * Nc ^ m) (hs0 : s ≠ 0)
    (hm0 : (m : ℂ) ≠ 0) (hN0 : Nc ≠ 0) :
    PA / s * Y ^ m * (PB / s * Y ^ m) / 2 = PA * PB * (Nc⁻¹ * Y ^ 2) ^ m / m / 2 := by
  rw [mul_pow, inv_pow, ← pow_mul]
  field_simp
  rw [show (Y ^ m) ^ 2 = Y ^ (2 * m) by rw [← pow_mul, mul_comm], hs]
  ring

theorem local_split (w : (places k).V) (hs : (places k).split w) (t : RamanujanSelberg.Pl k → Multiset ℂ)
    (a : (places k).P → ℂ)
    (ha : ∀ p, pl p = w → a p = psum (t (wOf p)) (deg p) /
      (Real.sqrt ((deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ))
    (u : ℂ) (hconv : ∀ x ∈ t w.1, ∀ y ∈ t (conjOf w.1),
      ‖x * y * ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-(1 + 2 * u))‖ < 1) :
    ∃ L, HasSum (fun p => if pl p = w then Tm a u p else 0) L ∧
      Complex.exp L = (eulerProductValue (multisetTensor (t w.1) (t (conjOf w.1))) (((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-(1 + 2 * u))))⁻¹ := by
  set N : ℕ := Ideal.absNorm w.1.asIdeal with hNd
  have hN : 0 < N := by rw [hNd]; exact lt_of_lt_of_le (by norm_num) (ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w.1)
  set X : ℂ := (N : ℂ) ^ (-(1 + 2 * u)) with hX
  set A := t w.1
  set B := t (conjOf w.1)
  obtain ⟨L, hL, hE⟩ := euler_split A B X hconv
  set g : ℕ → ℂ := fun m => psum A m * psum B m * X ^ m / m with hg
  have hNc : Ideal.absNorm (conjOf w.1).asIdeal = N := ArtinGaloisProofs.g1true.absNorm_conjOf w.1
  have hval : ∀ (b : Bool) (hb : b = true → (places k).split w) (m : ℕ+), Tm a u (pt w b hb m) = g m / 2 := by
    intro b hb m
    have hpl : pl (pt w b hb m) = w := rfl
    have hmu : mu (pt w b hb m) = 0 := by unfold mu; rw [if_neg]; rintro ⟨h, -⟩; exact h hs
    have hbar : bar (pt w b hb m) = pt w (!b) (fun _ => hs) m := by
      have := (dif_pos hs : bar (pt w b hb m) = ⟨(w, !b, m), fun _ => hs⟩)
      exact this
    have hnm : ∀ (b' : Bool) (hb' : b' = true → (places k).split w), nm (pt w b' hb' m) = N ^ (m : ℕ) := fun _ _ => rfl
    have hw : ∀ (b' : Bool) (hb' : b' = true → (places k).split w),
        a (pt w b' hb' m) = psum (if b' then B else A) m /
          (Real.sqrt ((m : ℕ) * (N : ℝ) ^ (m : ℕ)) : ℂ) := by
      intro b' hb'
      rw [ha _ rfl]
      cases b' with
      | false => rfl
      | true =>
        have e : wOf (pt w true hb' m) = conjOf w.1 := rfl
        rw [e, hNc]; rfl
    unfold Tm
    rw [hmu, hbar]
    unfold sh
    rw [hnm, hnm, hw, hw, natpow_cpow]
    simp only [hg]
    rw [hX, X_eq N hN u]
    have hm0 : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.pos.ne'
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hs2 := sq_sqrt_mul (m : ℕ) N
    have hsq0 : ((Real.sqrt ((m : ℕ) * (N : ℝ) ^ (m : ℕ)) : ℝ) : ℂ) ≠ 0 := by
      intro h
      have h2 := hs2
      rw [h, zero_pow two_ne_zero] at h2
      exact (mul_ne_zero hm0 (pow_ne_zero _ hN0)) h2.symm
    rw [zero_mul, zero_div, zero_add]
    cases b <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] <;>
      rw [alg_split _ _ _ _ _ _ hs2 hsq0 hm0 hN0]
    ring
  have hg0 : ∀ x ∉ Set.range (PNat.val), g x = 0 := by
    intro x hx
    have : x = 0 := by
      by_contra h; exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    simp [hg, this]
  have hLp : HasSum (fun m : ℕ+ => g m) L := (PNat.coe_injective.hasSum_iff hg0).2 hL
  have hside : ∀ (b : Bool) (hb : b = true → (places k).split w),
      HasSum (fun p : (places k).P => if pl p = w ∧ p.1.2.1 = b then Tm a u p else 0) (L / 2) := by
    intro b hb
    have hinj : Function.Injective (pt w b hb) := by
      intro m m' h
      have := congrArg (fun p : (places k).P => p.1.2.2) h
      exact this
    have hsupp : ∀ x ∉ Set.range (pt w b hb), (if pl x = w ∧ x.1.2.1 = b then Tm a u x else 0) = 0 := by
      intro x hx
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hx ⟨x.1.2.2, by
        apply Subtype.ext
        show (w, b, x.1.2.2) = x.1
        rw [← h2]
        have h1' : x.1.1 = w := h1
        rw [← h1']⟩
    refine (hinj.hasSum_iff hsupp).1 ?_
    refine (hLp.div_const 2).congr_fun fun m => ?_
    simp only [Function.comp]
    rw [if_pos ⟨rfl, rfl⟩, hval b hb m]
  refine ⟨L, ?_, hE⟩
  have hsum := (hside false (fun h => absurd h (by simp))).add (hside true (fun _ => hs))
  rw [add_halves] at hsum
  refine hsum.congr_fun fun p => ?_
  by_cases h : pl p = w
  · rw [if_pos h]
    cases hb : p.1.2.1 <;> simp [h]
  · rw [if_neg h, if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1), add_zero]

theorem alg_i (P Z q r : ℂ) (m : ℕ) (c : ℂ) (_hc : c = 1 ∨ c = 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) :
    c * (P / (q * r ^ m) * Z ^ m) / q + P / (q * r ^ m) * Z ^ m * (P / (q * r ^ m) * Z ^ m) / 2 =
      c * (P * (r⁻¹ * Z) ^ m / q ^ 2) + P ^ 2 * ((r⁻¹ * Z) ^ 2) ^ m / q ^ 2 / 2 := by
  simp only [mul_pow, inv_pow, ← pow_mul]
  field_simp
  ring

theorem local_inert (w : (places k).V) (hs : ¬ (places k).split w) (t : RamanujanSelberg.Pl k → Multiset ℂ)
    (a : (places k).P → ℂ)
    (ha : ∀ p, pl p = w → a p = psum (t (wOf p)) (deg p) /
      (Real.sqrt ((deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ))
    (u : ℂ) (h1 : ∀ x ∈ t w.1, ‖x * ((((Real.sqrt (Ideal.absNorm w.1.asIdeal) : ℝ) : ℂ))⁻¹ *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-u))‖ < 1)
    (h2 : ∀ c ∈ pairs (t w.1), ‖c * ((((Real.sqrt (Ideal.absNorm w.1.asIdeal) : ℝ) : ℂ))⁻¹ *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-u)) ^ 2‖ < 1) :
    ∃ L, HasSum (fun p => if pl p = w then Tm a u p else 0) L ∧
      Complex.exp L = (eulerProductValue (t w.1) ((((Real.sqrt (Ideal.absNorm w.1.asIdeal) : ℝ) : ℂ))⁻¹ *
        ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-u)) * eulerProductValue (pairs (t w.1))
          (((((Real.sqrt (Ideal.absNorm w.1.asIdeal) : ℝ) : ℂ))⁻¹ * ((Ideal.absNorm w.1.asIdeal : ℕ) : ℂ) ^ (-u)) ^ 2))⁻¹ := by
  set N : ℕ := Ideal.absNorm w.1.asIdeal with hNd
  have hN : 0 < N := by rw [hNd]; exact lt_of_lt_of_le (by norm_num) (ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w.1)
  set r : ℂ := ((Real.sqrt N : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  have hr2 : r ^ 2 = (N : ℂ) := by rw [hr, sqrt_sq_c _ (by positivity)]; norm_cast
  set Z : ℂ := (N : ℂ) ^ (-u) with hZ
  set Y : ℂ := r⁻¹ * Z with hY
  set A := t w.1
  obtain ⟨L, hL, hE⟩ := euler_inert A Y h1 h2
  set g : ℕ → ℂ := fun m => (if Odd m then psum A m * Y ^ m / m else 0) + psum A m ^ 2 * (Y ^ 2) ^ m / m / 2 with hg
  have hf : false = true → (places k).split w := fun h => absurd h Bool.false_ne_true
  have hval : ∀ m : ℕ+, Tm a u (pt w false hf m) = g m := by
    intro m
    have hbar : bar (pt w false hf m) = pt w false hf m := dif_neg hs
    have hnm : nm (pt w false hf m) = N ^ (m : ℕ) := rfl
    have hq : ((Real.sqrt ((m : ℕ) * (N : ℝ) ^ (m : ℕ)) : ℝ) : ℂ) = ((Real.sqrt (m : ℕ) : ℝ) : ℂ) * r ^ (m : ℕ) := by
      rw [hr, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast ((N : ℝ)), ← Real.rpow_mul (by positivity), mul_comm ((m : ℕ) : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      push_cast; ring
    have hw : a (pt w false hf m) = psum A m / (((Real.sqrt (m : ℕ) : ℝ) : ℂ) * r ^ (m : ℕ)) := by
      rw [ha _ rfl, ← hq]; rfl
    have hqm : ((Real.sqrt (m : ℕ) : ℝ) : ℂ) ^ 2 = ((m : ℕ) : ℂ) := by
      rw [sqrt_sq_c _ (by positivity)]; push_cast; ring
    have hq0 : ((Real.sqrt (m : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast m.pos)).ne'
    unfold Tm
    rw [hbar]
    unfold sh
    rw [hnm, hw, natpow_cpow]
    have hdeg : ((Real.sqrt (deg (pt w false hf m)) : ℝ) : ℂ) = ((Real.sqrt (m : ℕ) : ℝ) : ℂ) := rfl
    rw [hdeg]
    simp only [hg]
    rw [← hqm, ← hZ]
    have hmu : mu (pt w false hf m) = if Odd (m : ℕ) then 1 else 0 := by
      unfold mu
      by_cases ho : Odd (m : ℕ)
      · rw [if_pos ⟨hs, ho⟩, if_pos ho]
      · rw [if_neg (fun h => ho h.2), if_neg ho]
    rw [hmu]
    have key := alg_i (psum A m) Z (((Real.sqrt (m : ℕ) : ℝ) : ℂ)) r (m : ℕ) (if Odd (m : ℕ) then 1 else 0)
      (by split_ifs <;> simp) hq0 hr0
    rw [key]
    split_ifs <;> ring
  have hg0 : ∀ x ∉ Set.range (PNat.val), g x = 0 := by
    intro x hx
    have : x = 0 := by
      by_contra h; exact hx ⟨⟨x, Nat.pos_of_ne_zero h⟩, rfl⟩
    simp [hg, this]
  have hLp : HasSum (fun m : ℕ+ => g m) L := (PNat.coe_injective.hasSum_iff hg0).2 hL
  have hinj : Function.Injective (pt w false hf) := by
    intro m m' h
    have := congrArg (fun p : (places k).P => p.1.2.2) h
    exact this
  have hsupp : ∀ x ∉ Set.range (pt w false hf), (if pl x = w then Tm a u x else 0) = 0 := by
    intro x hx
    rw [if_neg]
    intro h1
    have h2 : x.1.2.1 = false := by
      cases hb : x.1.2.1
      · rfl
      · exact absurd (h1 ▸ x.2 hb) hs
    exact hx ⟨x.1.2.2, by
      apply Subtype.ext
      show (w, false, x.1.2.2) = x.1
      rw [← h2]
      have h1' : x.1.1 = w := h1
      rw [← h1']⟩
  refine ⟨L, (hinj.hasSum_iff hsupp).1 ?_, hE⟩
  refine hLp.congr_fun fun m => ?_
  simp only [Function.comp]
  rw [if_pos (show pl (pt w false hf m) = w from rfl), hval m]

theorem eval_eulerPolynomial_eq_eulerProductValue (s : Multiset ℂ) (X : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ s).eval X = eulerProductValue s X := by
  unfold AutomorphicTensorProduct.eulerPolynomial₂ eulerProductValue
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by
    simp only [Function.comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]

theorem eulerProductValue_multisetTensor (A B : Multiset ℂ) (X : ℂ) :
    eulerProductValue (multisetTensor A B) X = (A.map fun a => (B.map fun b => 1 - a * b * X).prod).prod := by
  unfold eulerProductValue multisetTensor
  rw [Multiset.map_bind, Multiset.prod_bind]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by rw [Multiset.map_map]; rfl

theorem eulerProductValue_multisetTensor_comm (A B : Multiset ℂ) (X : ℂ) : eulerProductValue (multisetTensor A B) X = eulerProductValue (multisetTensor B A) X := by
  rw [eulerProductValue_multisetTensor, eulerProductValue_multisetTensor, Multiset.prod_map_prod_map]
  congr 1
  exact Multiset.map_congr rfl fun b _ => congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => by ring)

theorem eval_asaiEulerPolynomial_pair {P : Type} (t : P → Multiset ℂ) (a b : P) (hab : a ≠ b) (X : ℂ) :
    (CMBaseChange.asaiEulerPolynomial {a, b} t).eval X = eulerProductValue (multisetTensor (t a) (t b)) X := by
  have e : ∃ p : P × P, p.1 ≠ p.2 ∧ ({a, b} : Finset P) = {p.1, p.2} := ⟨(a, b), hab, rfl⟩
  unfold CMBaseChange.asaiEulerPolynomial
  rw [dif_pos e, eval_eulerPolynomial_eq_eulerProductValue]
  obtain ⟨h1, h2⟩ := e.choose_spec
  generalize e.choose = q at h1 h2 ⊢
  have hmem : q.1 ∈ ({a, b} : Finset P) ∧ q.2 ∈ ({a, b} : Finset P) := by
    rw [h2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have ht : AutomorphicTensorProduct.tens = multisetTensor := rfl
  rw [ht]
  rcases hmem.1 with e1 | e1 <;> rcases hmem.2 with e2 | e2
  · exact absurd (e1.trans e2.symm) h1
  · rw [e1, e2]
  · rw [e1, e2, eulerProductValue_multisetTensor_comm]
  · exact absurd (e1.trans e2.symm) h1

theorem eval_asaiEulerPolynomial_singleton {P : Type} (t : P → Multiset ℂ) (a : P) (X : ℂ) :
    (CMBaseChange.asaiEulerPolynomial {a} t).eval X = eulerProductValue (t a) X * eulerProductValue (pairs (t a)) (X ^ 2) := by
  have e : ¬ ∃ p : P × P, p.1 ≠ p.2 ∧ ({a} : Finset P) = {p.1, p.2} := by
    rintro ⟨p, hp, h⟩
    have h1 : p.1 ∈ ({a} : Finset P) := by rw [h]; simp
    have h2 : p.2 ∈ ({a} : Finset P) := by rw [h]; simp
    simp only [Finset.mem_singleton] at h1 h2
    exact hp (h1.trans h2.symm)
  unfold CMBaseChange.asaiEulerPolynomial
  rw [dif_neg e, Finset.prod_singleton]
  unfold CMBaseChange.asP
  rw [Polynomial.eval_mul, eval_eulerPolynomial_eq_eulerProductValue, Polynomial.expand_eval, eval_eulerPolynomial_eq_eulerProductValue]
  rfl

end ArtinGaloisProofs.a12_as

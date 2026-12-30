import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.MergingRigidity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.ValuationBound
noncomputable section
namespace ArtinSoluble.L.Purity₂.GluingLines.MergingDegree
open Matrix Lin
open MvPolynomial (C eval degreeOf)
open Null (GaussianCovectorBound)
variable {k E σ ι m n : Type} [Field k] [CharZero k] [Field E] [Fintype σ] [Fintype ι] [DecidableEq ι]
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {r : m → σ} {c : n → σ}
local notation "R" => MvPolynomial ι k

open MvPolynomial in
theorem MA_iff_exists_degreeOf_le_one {D : (ι → k) → k} : IsMultiAffine₂ D ↔ ∃ P : R, (∀ q, degreeOf q P ≤ 1) ∧ ∀ t, eval t P = D t := by
  refine ⟨fun h => ?_, fun ⟨P, d, e⟩ t q u => ?_⟩
  · suffices ∀ (s : Finset ι) a, ∃ P : R, (∀ q, degreeOf q P ≤ if q ∈ s then 1 else 0) ∧ ∀ t, eval t P = D (∑ q ∈ s, Pi.single q (t q) + a) by
      simpa [Finset.univ_sum_single] using this .univ 0
    intro s
    induction s using Finset.induction with
    | empty => exact fun a => ⟨C (D a), by simp⟩
    | insert i s hi ih =>
      intro a
      obtain ⟨P, p1, p2⟩ := ih a
      obtain ⟨Q, q1, q2⟩ := ih (a + Pi.single i 1)
      refine ⟨P + X i * (Q - P), fun q => ?_, fun t => by rw [Finset.sum_insert hi, add_rotate, h]; simp [p2, q2, add_assoc]⟩
      grw [degreeOf_add_le, degreeOf_mul_le, degreeOf_sub_le, p1, q1, degreeOf_X]
      by_cases e : q = i <;> simp [e, hi]
  simp only [← e, eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have (u : k) : ∏ i ∈ {q}ᶜ, (t + Pi.single q u : ι → k) i ^ a i = ∏ i ∈ {q}ᶜ, t i ^ a i := Finset.prod_congr rfl (by simp +contextual)
  simp only [Fintype.prod_eq_mul_prod_compl q, this]
  obtain e | e := Nat.le_one_iff_eq_zero_or_eq_one.1 (degreeOf_le_iff.1 (d q) a ha) <;> simp [e]; ring

theorem exists_detForm_add_eq_mul {κ : k →+* E} {G : Matrix n m E} {w} (h : gs κ G w ≠ 0) : ∃ H, ∀ W, gs κ G (w + W) = gs κ G w * gs κ H W :=
  (Null.move h).imp fun H e W => (e _).trans (by simp [gs, Matrix.map_add])

theorem gs_gauge_invariant (κ : k →+* E) (G : Matrix n m E) {d : σ → E} (h : ∀ s, d s ≠ 0) {w} (b : Blk r c w) : gs κ (Null.gauge r c d G) w = gs κ G w := by
  rw [gs, Null.det_gauge, Null.gauge_blk r c (by simpa) fun i j e => by simp [b i j e], gs]

theorem detForm_single (κ : k →+* E) (G : Matrix n m E) (a b) : gs κ G (single b a 1) = 1 + G a b := by simp [gs, det_one_add_single]

theorem detForm_eval_comp_C (t : ι → k) (G : Matrix n m k) (w) : gs ((eval t).comp C) G w = (1 + w * G).det := by simp [gs, Function.comp_def]

variable {Z : Matrix m n k → MvPolynomial ι k}

variable (Z) in
def rel (W : Matrix m n k) : R := Z 0 ^ Fintype.card m * Z W - Z 0 * (diagonal (fun _ => Z 0) + of fun i b => ∑ a, C (W i a) * (Z (single b a 1) - Z 0)).det

theorem rel_iff (φ : R →+* E) (h : φ (Z 0) ≠ 0) : (∃ G, ∀ W, φ (Z W) = φ (Z 0) * gs (φ.comp C) G W) ↔ ∀ W, φ (rel Z W) = 0 := by
  have key (G : Matrix n m E) (e : ∀ a b, φ (Z (single b a 1)) = φ (Z 0) * (1 + G a b)) (W) :
      φ (rel Z W) = φ (Z 0) ^ Fintype.card m * (φ (Z W) - φ (Z 0) * gs (φ.comp C) G W) := by
    rw [rel, map_sub, map_mul, map_mul, map_pow, φ.map_det, mul_sub, mul_left_comm, gs, ← det_smul]
    congr 3; ext i j
    simp [e, mul_apply, one_apply, diagonal_apply, apply_ite φ, mul_add, Finset.mul_sum, mul_left_comm]
  refine ⟨fun ⟨G, e⟩ W => by rw [key G fun a b => by rw [e, detForm_single], ← e]; simp, fun e => ?_⟩
  have := key (of fun a b => φ (Z (single b a 1)) / φ (Z 0) - 1) (by simp [mul_div_cancel₀ _ h])
  exact ⟨_, fun W => sub_eq_zero.1 ((mul_eq_zero_iff_left (pow_ne_zero _ h)).1 ((this W).symm.trans (e W)))⟩

variable (Z) in
def minor (a a' : n) (b b' : m) : R := Z (single b a 1 + single b' a' 1) - Z (single b a 1) - (Z (single b' a' 1) - Z 0)

theorem minor_eq {φ : R →+* E} {κ x G} (e : ∀ W, φ (Z W) = x * gs κ G W) (a a' b b') : φ (minor Z a a' b b') = x * (G a b * G a' b' - G a b' * G a' b) := by
  have := detForm_sum_vecMulVec κ G ![Pi.single b 1, Pi.single b' 1] ![Pi.single a 1, Pi.single a' 1]
  simp [det_fin_two, ← single_eq_single_vecMulVec_single, be, Pi.single_apply] at this
  simp [minor, e, this, detForm_single]; ring

theorem null {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation E Γ} {κ : k →+* E} (one : ∀ a, a ≠ 0 → v (κ a) = 1) {x b} {G : Matrix n m E}
    (h : ∀ w, Blk r c w → v (x * gs κ G w) ≤ b) : ∃ d : σ → E, (∀ s, d s ≠ 0) ∧ GaussianCovectorBound v b x (Null.gauge r c d G) := by
  refine Null.null r c (τ := κ) (fun a b ne => by simpa using one _ (sub_ne_zero.2 ne)) κ.range (⟨·, rfl⟩) ?_ fun w bl m => ?_
  · rintro _ ⟨a, rfl⟩; by_cases e : a = 0 <;> simp [e, one]
  choose u hu using m
  obtain rfl : (of u).map κ = w := Matrix.ext hu
  exact h _ (by simpa [Blk] using bl)

variable (K : Type) [Field K] [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]
local notation "jj" => algebraMap (MvPolynomial ι k) K
local notation "κκ" => RingHom.comp (algebraMap (MvPolynomial ι k) K) C

theorem exists_lift {f : Matrix m n k → (ι → k) → k} (h : Mergeable r c f) (e : ∀ w, Blk r c w → ∀ t, eval t (Z w) = f w t) :
    ∃ w G, Blk r c w ∧ Z w ≠ 0 ∧ (Gen r c fun u => Z (w + u)) ∧ ∀ u, Blk r c u → jj (Z (w + u)) = jj (Z w) * gs κκ G u := by
  let ev : R →+* (ι → k) → k := RingHom.pi eval
  obtain ⟨E, _, φ, inj⟩ : ∃ (E : Type) (_ : Field E) (φ : ((ι → k) → k) →+* E), Function.Injective (φ.comp ev) := by
    obtain ⟨P, _, e⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := ev) (fun _ _ e => MvPolynomial.funext (congrFun e)) ⊥
      (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
    exact ⟨P.ResidueField, inferInstance, algebraMap _ _, by rw [RingHom.injective_iff_ker_eq_bot, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, e]⟩
  have e0 := e 0 fun _ _ _ => rfl
  have z0 := (map_ne_zero_iff _ inj).2 fun z : Z 0 = 0 => h.ne (by rw [← e0, z, map_zero])
  obtain ⟨G, hG⟩ : ∃ G, ∀ w, Blk r c w → φ.comp ev (Z w) = φ.comp ev (Z 0) * gs ((φ.comp ev).comp C) G w := by
    choose! G hG using h.gauss
    refine ⟨(of fun a b t => G t a b).map φ, fun w b => mul_left_cancel₀ z0 ?_⟩
    simp only [RingHom.comp_assoc, ← map_detForm, RingHom.comp_apply, ← φ.map_mul]
    refine congrArg φ (funext fun t => ?_)
    change eval t (Z 0) * eval t (Z w) = eval t (Z 0) * (eval t (Z 0) * Pi.evalRingHom (fun _ => k) t (gs _ _ _))
    rw [e0, e w b, map_detForm]
    by_cases z : f 0 t = 0; simp [z]
    rw [hG t z w b, ← detForm_eval_comp_C t]; rfl
  generalize φ.comp ev = ψ at *
  obtain ⟨w, b, ne, gen⟩ := exists_gen (r := r) (c := c) (ψ.comp C) G (ψ (Z 0)) fun s s' ne => by
    obtain ⟨w, t, φ, φ', x, x', b, s1, s2, -, d⟩ := h.double s s' ne
    have S : Supp r c s s' φ φ' x x' := ⟨s1, s2⟩
    refine ⟨w, _, _, _, _, b, ?_, S⟩
    rw [← S.map ψ fun u a => hG _ (b.add a), map_ne_zero_iff _ inj]
    refine ne_zero_of_map (f := eval t) ?_
    rw [S.map (eval t) fun u a => e _ (b.add a) t]
    replace d (i l) : cp (fun u => f (w + u) t) (vecMulVec (φ i) (x l)) (vecMulVec (φ' l) (x' l)) = 0 ↔ ¬ i = l := by simp [← d, cp, add_assoc, sub_eq_zero]
    simp [dbl, (d true false).2, d]
  replace gen := (gen_iff inj fun u a => hG _ (b.add a)).2 gen
  obtain ⟨H, hH⟩ := exists_detForm_add_eq_mul ne
  replace hH (u) (a : Blk r c u) : ψ (Z (w + u)) = ψ (Z w) * gs (ψ.comp C) H u := by rw [hG _ (b.add a), hH, hG w b, mul_assoc]
  replace ne := (hG w b).trans_ne (mul_ne_zero z0 ne)
  obtain ⟨i, rfl⟩ : ∃ i : K →+* E, i.comp jj = ψ := ⟨IsFractionRing.lift inj, RingHom.ext (IsFractionRing.lift_algebraMap inj)⟩
  obtain ⟨d, d', dd, mem⟩ := rigid i (.id E) ((i.comp jj).comp C) (G := H) (two_of_gen ((gen_iff inj hH).1 gen))
    fun u a => ⟨jj (Z (w + u)) / jj (Z w), (map_div₀ ..).trans (div_eq_of_eq_mul ne ((hH u a).trans (mul_comm ..)))⟩
  choose N hN using mem
  refine ⟨w, of N, b, ne_zero_of_map ne, gen, fun u a => i.injective ((hH u a).trans ?_)⟩
  rw [map_mul, map_detForm, show (of N).map i = Null.gauge r c d H by ext; simp [hN, Null.gauge, eq_inv_of_mul_eq_one_right (dd _)]; ring,
    gs_gauge_invariant _ _ (fun s => left_ne_zero_of_mul_eq_one (dd s)) a]; rfl

variable {K}

theorem gauss {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Algebra A K] [IsFractionRing A K] (κ : k →+* A) (x : A)
    (F : Matrix m n k → A) (G : Matrix n m K) (h : ∀ w, Blk r c w → algebraMap A K (F w) = algebraMap A K x * gs ((algebraMap A K).comp κ) G w) :
    ∃ H, ∀ w, ∃ z, algebraMap A K z = algebraMap A K x * gs ((algebraMap A K).comp κ) H w ∧ (Blk r c w → z = F w) := by
  obtain ⟨O, same, hO⟩ : ∃ O : ∀ π : A, Prime π → ValuationSubring K, (∀ ρ π q p, ρ ∣ π → O ρ q = O π p) ∧
      ∀ π p x, (O π p).valuation (algebraMap A K x) ≤ 1 ∧ ((O π p).valuation (algebraMap A K x) = 1 ↔ ¬ π ∣ x) := by
    choose O g a b using fun P : PrimeSpectrum A => exists_center (algebraMap A K) P.1 (by simp)
    let P (π : A) (p : Prime π) : PrimeSpectrum A := ⟨_, (Ideal.span_singleton_prime p.ne_zero).2 p⟩
    refine ⟨fun π p => O (P π p), fun ρ π q p d => congrArg O (PrimeSpectrum.ext (Ideal.span_singleton_eq_span_singleton.2 (q.associated_of_dvd p d))), fun π p x => ?_⟩
    rw [← a (P π p), ← ValuationSubring.valuation_eq_one_iff, b]
    exact ⟨ValuationSubring.valuation_le_one _ _, Ideal.mem_span_singleton.not⟩
  choose le one using hO
  obtain ⟨D, D0, hD⟩ : ∃ D : A, D ≠ 0 ∧ ∀ π h, ¬ π ∣ D → GaussianCovectorBound (O π h).valuation 1 (algebraMap A K x) G := by
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun a : n × m => G a.1 a.2
    refine ⟨D, nonZeroDivisors.coe_ne_zero D, fun π h nd => Null.le_of_int (le ..) fun a b => ?_⟩
    obtain ⟨y, e⟩ := hD (a, b)
    simpa only [e, Algebra.smul_def, map_mul, (one π h _).2 nd, one_mul] using le π h y
  induction D using UniqueFactorizationMonoid.induction_on_prime generalizing G with
  | h₁ => exact (D0 rfl).elim
  | h₂ D u =>
    have int (y : K) (h : ∀ π h, (O π h).valuation y ≤ 1) : ∃ z, algebraMap A K z = y := IsFractionRing.isInteger_of_isUnit_den <| by_contra fun nu => by
      obtain ⟨π, i, d⟩ := WfDvdMonoid.exists_irreducible_factor nu (nonZeroDivisors.coe_ne_zero _)
      have := (one π i.prime _).2 fun e => i.not_isUnit (IsFractionRing.num_den_reduced A y e d)
      rw [← IsFractionRing.num_mul_den_eq_num_iff_eq.2 rfl, map_mul] at this
      exact (one π i.prime _).1 ((le ..).antisymm (this.ge.trans (mul_le_of_le_one_left' (h ..)))) d
    exact ⟨G, fun w => (int _ fun π p => hD π p (fun d => p.not_unit (isUnit_of_dvd_unit d u)) (w.map ((algebraMap A K).comp κ)) fun _ _ => le ..).imp
      fun z e => ⟨e, fun b => IsFractionRing.injective A K (e.trans (h w b).symm)⟩⟩
  | h₃ D π ne p ih =>
    obtain ⟨d, d0, l⟩ := null (v := (O π p).valuation) (κ := (algebraMap A K).comp κ)
      (fun a ne => (one ..).2 fun d => p.not_unit (isUnit_of_dvd_unit d (ne.isUnit.map κ))) fun w b => (congrArg _ (h w b)).ge.trans (le π p _)
    have π0 : algebraMap A K π ≠ 0 := by simpa using p.ne_zero
    have (s : σ) : ∃ a b : ℕ, (O π p).valuation (d s) = (O π p).valuation (algebraMap A K π ^ a / algebraMap A K π ^ b) := by
      obtain ⟨y, z, hz, e⟩ := IsFractionRing.div_surjective (A := A) (d s)
      obtain ⟨a, y, ny, rfl⟩ := WfDvdMonoid.max_power_factor (a₀ := y) (fun z => d0 s (by simp [← e, z])) p.irreducible
      obtain ⟨b, z, nz, rfl⟩ := WfDvdMonoid.max_power_factor (nonZeroDivisors.ne_zero hz) p.irreducible
      exact ⟨a, b, by simp [← e, (one π p _).2 ny, (one π p _).2 nz]⟩
    choose a b e using this
    let g (s) := algebraMap A K π ^ a s / algebraMap A K π ^ b s
    refine ih (Null.gauge r c g G) (fun w bl => by rw [gs_gauge_invariant _ _ (by simp [g, p.ne_zero]) bl, h w bl]) ne fun ρ q nd => ?_
    by_cases dv : ρ ∣ π
    · rw [same ρ π q p dv]
      convert l.gauge r c (d := g / d) fun s s' => by simp [e, g, p.ne_zero] using 1
      ext i j; have := d0 (c i); have := d0 (r j)
      simp [Null.gauge]; field_simp
    · exact (hD ρ q (q.not_dvd_mul dv nd)).gauge r c (by simp [g, (one ρ q _).2 dv])

open WithZero in
theorem degree_le {x : K} {G} (x0 : x ≠ 0) (two : Two r c G) (e : ∀ W, jj (Z W) = x * gs κκ G W) (q) (h : ∀ w, Blk r c w → degreeOf q (Z w) ≤ 1) (W) :
    degreeOf q (Z W) ≤ 1 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Valuation K ℤᵐ⁰, ∀ P : R, P ≠ 0 → v (jj P) = exp (degreeOf q P : ℤ) := by
    let v : Valuation R ℤᵐ⁰ := ⟨⟨⟨fun P => if P = 0 then 0 else exp (degreeOf q P : ℤ), by simp⟩, by simp,
      fun P Q => by by_cases a : P = 0 <;> by_cases b : Q = 0 <;> simp [a, b, MvPolynomial.degreeOf_mul_eq]⟩, fun P Q => by
        have := MvPolynomial.degreeOf_add_le q P Q
        clear e h; dsimp only; split_ifs <;> simp_all⟩
    have e (P : R) (h : P ≠ 0) : v P = exp (degreeOf q P : ℤ) := if_neg h
    exact ⟨v.extendToLocalization (S := nonZeroDivisors R) (fun P m => (e P (nonZeroDivisors.ne_zero m)).trans_ne exp_ne_zero) K,
      fun P h => (Valuation.extendToLocalization_apply_map_apply ..).trans (e P h)⟩
  have le (P : R) (N : ℕ) : degreeOf q P ≤ N ↔ v (jj P) ≤ exp (N : ℤ) := by by_cases z : P = 0 <;> simp [z, hv]
  simp only [le, e] at h ⊢
  obtain ⟨d, d0, l⟩ := null (fun a z => by simp [hv, z]) h
  have := l.gauge r c (d := d⁻¹) fun s s' => by
    obtain rfl | ne := eq_or_ne s s'; rfl
    obtain ⟨a, a', b, b', h1, h2, h3, h4, ne⟩ := two s s' ne
    have : v ((d s' / d s) ^ 2 * jj (minor Z a a' b b')) ≤ exp 1 := (congrArg v (by
      rw [minor_eq e, det_fin_two]; simp only [submatrix_apply]; simp [Null.gauge, h1, h2, h3, h4]; ring)).trans_le (l.minor ![a, a'] ![b, b'])
    obtain ⟨z, hz⟩ : ∃ z : σ → ℤ, ∀ s, v (d s) = exp (z s) := ⟨_, fun s => (exp_log (v.ne_zero_iff.2 (d0 s))).symm⟩
    simp only [sq, map_mul, map_div₀, Pi.inv_apply, map_inv₀, hz, ← exp_sub, ← exp_add, ← WithZero.exp_neg, exp_le_exp,
      hv _ (ne_zero_of_map ((minor_eq e ..).trans_ne (mul_ne_zero x0 (sub_ne_zero.2 ne))))] at this ⊢
    omega
  rw [show Null.gauge r c d⁻¹ (Null.gauge r c d G) = G by ext; simp [Null.gauge, mul_div_assoc, d0]] at this
  exact this _ fun _ _ => (le (C _) 0).1 (by simp)

theorem pure_move {x : K} {G} (e : ∀ W, jj (Z W) = x * gs κκ G W) {w} (ne : Z w ≠ 0) : ∃ H, ∀ W, jj (Z (w + W)) = jj (Z w) * gs κκ H W :=
  (exists_detForm_add_eq_mul (right_ne_zero_of_mul ((e w).symm.trans_ne (by simpa)))).imp fun H h W => by rw [e, e, h, mul_assoc]

theorem const_of_sq {P Q : R} {x : K} (hP : ∀ q, degreeOf q P ≤ 1) (hQ : ∀ q, degreeOf q Q ≤ 1) (ne : jj P ≠ 0) (e : jj P = x ^ 2 * jj Q) : ∃ a, κκ a = x := by
  have key {a P : R} (h : ∀ q, degreeOf q P ≤ 1) (ne : P ≠ 0) (d : a ^ 2 ∣ P) : ∃ u, a = C u := by
    obtain ⟨b, rfl⟩ := d
    obtain ⟨a0, b0⟩ : a ≠ 0 ∧ b ≠ 0 := by simpa using ne
    refine ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 ((MvPolynomial.totalDegree_eq_zero_iff ι a).2 fun s m q => ?_)⟩
    have := MvPolynomial.monomial_le_degreeOf q m
    have h := h q
    rw [sq, MvPolynomial.degreeOf_mul_eq (mul_ne_zero a0 a0) b0, MvPolynomial.degreeOf_mul_eq a0 a0] at h; omega
  obtain ⟨a, b, cop, rfl⟩ := IsFractionRing.exists_reduced_fraction R x
  have : b.1 ^ 2 * P = a ^ 2 * Q := IsFractionRing.injective R K (by rw [map_mul, map_mul, map_pow, map_pow, e, ← IsLocalization.mk'_spec K a b]; ring)
  obtain ⟨u, hu⟩ := key hP (ne_zero_of_map ne) (cop.pow.dvd_of_dvd_mul_left ⟨_, this⟩)
  obtain ⟨v, hv⟩ := key hQ (ne_zero_of_map (right_ne_zero_of_mul (e ▸ ne))) (cop.symm.pow.dvd_of_dvd_mul_left ⟨_, this.symm⟩)
  exact ⟨u / v, by rw [map_div₀, IsFractionRing.mk'_eq_div, hu, hv]; rfl⟩

variable (K) {f ζ ζ' : Matrix m n k → (ι → k) → k}

theorem merged_iff (ne : ζ 0 0 ≠ 0) (e : ∀ W t, eval t (Z W) = ζ W t) (d : ∀ W q, degreeOf q (Z W) ≤ 1) : Merged ζ ↔ ∃ G, ∀ W, jj (Z W) = jj (Z 0) * gs κκ G W := by
  have z := ne_zero_of_map ((e 0 0).trans_ne ne)
  have (t : ι → k) := rel_iff (Z := Z) (eval t)
  simp only [e, detForm_eval_comp_C] at this
  simp only [rel_iff (Z := Z) jj (by simpa), IsFractionRing.to_map_eq_zero_iff]
  refine ⟨fun h W => mul_left_cancel₀ z (MvPolynomial.funext fun t => ?_), fun h => ⟨fun W => MA_iff_exists_degreeOf_le_one.2 ⟨_, d W, e W⟩, ne, fun t z => (this t z).2 (by simp [h])⟩⟩
  simpa [e, or_iff_not_imp_left] using fun z => (this t z).1 (h.pure t z) W

include K

theorem exists_merged (h : Mergeable r c f) : ∃ ζ, Merged ζ ∧ ∀ w, Blk r c w → ζ w = f w := by
  choose! F deg ev using fun w b => MA_iff_exists_degreeOf_le_one.1 (h.ma w b)
  obtain ⟨w, G, b, ne, gen, e⟩ := exists_lift K h ev
  choose H Z hZ eq using gauss C _ _ G e
  have d (q) := degree_le (by simpa) (two_of_gen ((gen_iff (IsFractionRing.injective R K) fun u a => (congrArg jj (eq u a)).symm.trans (hZ u)).1 gen)) hZ q
    fun u a => eq u a ▸ deg _ (b.add a) q
  have val (u) (a : Blk r c u) (t) : eval t (Z (-w + u)) = f u t := by rw [neg_add_eq_sub, eq _ (a.sub b), add_sub_cancel, ev u a]
  have z := (val 0 (fun _ _ _ => rfl) 0).trans_ne h.ne
  exact ⟨fun W t => eval t (Z (-w + W)), (merged_iff K z (fun _ _ => rfl) fun _ _ => d _ _).2 (by simpa using pure_move hZ (ne_zero_of_map z)),
    fun u a => funext (val u a)⟩

theorem unique (h : Mergeable r c f) (a : Merged ζ) (a' : Merged ζ') (e : ∀ w, Blk r c w → ζ w = f w) (e' : ∀ w, Blk r c w → ζ' w = f w) :
    ∃ d : σ → k, (∀ s, d s ≠ 0) ∧ ∀ W : Matrix m n k, ζ W = ζ' (diagonal (d ∘ r) * W * diagonal (d ∘ c)⁻¹) := by
  choose Z deg ev using fun w => MA_iff_exists_degreeOf_le_one.1 (a.ma w)
  choose Z' deg' ev' using fun w => MA_iff_exists_degreeOf_le_one.1 (a'.ma w)
  have eq {w} (b : Blk r c w) : Z' w = Z w := MvPolynomial.funext fun t => by rw [ev, ev', e w b, e' w b]
  obtain ⟨w, -, b, ne, gen, -⟩ := exists_lift K (Z := Z) h fun w b t => by rw [ev, e w b]
  obtain ⟨G, hG⟩ := pure_move ((merged_iff K a.ne ev deg).1 a).choose_spec ne
  obtain ⟨H, hH⟩ := pure_move ((merged_iff K a'.ne ev' deg').1 a').choose_spec ((eq b).trans_ne ne)
  rw [eq b] at hH
  have two := two_of_gen ((gen_iff (IsFractionRing.injective R K) fun u _ => hG u).1 gen)
  replace ne : jj (Z w) ≠ 0 := by simpa
  obtain ⟨d, d0, hd⟩ : ∃ d : σ → K, (∀ s, d s ≠ 0) ∧ ∀ a b, G a b = d (r b) / d (c a) * H a b := by
    obtain ⟨d, d', dd, m⟩ := rigid ((RingHom.id K).prod (.id K)) (.fst K K) (RingHom.prod κκ κκ) (G := of fun a b => (G a b, H a b)) two fun u a =>
      have : gs κκ G u = gs κκ H u := mul_left_cancel₀ ne (by rw [← hG, ← hH, eq (b.add a)])
      ⟨gs κκ G u, Eq.symm <| Prod.ext (map_detForm (.fst K K) ..) ((map_detForm (.snd K K) ..).trans this.symm)⟩
    simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one] at dd
    have z1 (s) := left_ne_zero_of_mul_eq_one (dd s).1
    have z2 (s) := left_ne_zero_of_mul_eq_one (dd s).2
    refine ⟨_, fun s => div_ne_zero (z1 s) (z2 s), fun a b => ?_⟩
    have m := m a b
    simp [Prod.ext_iff, eq_inv_of_mul_eq_one_right (dd _).1, eq_inv_of_mul_eq_one_right (dd _).2] at m
    have := z1 (c a); have := z2 (c a); have := z1 (r b); have := z2 (r b)
    field_simp at m ⊢; linear_combination m
  have const (s s') : ∃ u, κκ u = d s / d s' := by
    obtain rfl | n := eq_or_ne s s'; exact ⟨1, by simp [d0]⟩
    obtain ⟨a, a', b, b', h1, h2, h3, h4, n⟩ := two s s' n
    have le {Z : Matrix m _ k → R} (h : ∀ W q, degreeOf q (Z W) ≤ 1) (q) : degreeOf q (minor (fun u => Z (w + u)) a a' b b') ≤ 1 :=
      have s {P Q : R} (a b) : degreeOf q (P - Q) ≤ 1 := (MvPolynomial.degreeOf_sub_le q P Q).trans (max_le a b)
      s (s (h ..) (h ..)) (s (h ..) (h ..))
    refine const_of_sq (le deg) (le deg') ((minor_eq hG ..).trans_ne (mul_ne_zero ne (sub_ne_zero.2 n))) ?_
    simp only [minor_eq hG, minor_eq hH, hd, h1, h2, h3, h4]; ring
  choose u hu using fun s => const s (Classical.choice ⟨s⟩)
  have u0 (s) := ne_zero_of_map ((hu s).trans_ne (div_ne_zero (d0 _) (d0 _)))
  refine ⟨u, u0, fun W => funext fun t => ?_⟩
  rw [← ev, ← ev', show diagonal (u ∘ r) * W * diagonal (u ∘ c)⁻¹ = w + Null.gauge c r u (W - w) by
    rw [Null.gauge_sub, Null.gauge_blk r c u0 b]; ext; simp [Null.gauge, div_eq_mul_inv]]
  refine congrArg _ (IsFractionRing.injective R K ?_)
  rw [← congrArg Z (add_sub_cancel w W), hG, hH]
  generalize κκ = κ at hu
  rw [show G = Null.gauge r c (κ ∘ u)⁻¹ H by ext a b; have := d0 (Classical.choice ⟨c a⟩); simp [Null.gauge, hd, hu]; field_simp, gs, Null.det_gauge, gs]
  congr 4; ext; simp [Null.gauge]

end ArtinSoluble.L.Purity₂.GluingLines.MergingDegree

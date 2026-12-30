import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open DiagonalCurves.JacobiSumHeckeCharacter (padicComplex_norm_le_one_of_isIntegral padicComplex_norm_add_lt₂ padicComplex_norm_sub_lt padicComplex_norm_sum_lt_one norm_root)
noncomputable section
namespace ModularityOverCMFields.FrobeniusCongruenceNorms

variable {p : ℕ} {P : Ideal Zb} {φ : G}

lemma ex_root {ξ : Qb} {m : ℕ} (hm : 0 < m) (h : ξ ^ m = 1) : ∃ X : Zb, (X : Qb) = ξ :=
  ⟨⟨ξ, IsIntegral.of_pow hm (by rw [h]; exact isIntegral_one)⟩, rfl⟩

lemma sub_one_not_mem (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) {X : Zb} {m : ℕ} (hx : X ^ m = 1)
    (h1 : X ≠ 1) (hm : ¬ p ∣ m) : X - 1 ∉ P := by
  intro hmem
  have s0 : ∑ i ∈ Finset.range m, X ^ i = 0 := by
    have := geom_sum_mul X m
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have s1 : ∀ i, X ^ i - 1 ∈ P := fun i => by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow X 1 i
    rw [one_pow] at hc
    rw [hc]
    exact P.mul_mem_right _ hmem
  have s2 : (∑ i ∈ Finset.range m, (X ^ i - 1)) ∈ P := Ideal.sum_mem P fun i _ => s1 i
  rw [Finset.sum_sub_distrib, s0] at s2
  have s3 : ((m : ℤ) : Zb) ∈ P := by
    have := P.neg_mem s2
    simpa using this
  exact hm (by exact_mod_cast (int_mem hp hP h m).1 s3)

lemma fr (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hF : IsFrob ⊥ P φ) (x : Zb) :
    φ • x - x ^ p ∈ P := by
  have := hF.2 x
  rwa [card_bot hp hP h] at this

lemma pow_sub (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hF : IsFrob ⊥ P φ) {Y ξ : Zb}
    (hY : Y ∉ P) (e : φ • Y = ξ * Y) : Y ^ (p - 1) - ξ ∈ P := by
  have := fr hp hP h hF Y
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [e] at this
  have e2 : ξ * Y - Y ^ (k + 1) = -(Y ^ (k + 1 - 1) - ξ) * Y := by
    simp only [Nat.add_sub_cancel]; ring
  rw [e2] at this
  exact (P.neg_mem_iff).1 ((hP.isPrime.mem_or_mem this).resolve_right hY)

lemma dvd_of_fix (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hF : IsFrob ⊥ P φ) {z : Qb} {N : ℕ}
    (hz : IsPrimitiveRoot z N) (hN : 0 < N) (hpN : ¬ p ∣ N) (hf : φ z = z) : N ∣ p - 1 := by
  obtain ⟨Z, rfl⟩ := ex_root hN hz.pow_eq_one
  have Z1 : Z ^ N = 1 := NumberField.RingOfIntegers.ext (by simpa using hz.pow_eq_one)
  have ZP : Z ∉ P := fun m => hP.ne_top ((Ideal.eq_top_iff_one _).2 (Z1 ▸ P.pow_mem_of_mem m N hN))
  have e : φ • Z = 1 * Z := NumberField.RingOfIntegers.ext (by
    rw [one_mul]; exact hf)
  have d := pow_sub hp hP h hF ZP e
  by_contra hc
  refine sub_one_not_mem hp hP h (X := Z ^ (p - 1)) (m := N) (by rw [← pow_mul, mul_comm, pow_mul, Z1, one_pow])
    (fun e1 => hc (hz.dvd_of_pow_eq_one _ ?_)) hpN d
  have := congrArg (fun u : Zb => (u : Qb)) e1
  simpa using this

lemma q_pow (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hF : IsFrob ⊥ P φ) {y : Qb} {ξ : Zb} {N Q m : ℕ}
    (hN : 0 < N) (hy : y ^ N = Q) (hQ : ¬ p ∣ Q) (hm : p - 1 = N * m) (hf : φ y = ξ * y) :
    ((Q ^ m : ℕ) : Zb) - ξ ∈ P := by
  have iy : IsIntegral ℤ y := by
    refine IsIntegral.of_pow hN ?_
    rw [hy]; exact isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (Q : ℤ)) |> fun h => by simpa using h
  let Y : Zb := ⟨y, iy⟩
  have Y1 : Y ^ N = Q := NumberField.RingOfIntegers.ext (by
    change y ^ N = Q
    exact hy)
  have YP : Y ∉ P := fun m' => hQ (by
    have : ((Q : ℤ) : Zb) ∈ P := by
      have := P.pow_mem_of_mem m' N hN
      rw [Y1] at this
      simpa using this
    exact_mod_cast (int_mem hp hP h Q).1 this)
  have e : φ • Y = ξ * Y := NumberField.RingOfIntegers.ext hf
  have d := pow_sub hp hP h hF YP e
  rw [hm, pow_mul, Y1] at d
  simpa using d

section norm
variable [Fact p.Prime] {e : Qb →+* Ql p}

lemma nle (z : Zb) : ‖e z‖ ≤ 1 :=
  padicComplex_norm_le_one_of_isIntegral ((NumberField.RingOfIntegers.isIntegral_coe z).map e.toIntAlgHom)

lemma pw {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (c : ℕ) : ‖a ^ c - b ^ c‖ < 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e1 : a ^ (c + 1) - b ^ (c + 1) = a ^ c * (a - b) + (a ^ c - b ^ c) * b := by ring
    rw [e1]
    refine padicComplex_norm_add_lt₂ ?_ ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ih

lemma pw1 {a : Ql p} (h : ‖a - 1‖ < 1) (c : ℕ) : ‖a ^ c - 1‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (a - 1) (1 : Ql p)
  rw [sub_add_cancel, norm_one] at this
  simpa using pw (this.trans (max_le h.le le_rfl)) (by simp) h c

lemma den_aux (hE : ∀ z : Zb, z ∈ P ↔ ‖e z‖ < 1) {w : Qb} (hw : ‖e w‖ ≤ 1) (n : ℕ) :
    ∀ h : Zb[X], h.natDegree = n → aeval w h = 0 → (∃ j, h.coeff j ∉ P) →
      ∃ t A : Zb, t ∉ P ∧ (A : Qb) = t * w := by
  induction n using Nat.strong_induction_on with
  | _ d ih =>
    intro h hd h0 ⟨j, hj⟩
    have i1 : IsIntegral Zb (h.leadingCoeff • w) := isIntegral_leadingCoeff_smul h w h0
    have i2 : IsIntegral ℤ (h.leadingCoeff • w) := isIntegral_trans _ i1
    let A : Zb := ⟨h.leadingCoeff • w, i2⟩
    have eA : (A : Qb) = h.leadingCoeff * w := rfl
    by_cases hc : h.leadingCoeff ∈ P
    · have AP : A ∈ P := by
        rw [hE, eA, map_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt ((hE _).1 hc)
      have jd : j < d := by
        rcases lt_trichotomy j d with g | g | g
        · exact g
        · rw [g, ← hd] at hj
          exact absurd hc hj
        · exact absurd (by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact P.zero_mem) hj
      have hdeg : (h.eraseLead + C A * X ^ (d - 1)).natDegree < d := by
        have a1 := natDegree_add_le h.eraseLead (C A * X ^ (d - 1))
        have a2 := h.eraseLead_natDegree_le
        have a3 := natDegree_C_mul_X_pow_le A (d - 1)
        have : max h.eraseLead.natDegree (C A * X ^ (d - 1)).natDegree ≤ d - 1 := max_le (by omega) a3
        omega
      refine ih _ hdeg _ rfl ?_ ⟨j, ?_⟩
      · have e1 := congrArg (aeval w) (eraseLead_add_C_mul_X_pow h)
        simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, h0] at e1 ⊢
        have e2 : (algebraMap Zb Qb) A = (algebraMap Zb Qb) h.leadingCoeff * w := eA
        rw [e2, ← e1, hd]
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      · rw [coeff_add, eraseLead_coeff_of_ne _ (by omega), coeff_C_mul_X_pow]
        split_ifs
        · exact fun g => hj ((Ideal.add_mem_iff_left P AP).1 g)
        · simpa using hj
    · exact ⟨_, A, hc, eA⟩

lemma exists_den (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hE : ∀ z : Zb, z ∈ P ↔ ‖e z‖ < 1) {w : Qb}
    (hw : ‖e w‖ ≤ 1) : ∃ t A : Zb, t ∉ P ∧ (A : Qb) = t * w := by
  obtain ⟨g, g0, gw⟩ : IsAlgebraic ℤ w :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic w)
  have c0 : g.content ≠ 0 := fun c => g0 (content_eq_zero_iff.1 c)
  have q0 : aeval w g.primPart = 0 := by
    have := congrArg (aeval w) g.eq_C_content_mul_primPart
    rw [gw, map_mul, aeval_C] at this
    refine (mul_eq_zero.1 this.symm).resolve_left ?_
    simpa using c0
  have ⟨j, hj⟩ : ∃ j, ¬ (p : ℤ) ∣ g.primPart.coeff j := by
    by_contra hc
    push Not at hc
    have := g.isPrimitive_primPart (p : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 hc)
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit this
  refine den_aux hE hw _ (g.primPart.map (algebraMap ℤ Zb)) rfl (by rwa [aeval_map_algebraMap]) ⟨j, ?_⟩
  rw [coeff_map]
  intro m
  exact hj ((int_mem hp hP h _).1 (by simpa using m))

lemma frob_norm (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hF : IsFrob ⊥ P φ)
    (hE : ∀ z : Zb, z ∈ P ↔ ‖e z‖ < 1) (hn : ∀ u, ‖e (φ u)‖ = ‖e u‖) {w : Qb} (hw : ‖e w‖ = 1) :
    ‖e (φ w) - e w ^ p‖ < 1 := by
  obtain ⟨t, A, ht, hA⟩ := exists_den hp hP h hE hw.le
  have nt : ‖e t‖ = 1 := le_antisymm (nle t) (not_lt.1 (mt (hE t).2 ht))
  have cc : ∀ x : Zb, ((φ • x - x ^ p : Zb) : Qb) = φ (x : Qb) - (x : Qb) ^ p := fun x => by
    change algebraMap Zb Qb _ = _
    rw [map_sub, map_pow]
    rfl
  have f1 := (hE _).1 (fr hp hP h hF t)
  have f2 := (hE _).1 (fr hp hP h hF A)
  rw [cc, map_sub, map_pow] at f1 f2
  rw [hA, map_mul φ, map_mul e, map_mul e, mul_pow] at f2
  have n1 : ‖e (φ t)‖ = 1 := by rw [hn, nt]
  have key := padicComplex_norm_sub_lt f2 (a := e (φ t) * e (φ w) - e t ^ p * e w ^ p) (b := (e (φ t) - e t ^ p) * e w ^ p) (by
    rw [norm_mul, norm_pow, hw, one_pow, mul_one]; exact f1)
  have e1 : e (φ t) * e (φ w) - e t ^ p * e w ^ p - (e (φ t) - e t ^ p) * e w ^ p =
      e (φ t) * (e (φ w) - e w ^ p) := by ring
  rwa [e1, norm_mul, n1, one_mul] at key

lemma tors (x : Ql p) (m : ℕ) (hm : ¬ p ∣ m) (hx : x ^ m = 1) (h1 : ‖x - 1‖ < 1) : x = 1 := by
  by_contra hc
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have nx : ‖x‖ ≤ 1 := (norm_root m0 hx).le
  have s0 : ∑ i ∈ Finset.range m, x ^ i = 0 := by
    have := geom_sum_mul x m
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hc)
  have s1 : ‖∑ i ∈ Finset.range m, (x ^ i - 1)‖ < 1 := padicComplex_norm_sum_lt_one _ _ fun i _ => by
    simpa using pw nx (by simp) h1 i
  rw [Finset.sum_sub_distrib, s0] at s1
  have s2 : ‖(m : Ql p)‖ < 1 := by simpa using s1
  have s3 : ‖(m : Ql p)‖ = 1 := by
    have : (m : Ql p) = ((m : ℚ_[p]) : Ql p) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm)
  exact absurd s2 (by rw [s3]; exact lt_irrefl 1)

end norm
end ModularityOverCMFields.FrobeniusCongruenceNorms
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
open DiagonalCurves.JacobiSumHeckeCharacter (padicComplex_norm_add_lt₂ padicComplex_norm_sub_lt)
noncomputable section
namespace ModularityOverCMFields.FrobeniusCongruenceNorms
open ModularityOverCMFields.Z

variable {p : ℕ} {P : Ideal Zb} {φ : G}

lemma chineseRemainder_orderOf_zmod_mul_eq_lcm (Q a b : ℕ) (h : a.Coprime b) :
    orderOf (Q : ZMod (a * b)) = (orderOf (Q : ZMod a)).lcm (orderOf (Q : ZMod b)) := by
  have e1 := (ZMod.chineseRemainder h).toMulEquiv.orderOf_eq (Q : ZMod (a * b))
  have e2 : (ZMod.chineseRemainder h).toMulEquiv (Q : ZMod (a * b)) = ((Q : ZMod a), (Q : ZMod b)) :=
    (map_natCast (ZMod.chineseRemainder h) Q).trans (by ext <;> simp)
  rw [← e1, e2, Prod.orderOf]

lemma sq {Q m : ℕ} (h : (Q : ZMod p) ^ m = 1) : (Q : ZMod (p ^ 2)) ^ (m * p) = 1 := by
  have dv : (p : ℤ) ∣ (Q : ℤ) ^ m - 1 := (CharP.intCast_eq_zero_iff (ZMod p) p _).1 (by push_cast; rw [h, sub_self])
  have dv2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := (Q : ℤ) ^ m) (b := 1) dv 1
  have e : (((Q : ℤ) ^ m) ^ p ^ 1 - 1 ^ p ^ 1 : ℤ) = ((Q : ℤ) ^ (m * p) - 1) := by simp [pow_mul]
  rw [e, show ((p : ℤ) ^ (1 + 1)) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl] at dv2
  have e2 := (CharP.intCast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2) _).2 dv2
  push_cast at e2
  exact sub_eq_zero.1 e2

lemma zmod_pow_eq_one_iff_sub_one_mem (hp : p.Prime) (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (Q m : ℕ) :
    (Q : ZMod p) ^ m = 1 ↔ ((Q ^ m : ℕ) : Zb) - 1 ∈ P := by
  have e : ((Q ^ m : ℕ) : Zb) - 1 = (((Q : ℤ) ^ m - 1 : ℤ) : Zb) := by push_cast; rfl
  rw [e, int_mem hp hP h, ← CharP.intCast_eq_zero_iff (ZMod p) p]
  push_cast
  exact sub_eq_zero.symm

lemma ord_dvd {Q n D : ℕ} (hc : (p ^ 2).Coprime n) (h1 : orderOf (Q : ZMod (p ^ 2)) ∣ D)
    (h2 : orderOf (Q : ZMod n) ∣ D) : orderOf (Q : ZMod (p ^ 2 * n)) ∣ D := by
  rw [chineseRemainder_orderOf_zmod_mul_eq_lcm _ _ _ hc]
  exact Nat.lcm_dvd h1 h2

lemma n_ord {Q n : ℕ} (hn : n.Prime) (hQ : ¬ n ∣ Q) : orderOf (Q : ZMod n) ∣ n - 1 := by
  haveI : Fact n.Prime := ⟨hn⟩
  exact ZMod.orderOf_dvd_card_sub_one (fun e => hQ ((CharP.cast_eq_zero_iff (ZMod n) n Q).1 e))

lemma prim {N : ℕ} (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  haveI : NeZero N := ⟨hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma quot {u : Qb} {m : ℕ} (hm : 0 < m) (u0 : u ≠ 0) (h : φ (u ^ m) = u ^ m) (hv : φ u ≠ u) :
    ∃ X : Zb, X ^ m = 1 ∧ X ≠ 1 ∧ φ u = X * u := by
  have h1 : (φ u / u) ^ m = 1 := by
    rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ u0)]
  obtain ⟨X, hX⟩ := ex_root hm h1
  refine ⟨X, NumberField.RingOfIntegers.ext (by simpa [hX] using h1), fun e => hv ?_, ?_⟩
  · have : φ u / u = 1 := by rw [← hX, e]; simp
    exact (div_eq_one_iff_eq u0).1 this
  · rw [hX, div_mul_cancel₀ _ u0]

theorem ra0 : ReductionTorsionCase := by
  refine ⟨?_, chineseRemainder_orderOf_zmod_mul_eq_lcm, fun p _ x m => tors x m⟩
  intro Q r p P φ N' hr hp hpd hP h hF ⟨b, z, y, hz, hy, h1, h2, h3, _, _⟩
  have hpr : ¬ p ∣ r := fun g => hpd (g.mul_right Q)
  have hpQ : ¬ p ∣ Q := fun g => hpd (g.mul_left r)
  have hpN : ∀ c, ¬ p ∣ r ^ c := fun c g => hpr (hp.dvd_of_dvd_pow g)
  have hrp : 0 < r := hr.pos
  have zr : IsPrimitiveRoot (z ^ r) (r ^ b) := hz.pow (by positivity) (pow_succ' r b)
  obtain ⟨m, hm⟩ := dvd_of_fix hp hP h hF zr (by positivity) (hpN b) h1
  have z0 : z ≠ 0 := hz.ne_zero (by positivity)
  obtain ⟨X, X1, X2, X3⟩ := quot hrp z0 h1 h3
  have hrm : ¬ r ∣ m := by
    rintro ⟨c, rfl⟩
    have d := q_pow hp hP h hF (Q := 1) (m := c) (N := r ^ (b + 1)) (y := z) (by positivity)
      (by simpa using hz.pow_eq_one) (fun g => hp.one_lt.ne' (Nat.dvd_one.1 g)) (by rw [hm]; ring) X3
    refine sub_one_not_mem hp hP h X1 X2 hpr ?_
    have := P.neg_mem d
    simpa using this
  have zp : (Q : ZMod p) ^ m = 1 := (zmod_pow_eq_one_iff_sub_one_mem hp hP h Q m).2
    (by simpa using q_pow hp hP h hF (ξ := 1) (by positivity) hy hpQ hm (by simpa using h2))
  refine ⟨fun g => hrm (g.trans (orderOf_dvd_of_pow_eq_one zp)), fun g => ?_⟩
  rcases (hr.dvd_mul).1 (g.trans (orderOf_dvd_of_pow_eq_one (sq zp))) with g | g
  · exact hrm g
  · exact hpr (by rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 g])

end ModularityOverCMFields.FrobeniusCongruenceNorms
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
open DiagonalCurves.JacobiSumHeckeCharacter (padicComplex_norm_add_lt₂ padicComplex_norm_sub_lt norm_root)
open ModularityOverCMFields.FrobeniusCongruenceNorms
noncomputable section
namespace ModularityOverCMFields.Z

theorem ra : ReductionTorsionCase := ra0

theorem rb : ReductionIndependentCase := by
  intro Q r n p _ P φ e x y w hA hr hn hnr hrp hpQ hnQ hx hφ hc hfx hy hfy hw hmv hlt
  have hp : p.Prime := Fact.out
  obtain ⟨hP, h, hF, hE⟩ := hA
  have hpr : ¬ p ∣ r := fun g => by have := Nat.le_of_dvd hr.pos g; omega
  have n2 := hn.two_le
  obtain ⟨ζ, hζ⟩ := prim hr.pos
  obtain ⟨m, hm⟩ := dvd_of_fix hp hP h hF hζ hr.pos hpr (mem_Gal_cyc.1 hc ζ hζ.pow_eq_one)
  have zp : (Q : ZMod p) ^ m = 1 := (zmod_pow_eq_one_iff_sub_one_mem hp hP h Q m).2
    (by simpa using q_pow hp hP h hF (ξ := 1) hr.pos hy hpQ hm (by simpa using hfy))
  have hcop : (p ^ 2).Coprime n := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hn).2 (by omega))
  obtain ⟨g, hg⟩ : orderOf (Q : ZMod (p ^ 2 * n)) ∣ m * p * (n - 1) :=
    ord_dvd hcop ((orderOf_dvd_of_pow_eq_one (sq zp)).mul_right _) ((n_ord hn hnQ).mul_left _)
  have c1 : ‖e x ^ (m * p * (n - 1)) - 1‖ < 1 := by
    rw [hg, pow_mul]
    exact pw1 hlt g
  have x0 : x ≠ 0 := fun g0 => by rw [g0, map_zero, norm_zero] at hx; exact zero_ne_one hx
  have w0 : w ≠ 0 := fun g0 => x0 (by rw [← hw, g0, zero_pow hr.ne_zero])
  obtain ⟨X, X1, X2, X3⟩ := quot (φ := φ) hr.pos w0 (by rw [hw, hfx]) hmv
  have nW : ‖e w‖ = 1 := by
    have : ‖e w‖ ^ r = 1 := by rw [← norm_pow, ← map_pow, hw, hx]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hr.ne_zero).1 this
  have nX : ‖e X‖ = 1 := norm_root hr.ne_zero (a := e X) (by
    rw [← map_pow]
    have : (X : Qb) ^ r = 1 := by exact_mod_cast congrArg (fun u : Zb => (u : Qb)) X1
    rw [this, map_one])
  have fn := frob_norm hp hP h hF hE hφ nW
  have c3 : ‖e X - e x ^ m‖ < 1 := by
    have e0 : e x ^ m = e w ^ (p - 1) := by rw [← hw, map_pow, ← pow_mul, ← hm]
    have pe : e w ^ p = e w ^ (p - 1) * e w := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    have e1 : e (φ w) - e w ^ p = (e X - e x ^ m) * e w := by
      rw [X3, map_mul, e0, pe]
      ring
    rwa [e1, norm_mul, nW, mul_one] at fn
  have c2 := pw nX.le (by rw [norm_pow, hx, one_pow]) c3
    (p * (n - 1))
  rw [← pow_mul, ← mul_assoc] at c2
  have c4 : ‖e X ^ (p * (n - 1)) - 1‖ < 1 := by
    have := padicComplex_norm_add_lt₂ c2 c1
    simpa using this
  have X4 : X ^ (p * (n - 1)) ≠ 1 := fun g1 => by
    have : Fact r.Prime := ⟨hr⟩
    have o := orderOf_eq_prime X1 X2
    have d := orderOf_dvd_of_pow_eq_one g1
    rw [o] at d
    rcases (hr.dvd_mul).1 d with d | d
    · exact hpr (by rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 d])
    · have := Nat.le_of_dvd (by omega) d
      omega
  refine sub_one_not_mem hp hP h (X := X ^ (p * (n - 1))) (m := r)
    (by rw [← pow_mul, mul_comm, pow_mul, X1, one_pow]) X4 hpr ((hE _).2 ?_)
  simpa using c4

theorem rc : RC := by
  intro Q k s n p _ P φ e x w hA hn hnp hkp hpQ hnQ hk hxq hc hw hmv hlt
  have hp : p.Prime := Fact.out
  obtain ⟨hP, h, hF, hE⟩ := hA
  have n2 := hn.two_le
  have hp2 : ¬ p ∣ 2 := fun g => by have := Nat.le_of_dvd (by norm_num) g; omega
  have hpw : ∀ c, ¬ p ∣ 2 ^ c := fun c g => hp2 (hp.dvd_of_dvd_pow g)
  obtain ⟨ζ, hζ⟩ := prim (N := 2 ^ (s + k + n)) (by positivity)
  obtain ⟨t, ht⟩ := dvd_of_fix hp hP h hF hζ (by positivity) (hpw _) (mem_Gal_cyc.1 hc ζ hζ.pow_eq_one)
  have hM : p - 1 = 2 ^ s * (2 ^ (k + n) * t) := by rw [ht]; ring
  have Q0 : (Q : Qb) ≠ 0 := Nat.cast_ne_zero.2 fun g => hpQ (g ▸ dvd_zero p)
  have w0 : w ≠ 0 := fun g => Q0 (by rw [← hw, g, zero_pow (by positivity)])
  obtain ⟨X, X1, X2, X3⟩ := quot (φ := φ) (m := 2 ^ s) (by positivity) w0 (by rw [hw, map_natCast]) hmv
  have z1 := q_pow hp hP h hF (by positivity) hw hpQ hM X3
  have zM : (Q : ZMod p) ^ (2 ^ (k + n) * t) ≠ 1 := fun g => by
    have g2 := (zmod_pow_eq_one_iff_sub_one_mem hp hP h _ _).1 g
    refine sub_one_not_mem hp hP h X1 X2 (hpw s) ?_
    have := P.sub_mem g2 z1
    simpa using this
  have Qz : (Q : ZMod p) ≠ 0 := fun g => hpQ ((CharP.cast_eq_zero_iff (ZMod p) p Q).1 g)
  have : Fact p.Prime := ⟨hp⟩
  have O1 : orderOf (Q : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one Qz
  have O0 : orderOf (Q : ZMod p) ≠ 0 := fun g => by
    have := Nat.eq_zero_of_zero_dvd (g ▸ O1)
    have := hp.two_le
    omega
  obtain ⟨a, o, ho, hO⟩ := Nat.exists_eq_two_pow_mul_odd O0
  have ha : k + n < a := by
    by_contra hle
    refine zM (orderOf_dvd_iff_pow_eq_one.1 ?_)
    rw [hO]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left a (Nat.coprime_two_left.2 ho))
      ((pow_dvd_pow 2 (by omega)).mul_right t) ?_
    have d : o ∣ 2 ^ s * (2 ^ (k + n) * t) := hM ▸ (Dvd.intro_left _ hO.symm).trans O1
    exact (Nat.Coprime.pow_right s (Nat.coprime_two_right.2 ho)).dvd_of_dvd_mul_left d
  obtain ⟨β, n1, hn1, hnn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  obtain ⟨v, k', hk', hkk⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hβ : β < n := by
    have := Nat.lt_two_pow_self (n := β)
    have : 2 ^ β ≤ n - 1 := hnn ▸ Nat.le_mul_of_pos_right _ hn1.pos
    omega
  have hv : v < k := by
    have := Nat.lt_two_pow_self (n := v)
    have : 2 ^ v ≤ k := hkk ▸ Nat.le_mul_of_pos_right _ hk'.pos
    omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hcop : (p ^ 2).Coprime n := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp hn).2 (by omega))
  have hodd : Odd (p * o * n1) := ((hp.odd_of_ne_two (by omega)).mul ho).mul hn1
  obtain ⟨g, hg⟩ : orderOf (Q : ZMod (p ^ 2 * n)) ∣ 2 ^ (a' + 1) * (p * o * n1) := by
    refine ord_dvd hcop ((orderOf_dvd_of_pow_eq_one (sq (pow_orderOf_eq_one _))).trans ?_)
      ((n_ord hn hnQ).trans ?_)
    · rw [hO]
      exact ⟨n1, by ring⟩
    · rw [hnn]
      exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) (Dvd.intro_left _ rfl)
  have c1 : ‖e x ^ (2 ^ (a' + 1) * (p * o * n1)) - 1‖ < 1 := by
    rw [hg, pow_mul]
    exact pw1 hlt g
  set u := p * o * n1 with hu
  have h2 : 2 ^ (a' - v) * 2 ^ v = 2 ^ a' := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hkE : k * (2 ^ (a' - v) * u * k') = 2 ^ a' * (u * k' ^ 2) := by
    rw [← h2, hkk]; ring
  set E := 2 ^ (a' - v) * u * k' with hE'
  have c2 : ‖e x ^ (2 * k * E) - 1‖ < 1 := by
    have e1 : 2 * k * E = 2 ^ (a' + 1) * u * k' ^ 2 := by
      rw [mul_assoc, hkE]; ring
    rw [e1, pow_mul]
    exact pw1 c1 _
  have m1 : e x ^ (2 * k * E) * (Q : Ql p) ^ (k * E) = 1 := by
    have := congrArg (fun u => e u ^ E) hxq
    simpa [mul_pow, ← pow_mul] using this
  have nC : ‖(Q : Ql p) ^ (k * E)‖ ≤ 1 := by
    have := nle (e := e) ((Q ^ (k * E) : ℕ) : Zb)
    simpa using this
  have c3 : ‖(Q : Ql p) ^ (k * E) - 1‖ < 1 := by
    have e3 : (Q : Ql p) ^ (k * E) - 1 = -((Q : Ql p) ^ (k * E) * (e x ^ (2 * k * E) - 1)) := by
      linear_combination m1
    rw [e3, norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) nC).trans_lt c2
  have z2 : (Q : ZMod p) ^ (k * E) = 1 := (zmod_pow_eq_one_iff_sub_one_mem hp hP h _ _).2 ((hE _).2 (by simpa using c3))
  have d := orderOf_dvd_of_pow_eq_one z2
  rw [hO, hkE] at d
  have d2 : 2 ^ a' * 2 ∣ 2 ^ a' * (u * k' ^ 2) := by
    rw [← pow_succ]
    exact (Dvd.intro _ rfl).trans d
  have d3 := Nat.dvd_of_mul_dvd_mul_left (by positivity) d2
  exact (hodd.mul (hk'.pow)).not_two_dvd_nat d3

end ModularityOverCMFields.Z
end
end

import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplication
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical Matrix Pointwise
noncomputable section
namespace TotallyRealModularity.X
def IsRational {K : Type} [Field K] (E : WeierstrassCurve K) (f : Pt E →+ Pt E) : Prop :=
  ∃ p₁ p₂ d : MvPolynomial (Fin 2) K, {P | ¬ ∃ x y h h', P = .some x y h ∧ d.eval ![x, y] ≠ 0 ∧
    f P = .some (p₁.eval ![x, y] / d.eval ![x, y]) (p₂.eval ![x, y] / d.eval ![x, y]) h'}.Finite
section
variable {K : Type} [Field K] {W : WeierstrassCurve K}
def ps : Pt W → K
  | .zero => 0
  | .some x y _ => 2 * y + W.a₁ * x + W.a₃
def nx (C : Finset (Pt W)) (Q P : Pt W) : K := ∏ T ∈ C, (xc (P + T) - xc Q)
def ny (C : Finset (Pt W)) (P : Pt W) : K := ∏ T ∈ C, ps (P + T)
structure Nrm (γ : Pt W →+ Pt W) (C : Finset (Pt W)) : Prop where
  ker : ∀ P, P ∈ C ↔ γ P = 0
  x : ∀ Q ∉ C, ∃ κ : K, κ ≠ 0 ∧ ∀ P ∉ C, xc (γ P) = κ * nx C Q P + xc (γ Q)
  y : ∃ e : K, e ≠ 0 ∧ ∀ P ∉ C, ps (γ P) = e * ny C P
end
def KernelDivisorComparison : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) (D : CurveFunctionField W) (φ : Pt (W.map D.j))
  (γ : Pt W →+ Pt W) (m : ℕ) (C : Finset (Pt W)), W.Δ ≠ 0 → (2 : K) ≠ 0 → (m : K) ≠ 0 → (∀ P, P ∈ C ↔ γ P = 0) →
  Odd C.card → (∀ i, D.ev i φ = γ (m • D.ev i D.g)) → D.dg φ = 2 * (m ^ 2 * C.card) → Nrm γ C
def FrobeniusCombinationFunctionFieldPoint : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p f q : ℕ) [CharP K p] (W : WeierstrassCurve K)
  (F : K →+* K) (D : CurveFunctionField W) (m n : ℤ), p.Prime → 0 < f → q = p ^ f → (∀ x, F x = x ^ q) → W.map F = W → W.Δ ≠ 0 →
  ∃ φ : Pt (W.map D.j), (∀ i, D.ev i φ = m • D.ev i D.g + n • pm W W F (D.ev i D.g)) ∧
    D.dg φ = 2 * (m ^ 2 + T.trF W q * m * n + q * n ^ 2)
def FrobeniusQuotientEndomorphism : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p] (W : WeierstrassCurve K)
  (F : K →+* K) (m n : ℤ) (s N : ℕ), p.Prime → p ≠ 2 → (∀ x, F x = x ^ p) → W.map F = W → W.Δ ≠ 0 →
  ¬ p ∣ s * N → Odd N → m ^ 2 + T.trF W p * m * n + p * n ^ 2 = s ^ 2 * N →
  (∀ P : Pt W, s • P = 0 → m • P + n • pm W W F P = 0) →
  ∃ (γ : Pt W →+ Pt W) (C : Finset (Pt W)), C.card = N ∧ Nrm γ C
def SquareOfLocallySquare : Prop := ∀ (n : ℤ) (B : Finset ℕ), (∀ (l : ℕ) [Fact l.Prime], l ∉ B → IsSquare (n : ℚ_[l])) → IsSquare n
def DihedralTracelessProportional : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]) (B : Finset ℕ),
  IsEllipticCurveOver k W → k ≤ K → k.relfinrank K = 2 →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k P ≤ Gal K → GoodAt k W P 0) → Tate k W e ρ →
  ∀ g ∈ Gal K, ∀ g₀ ∈ Gal K, (ρ g₀).val.trace ^ 2 ≠ 4 * (ρ g₀).val.det → ∃ y : ℚ_[l],
    ((2 : ℤ_[l]) • (ρ g).val - (ρ g).val.trace • 1).map (fun z : ℤ_[l] => (z : ℚ_[l])) =
      y • ((2 : ℤ_[l]) • (ρ g₀).val - (ρ g₀).val.trace • 1).map (fun z : ℤ_[l] => (z : ℚ_[l]))
def OrdinaryDegreeOnePlaces : Prop := ∀ (k K : Fld) (W : WeierstrassCurve Qb) (B : Finset ℕ), IsEllipticCurveOver k W → k ≤ K → FiniteDimensional ℚ K →
  ∃ (P : Ideal Zb) (p : ℕ) (a : ℤ) (φ : G), P.IsMaximal ∧ Off B P ∧ p.Prime ∧ (p : Zb) ∈ P ∧ normOfPlaceUnder k P = p ∧
    GoodAt k W P a ∧ IsFrob k P φ ∧ φ ∈ Gal K ∧ ¬ (p : ℤ) ∣ a ∧ a ^ 2 < 4 * p
def GaloisFrobeniusCombinationOnTorsion : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), IsEllipticCurveOver k W → EllipticTateModule.IsDihedralCurve k W → ∃ N : ℕ, Odd N ∧ ¬ IsSquare N ∧
  ∀ B : Finset ℕ, ∃ (P : Ideal Zb) (p : ℕ) (a m n : ℤ) (s : ℕ) (φ : G), P.IsMaximal ∧ Off B P ∧ p.Prime ∧ (p : Zb) ∈ P ∧
    normOfPlaceUnder k P = p ∧ GoodAt k W P a ∧ IsFrob k P φ ∧ ¬ p ∣ s * N ∧ m ^ 2 + a * m * n + p * n ^ 2 = s ^ 2 * N ∧
    ∀ T : Pt W, s • T = 0 → m • T + n • act W φ T = 0
def Red (W : WeierstrassCurve Qb) (N : ℕ) : Prop := ∀ B : Finset ℕ, ∃ (P : Ideal Zb) (O : ValuationSubring Qb)
  (W' : WeierstrassCurve (IsLocalRing.ResidueField O)) (γ : Pt W' →+ Pt W') (C : Finset (Pt W')),
  P.IsMaximal ∧ Off B P ∧ IsValuationRingOf O P ∧ Gd O.valuation (rs O) W W' ∧ C.card = N ∧ Nrm γ C
def ExistsNonsquareDegreeOnReductions : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), IsEllipticCurveOver k W → EllipticTateModule.IsDihedralCurve k W → ∃ N, Odd N ∧ ¬ IsSquare N ∧ Red W N
def EndomorphismLiftCharZero : Prop := ∀ (W : WeierstrassCurve Qb) (N : ℕ), W.Δ ≠ 0 → Odd N → Red W N →
  ∃ (f : Pt W →+ Pt W) (C : Finset (Pt W)) (Q : Pt W) (κ r e : Qb), C.card = N ∧ (∀ P, P ∈ C ↔ f P = 0) ∧
    ∀ P ∉ C, xc (f P) = κ * nx C Q P + r ∧ ps (f P) = e * ny C P
def EndomorphismRationality : Prop := ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (f : Pt W →+ Pt W) (C : Finset (Pt W)) (Q : Pt W)
  (κ r e : K), (2 : K) ≠ 0 → (∀ P, P ∈ C ↔ f P = 0) → (∀ P ∉ C, xc (f P) = κ * nx C Q P + r ∧ ps (f P) = e * ny C P) →
  IsRational W f
def CMCriterionAlgClosure : Prop := ∀ (k : Fld) (W : WeierstrassCurve Qb), IsEllipticCurveOver k W → EllipticTateModule.IsDihedralCurve k W →
  ∃ f, IsRational W f ∧ ∀ n : ℤ, ∃ P, f P ≠ n • P
def CMTypeViaPrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* Qb) (k : Fld) (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ x, x ∈ k ↔ ∃ y, σ y = x) → IsOfCMType W → IsEllipticCurveOver k (W.map σ) ∧ EllipticTateModule.IsDihedralCurve k (W.map σ)
end TotallyRealModularity.X
end
end
section
open NumberTheorySymbols
noncomputable section
namespace TotallyRealModularity.X.G

lemma j_mod {n : ℤ} {r l : ℕ} (hr : Odd r) (hl : Odd l) (h : l % (4 * n.natAbs) = r % (4 * n.natAbs)) :
    jacobiSym n l = jacobiSym n r := by
  rw [jacobiSym.mod_right n hl, jacobiSym.mod_right n hr, h]

lemma ex_odd {q e : ℕ} {n' : ℤ} (hq : q.Prime) (q2 : q ≠ 2) (he : Odd e) (h0 : n' ≠ 0) (hn : ¬ (q : ℤ) ∣ n') :
    ∃ r : ℕ, Odd r ∧ Nat.Coprime r ((q : ℤ) ^ e * n').natAbs ∧ jacobiSym ((q : ℤ) ^ e * n') r = -1 := by
  have := Fact.mk hq
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  have c0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
  have cop : Nat.Coprime q (8 * n'.natAbs) := by
    refine (Nat.Prime.coprime_iff_not_dvd hq).2 fun h => ?_
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · have : q ∣ 2 ^ 3 := by simpa using h
      exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow this))
    · exact hn (Int.natCast_dvd.2 h)
  obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder cop c.val 1
  have n0 : 0 < n'.natAbs := Int.natAbs_pos.2 h0
  have r8 : r ≡ 1 [MOD 8] := r2.of_dvd (Dvd.intro _ rfl)
  have r4 : r % 4 = 1 := by
    have : r % 8 = 1 := r8
    omega
  have ro : Odd r := Nat.odd_iff.2 (by omega)
  have rq : (r : ZMod q) = c := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 r1]; simp
  have rn : r % (4 * n'.natAbs) = 1 % (4 * n'.natAbs) := by
    have : r ≡ 1 [MOD 4 * n'.natAbs] := r2.of_dvd ⟨2, by ring⟩
    exact this
  have qo : Odd q := hq.odd_of_ne_two q2
  have e1 : jacobiSym n' r = 1 := by
    rw [j_mod odd_one ro rn, jacobiSym.one_right]
  have e2 : jacobiSym (q : ℤ) r = -1 := by
    have := jacobiSym.quadratic_reciprocity_one_mod_four r4 qo
    rw [← this, ← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_neg_one_iff q).2 (by simpa [rq] using hc)
  refine ⟨r, ro, ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    refine Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ?_) ?_
    · refine ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => ?_).symm
      have : (r : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
      exact c0 (rq.symm.trans this)
    · have : Nat.Coprime r (8 * n'.natAbs) := by
        have : Nat.gcd r (8 * n'.natAbs) = Nat.gcd 1 (8 * n'.natAbs) := r2.gcd_eq
        simpa [Nat.Coprime] using this
      exact this.coprime_dvd_right (Dvd.intro_left _ rfl)
  · rw [jacobiSym.mul_left, jacobiSym.pow_left, e1, e2, he.neg_one_pow]; simp

lemma ex_two {b t : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hb : Odd b) :
    ∃ r : ℕ, Odd r ∧ Nat.Coprime r (ε * 2 ^ (2 * t + 1) * (b : ℤ) ^ 2).natAbs ∧
      jacobiSym (ε * 2 ^ (2 * t + 1) * (b : ℤ) ^ 2) r = -1 := by
  have cop : Nat.Coprime 8 b := Nat.Coprime.pow_left 3 (Nat.coprime_two_left.2 hb)
  obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder cop 5 1
  have r8 : r % 8 = 5 := r1
  have ro : Odd r := Nat.odd_iff.2 (by omega)
  have rb : Nat.Coprime r b := by
    have : Nat.gcd r b = Nat.gcd 1 b := r2.gcd_eq
    simpa [Nat.Coprime] using this
  have e1 : jacobiSym ε r = 1 := by
    rcases hε with rfl | rfl
    · exact jacobiSym.one_left r
    · rw [jacobiSym.at_neg_one ro]; exact ZMod.χ₄_nat_one_mod_four (by omega)
  have e2 : jacobiSym 2 r = -1 := by
    rw [jacobiSym.at_two ro, ZMod.χ₈_nat_eq_if_mod_eight]; simp [r8, Nat.odd_iff.1 ro]
  have e3 : jacobiSym ((b : ℤ) ^ 2) r = 1 := jacobiSym.sq_one' (by
    rw [Int.gcd_natCast_natCast]; exact rb.symm)
  refine ⟨r, ro, ?_, ?_⟩
  · have : (ε * 2 ^ (2 * t + 1) * (b : ℤ) ^ 2).natAbs = 2 ^ (2 * t + 1) * b ^ 2 := by
      rcases hε with rfl | rfl <;> simp [Int.natAbs_mul, Int.natAbs_pow]
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ro)) (rb.pow_right 2)
  · rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, e1, e2, e3]; simp [pow_succ, pow_mul]

lemma ex_neg {b : ℕ} (hb : b ≠ 0) :
    ∃ r : ℕ, Odd r ∧ Nat.Coprime r (-(b : ℤ) ^ 2).natAbs ∧ jacobiSym (-(b : ℤ) ^ 2) r = -1 := by
  have b0 : 0 < b := Nat.pos_of_ne_zero hb
  have ro : Odd (4 * b - 1) := Nat.odd_iff.2 (by omega)
  have rb : Nat.Coprime (4 * b - 1) b := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h1 h2 => hq.one_lt.ne' ?_)
    have h3 : q ∣ 4 * b := Dvd.dvd.mul_left h1 4
    have := Nat.dvd_sub h3 h2
    rw [show 4 * b - (4 * b - 1) = 1 by omega] at this
    exact Nat.dvd_one.1 this
  refine ⟨4 * b - 1, ro, ?_, ?_⟩
  · simpa [Int.natAbs_pow] using rb.pow_right 2
  · rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one ro, jacobiSym.sq_one' (by
      rw [Int.gcd_natCast_natCast]; exact rb.symm), ZMod.χ₄_nat_three_mod_four (by omega)]; simp

lemma two_or_odd {a : ℕ} (ha : Squarefree a) (h1 : a ≠ 1) (h2 : a ≠ 2) : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ a := by
  by_contra h
  push Not at h
  have a0 : a ≠ 0 := by rintro rfl; exact not_squarefree_zero ha
  have hk := Nat.eq_prime_pow_of_unique_prime_dvd a0 (p := 2) fun {d} hq hd => by
    by_contra hne; exact h d hq hne hd
  generalize a.primeFactorsList.length = k at hk
  subst hk
  rcases k with _ | _ | k
  · exact h1 rfl
  · exact h2 rfl
  · exact Nat.prime_two.one_lt.ne' (Nat.isUnit_iff.1 (ha 2 ⟨2 ^ k, by ring⟩))

lemma ex_r {n : ℤ} (n0 : n ≠ 0) (hn : ¬ IsSquare n) :
    ∃ r : ℕ, Odd r ∧ Nat.Coprime r n.natAbs ∧ jacobiSym n r = -1 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree n.natAbs
  have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ n = ε * (n.natAbs : ℤ) := by
    rcases Int.natAbs_eq n with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩
  obtain ⟨ε, hε, en⟩ := hε
  rw [← hab] at en
  have b0 : b ≠ 0 := by rintro rfl; simp at en; exact n0 en
  have a0 : a ≠ 0 := by rintro rfl; simp at en; exact n0 en
  by_cases a1 : a = 1
  · subst a1
    rcases hε with rfl | rfl
    · exact absurd ⟨(b : ℤ), by rw [en]; push_cast; ring⟩ hn
    · have := ex_neg b0
      rwa [show -(b : ℤ) ^ 2 = n by rw [en]; push_cast; ring] at this
  by_cases a2 : a = 2
  · subst a2
    obtain ⟨t, b', hb', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd b0 2 (by norm_num)
    have := ex_two (t := t) hε (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hb'))
    rwa [show ε * 2 ^ (2 * t + 1) * (b' : ℤ) ^ 2 = n by rw [en]; push_cast; ring] at this
  obtain ⟨q, hq, q2, qa⟩ := two_or_odd ha a1 a2
  obtain ⟨a', rfl⟩ := qa
  obtain ⟨t, b', hb', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd b0 q hq.one_lt.ne'
  have qa' : ¬ q ∣ a' := fun ⟨c, hc⟩ => hq.one_lt.ne' (Nat.isUnit_iff.1 (ha q ⟨c, by rw [hc]; ring⟩))
  have a'0 : a' ≠ 0 := by rintro rfl; simp at a0
  have hq' := Nat.prime_iff_prime_int.1 hq
  have n'0 : ε * (b' : ℤ) ^ 2 * a' ≠ 0 := by
    have b'0 : b' ≠ 0 := by rintro rfl; simp at b0
    rcases hε with rfl | rfl <;> simp [b'0, a'0]
  have nd : ¬ (q : ℤ) ∣ ε * (b' : ℤ) ^ 2 * a' := by
    intro h
    rcases hq'.dvd_or_dvd h with h | h
    · rcases hq'.dvd_or_dvd h with h | h
      · rcases hε with rfl | rfl
        · exact hq'.not_isUnit (isUnit_of_dvd_one h)
        · exact hq'.not_isUnit (isUnit_of_dvd_one (by simpa using h))
      · exact hb' (Int.natCast_dvd_natCast.1 (hq'.dvd_of_dvd_pow h))
    · exact qa' (Int.natCast_dvd_natCast.1 h)
  have := ex_odd (e := 2 * t + 1) hq q2 (odd_two_mul_add_one t) n'0 nd
  rwa [show (q : ℤ) ^ (2 * t + 1) * (ε * (b' : ℤ) ^ 2 * a') = n by rw [en]; push_cast; ring] at this

lemma sq_red {l : ℕ} [Fact l.Prime] {n : ℤ} (hx : IsSquare (n : ℚ_[l])) : IsSquare (n : ZMod l) := by
  obtain ⟨x, hx⟩ := hx
  have hx1 : ‖x‖ ≤ 1 := by
    have h1 : ‖(n : ℚ_[l])‖ ≤ 1 := PadicInt.norm_le_one (n : ℤ_[l])
    rw [hx, norm_mul] at h1
    nlinarith [norm_nonneg x]
  let y : ℤ_[l] := ⟨x, hx1⟩
  have hy : (n : ℤ_[l]) = y * y := Subtype.ext (by rw [PadicInt.coe_mul, PadicInt.coe_intCast]; exact hx)
  exact ⟨PadicInt.toZMod y, by rw [← map_mul, ← hy, map_intCast]⟩

theorem sq_aux : SquareOfLocallySquare := by
  intro n B h
  by_contra hn
  have n0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  obtain ⟨r, ro, rc, rj⟩ := ex_r n0 hn
  have := NeZero.mk (show 4 * n.natAbs ≠ 0 by have := Int.natAbs_pos.2 n0; omega)
  have hu : IsUnit (r : ZMod (4 * n.natAbs)) := (ZMod.isUnit_iff_coprime r _).2
    (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 ro) |>.coprime_dvd_right
      (by norm_num)) rc)
  obtain ⟨l, hl, lp, le⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (B.sup id + 2)
  have := Fact.mk lp
  have lo : Odd l := lp.odd_of_ne_two (by omega)
  have lB : l ∉ B := fun hB => by have := Finset.le_sup (f := id) hB; simp at this; omega
  have hj : jacobiSym n l = -1 := by
    rw [j_mod ro lo ((ZMod.natCast_eq_natCast_iff' _ _ _).1 le)]; exact rj
  exact (legendreSym.eq_neg_one_iff l).1 (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hj) (sq_red (h l lB))

end TotallyRealModularity.X.G
end
end
section
open WeierstrassCurve EllipticTateModule MvPolynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.L
variable {K : Type} [Field K]

def IsPolynomialOverPowerOf (D : MvPolynomial (Fin 2) K) (g : K → K → K) : Prop :=
  ∃ (p : MvPolynomial (Fin 2) K) (n : ℕ), ∀ x y, D.eval ![x, y] ≠ 0 →
    g x y = p.eval ![x, y] / D.eval ![x, y] ^ n

namespace IsPolynomialOverPowerOf
variable {D : MvPolynomial (Fin 2) K} {f g : K → K → K}
theorem cst (D : MvPolynomial (Fin 2) K) (c : K) : IsPolynomialOverPowerOf D fun _ _ => c := ⟨C c, 0, fun x y _ => by simp⟩
theorem vx (D : MvPolynomial (Fin 2) K) : IsPolynomialOverPowerOf D fun x _ => x := ⟨X 0, 0, fun x y _ => by simp⟩
theorem vy (D : MvPolynomial (Fin 2) K) : IsPolynomialOverPowerOf D fun _ y => y := ⟨X 1, 0, fun x y _ => by simp⟩
theorem add (hf : IsPolynomialOverPowerOf D f) (hg : IsPolynomialOverPowerOf D g) : IsPolynomialOverPowerOf D fun x y => f x y + g x y := by
  obtain ⟨p, n, hp⟩ := hf; obtain ⟨q, m, hq⟩ := hg
  refine ⟨p * D ^ m + q * D ^ n, n + m, fun x y h => ?_⟩
  show f x y + g x y = _
  rw [hp x y h, hq x y h]; simp only [map_add, map_mul, map_pow]; field_simp; ring
theorem sub (hf : IsPolynomialOverPowerOf D f) (hg : IsPolynomialOverPowerOf D g) : IsPolynomialOverPowerOf D fun x y => f x y - g x y := by
  obtain ⟨p, n, hp⟩ := hf; obtain ⟨q, m, hq⟩ := hg
  refine ⟨p * D ^ m - q * D ^ n, n + m, fun x y h => ?_⟩
  show f x y - g x y = _
  rw [hp x y h, hq x y h]; simp only [map_sub, map_mul, map_pow]; field_simp; ring
theorem mul (hf : IsPolynomialOverPowerOf D f) (hg : IsPolynomialOverPowerOf D g) : IsPolynomialOverPowerOf D fun x y => f x y * g x y := by
  obtain ⟨p, n, hp⟩ := hf; obtain ⟨q, m, hq⟩ := hg
  refine ⟨p * q, n + m, fun x y h => ?_⟩
  show f x y * g x y = _
  rw [hp x y h, hq x y h]; simp only [map_mul]; field_simp; ring
theorem div {F E : MvPolynomial (Fin 2) K} (hF : F * E = D) (hf : IsPolynomialOverPowerOf D f) :
    IsPolynomialOverPowerOf D fun x y => f x y / F.eval ![x, y] := by
  obtain ⟨p, n, hp⟩ := hf
  refine ⟨p * E, n + 1, fun x y h => ?_⟩
  have h' := h
  rw [← hF, map_mul] at h'
  have h1 := left_ne_zero_of_mul h'
  have h2 := right_ne_zero_of_mul h'
  show f x y / _ = _
  rw [hp x y h, ← hF]; simp only [map_mul]; field_simp; ring
theorem prod {ι : Type} (s : Finset ι) (g : ι → K → K → K) (h : ∀ i ∈ s, IsPolynomialOverPowerOf D (g i)) :
    IsPolynomialOverPowerOf D fun x y => ∏ i ∈ s, g i x y := by
  induction s using Finset.induction_on with
  | empty => simpa using cst D 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end IsPolynomialOverPowerOf

variable (W : WeierstrassCurve K)
def ax (a b x y : K) : K := ((y - b) / (x - a)) * ((y - b) / (x - a)) + W.a₁ * ((y - b) / (x - a)) - W.a₂ - x - a
def ay (a b x y : K) : K :=
  -2 * ((y - b) / (x - a)) * (ax W a b x y - x) - 2 * y - W.a₁ * ax W a b x y - W.a₃
def gx : Pt W → K → K → K
  | .zero => fun x _ => x
  | .some a b _ => ax W a b
def gy : Pt W → K → K → K
  | .zero => fun x y => 2 * y + W.a₁ * x + W.a₃
  | .some a b _ => ay W a b

variable {W}
theorem ev (T : Pt W) {x y : K} (h : W.toAffine.Nonsingular x y) (hx : x ≠ xc T) :
    xc (.some x y h + T) = gx W T x y ∧ X.ps (.some x y h + T) = gy W T x y := by
  cases T with
  | zero => exact ⟨rfl, rfl⟩
  | some a b hT =>
    change x ≠ a at hx
    rw [Affine.Point.add_of_X_ne hx]
    simp only [xc, X.ps, gx, gy, ay, ax, Affine.slope_of_X_ne hx, Affine.addX, Affine.addY, Affine.negY,
      Affine.negAddY]
    simp only [show W.toAffine.a₁ = W.a₁ from rfl, show W.toAffine.a₂ = W.a₂ from rfl,
      show W.toAffine.a₃ = W.a₃ from rfl]
    constructor <;> ring

theorem rtT (D : MvPolynomial (Fin 2) K) (T : Pt W) (hT : ∃ E, (X 0 - C (xc T)) * E = D) :
    IsPolynomialOverPowerOf D (gx W T) ∧ IsPolynomialOverPowerOf D (gy W T) := by
  cases T with
  | zero => exact ⟨IsPolynomialOverPowerOf.vx D, (((IsPolynomialOverPowerOf.cst D 2).mul (IsPolynomialOverPowerOf.vy D)).add ((IsPolynomialOverPowerOf.cst D W.a₁).mul (IsPolynomialOverPowerOf.vx D))).add (IsPolynomialOverPowerOf.cst D _)⟩
  | some a b h =>
    obtain ⟨E, hE⟩ := hT
    have e : ∀ x y : K, (X 0 - C a : MvPolynomial (Fin 2) K).eval ![x, y] = x - a := by simp
    have l : IsPolynomialOverPowerOf D fun x y => (y - b) / (x - a) := by
      have := IsPolynomialOverPowerOf.div hE ((IsPolynomialOverPowerOf.vy D).sub (IsPolynomialOverPowerOf.cst D b))
      simpa only [xc, e] using this
    have hx : IsPolynomialOverPowerOf D (ax W a b) :=
      ((((l.mul l).add ((IsPolynomialOverPowerOf.cst D W.a₁).mul l)).sub (IsPolynomialOverPowerOf.cst D W.a₂)).sub (IsPolynomialOverPowerOf.vx D)).sub (IsPolynomialOverPowerOf.cst D a)
    refine ⟨hx, ?_⟩
    show IsPolynomialOverPowerOf D (ay W a b)
    exact (((((IsPolynomialOverPowerOf.cst D (-2)).mul l).mul (hx.sub (IsPolynomialOverPowerOf.vx D))).sub ((IsPolynomialOverPowerOf.cst D 2).mul (IsPolynomialOverPowerOf.vy D))).sub
      ((IsPolynomialOverPowerOf.cst D W.a₁).mul hx)).sub (IsPolynomialOverPowerOf.cst D W.a₃)

theorem finite_points_xCoord_eq (a : K) : {P : Pt W | xc P = a}.Finite := by
  by_cases h : ∃ P₀ : Pt W, P₀ ≠ 0 ∧ xc P₀ = a
  · obtain ⟨P₀, h0, hP₀⟩ := h
    refine (Set.toFinite ({0, P₀, -P₀} : Finset (Pt W))).subset fun P hP => ?_
    cases P₀ with
    | zero => exact absurd rfl h0
    | some x₀ y₀ h₀ =>
      cases P with
      | zero => exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
      | some x y hh =>
        change x = a at hP; change x₀ = a at hP₀; subst hP hP₀
        rcases Affine.Y_eq_of_X_eq hh.1 h₀.1 rfl with c | c
        · subst c; simp
        · subst c; simp [Affine.Point.neg_some]
  · push_neg at h
    refine (Set.finite_singleton (0 : Pt W)).subset fun P hP => ?_
    by_contra c; exact h P c hP

theorem some_eq {x y x' y' : K} (h : W.toAffine.Nonsingular x y) (ex : x = x') (ey : y = y') :
    ∃ h', (Affine.Point.some x y h : Pt W) = .some x' y' h' := by subst ex ey; exact ⟨h, rfl⟩
end TotallyRealModularity.X.L

namespace TotallyRealModularity.X.L
theorem ratL : EndomorphismRationality := by
  intro K _ W f C Q κ r e h2 hC hf
  let D : MvPolynomial (Fin 2) K := ∏ T ∈ C, (X 0 - MvPolynomial.C (xc T))
  have hD : ∀ x y : K, D.eval ![x, y] ≠ 0 → ∀ T ∈ C, x ≠ xc T := fun x y h T hT c => h (by
    simp only [D, map_prod]; exact Finset.prod_eq_zero hT (by simp [c]))
  have g : ∀ T ∈ C, IsPolynomialOverPowerOf D (gx W T) ∧ IsPolynomialOverPowerOf D (gy W T) := fun T hT =>
    rtT D T ⟨_, Finset.mul_prod_erase C (fun T => (X 0 - MvPolynomial.C (xc T) : MvPolynomial (Fin 2) K)) hT⟩
  have RX : IsPolynomialOverPowerOf D fun x y => κ * ∏ T ∈ C, (gx W T x y - xc Q) + r :=
    ((IsPolynomialOverPowerOf.cst D κ).mul (IsPolynomialOverPowerOf.prod C _ fun T hT => (g T hT).1.sub (IsPolynomialOverPowerOf.cst D _))).add (IsPolynomialOverPowerOf.cst D r)
  have RY : IsPolynomialOverPowerOf D fun x y => (2 : K)⁻¹ * (e * ∏ T ∈ C, gy W T x y - W.a₁ *
      (κ * ∏ T ∈ C, (gx W T x y - xc Q) + r) - W.a₃) :=
    (IsPolynomialOverPowerOf.cst D _).mul ((((IsPolynomialOverPowerOf.cst D e).mul (IsPolynomialOverPowerOf.prod C _ fun T hT => (g T hT).2)).sub
      ((IsPolynomialOverPowerOf.cst D W.a₁).mul RX)).sub (IsPolynomialOverPowerOf.cst D _))
  obtain ⟨p₁, n₁, h₁⟩ := RX
  obtain ⟨p₂, n₂, h₂⟩ := RY
  refine ⟨p₁ * D ^ n₂, p₂ * D ^ n₁, D ^ (n₁ + n₂), ?_⟩
  refine (((Set.finite_singleton (0 : Pt W)).union C.finite_toSet).union
    (C.finite_toSet.biUnion fun T _ => finite_points_xCoord_eq (xc T))).subset fun P hP => ?_
  by_contra hn
  apply hP
  simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Set.mem_iUnion, Set.mem_setOf_eq,
    not_or, not_exists] at hn
  obtain ⟨⟨h0, hPC⟩, hx⟩ := hn
  cases P with
  | zero => exact absurd rfl h0
  | some x y h =>
  have hD0 : D.eval ![x, y] ≠ 0 := by
    simp only [D, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun T hT => ?_
    simp only [map_sub, eval_X, eval_C]
    exact sub_ne_zero.2 fun c => hx T hT c
  have hT : ∀ T ∈ C, x ≠ xc T := hD x y hD0
  obtain ⟨ex, ey⟩ := hf _ hPC
  have nx' : nx C Q (.some x y h) = ∏ T ∈ C, (gx W T x y - xc Q) :=
    Finset.prod_congr rfl fun T hT' => by rw [(ev T h (hT T hT')).1]
  have ny' : ny C (.some x y h) = ∏ T ∈ C, gy W T x y :=
    Finset.prod_congr rfl fun T hT' => (ev T h (hT T hT')).2
  have f0 : f (.some x y h) ≠ 0 := fun c => hPC ((hC _).2 c)
  refine ⟨x, y, h, ?_⟩
  revert ex ey f0
  generalize f (.some x y h) = R
  intro ex ey f0
  cases R with
  | zero => exact absurd rfl f0
  | some X' Y' h' =>
  change X' = _ at ex
  change 2 * Y' + W.a₁ * X' + W.a₃ = _ at ey
  have d0 : (D ^ (n₁ + n₂)).eval ![x, y] ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hD0
  have e1 := h₁ x y hD0
  have e2 := h₂ x y hD0
  simp only at e1 e2
  have hY : Y' = 2⁻¹ * (e * ∏ T ∈ C, gy W T x y - W.a₁ * (κ * ∏ T ∈ C, (gx W T x y - xc Q) + r) - W.a₃) := by
    rw [← ny', ← nx', ← ex, ← ey]; field_simp; ring
  have hD1 := pow_ne_zero n₁ hD0
  have hD2 := pow_ne_zero n₂ hD0
  obtain ⟨h'', e''⟩ := some_eq h' (x' := (p₁ * D ^ n₂).eval ![x, y] / (D ^ (n₁ + n₂)).eval ![x, y])
    (y' := (p₂ * D ^ n₁).eval ![x, y] / (D ^ (n₁ + n₂)).eval ![x, y])
    (by rw [ex, nx', e1, map_mul, map_pow, map_pow, pow_add]; field_simp)
    (by rw [hY, e2, map_mul, map_pow, map_pow, pow_add]; field_simp)
  exact ⟨h'', rfl, d0, e''⟩
end TotallyRealModularity.X.L
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.K
variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem ps_sq (P : Pt W) (hP : P ≠ 0) :
    ps P ^ 2 = 4 * xc P ^ 3 + W.b₂ * xc P ^ 2 + 2 * W.b₄ * xc P + W.b₆ := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  have e := (equation_iff x y).1 h.1
  simp only [ps, xc, b₂, b₄, b₆]
  linear_combination 4 * e

theorem ps_two (P : Pt W) (hP : P ≠ 0) (h2 : 2 • P = 0) : ps P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  rw [two_nsmul] at h2
  have e := eq_neg_of_add_eq_zero_left h2
  rw [Point.neg_some, Point.some.injEq] at e
  simp only [ps, negY] at e ⊢
  linear_combination e.2

theorem twoTorsion_eq_of_xCoord_eq (h2 : (2 : K) ≠ 0) {P Q : Pt W} (hP : P ≠ 0) (hQ : Q ≠ 0) (a : 2 • P = 0) (b : 2 • Q = 0)
    (e : xc P = xc Q) : P = Q := by
  have u := ps_two P hP a
  have w := ps_two Q hQ b
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x', y', h'⟩
  · exact absurd rfl hQ
  simp only [xc] at e
  subst e
  simp only [ps] at u w
  have : y = y' := mul_left_cancel₀ h2 (by linear_combination u - w)
  subst this
  rfl

theorem fac (h2 : (2 : K) ≠ 0) (S : Finset (Pt W)) (hS : ∀ U, U ∈ S ↔ U ≠ 0 ∧ 2 • U = 0) (h3 : S.card = 3) :
    C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ = C (4 : K) * ∏ U ∈ S, (X - C (xc U)) := by
  set p : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with hp
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have nd : p.natDegree = 3 := natDegree_cubic h4
  have lc : p.leadingCoeff = 4 := leadingCoeff_cubic h4
  have p0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at nd; exact absurd nd (by norm_num)
  have inj : Set.InjOn xc (S : Set (Pt W)) := fun P hP Q hQ e =>
    twoTorsion_eq_of_xCoord_eq h2 ((hS P).1 hP).1 ((hS Q).1 hQ).1 ((hS P).1 hP).2 ((hS Q).1 hQ).2 e
  have root : ∀ U ∈ S, p.IsRoot (xc U) := fun U hU => by
    have e := ps_sq U ((hS U).1 hU).1
    rw [ps_two U ((hS U).1 hU).1 ((hS U).1 hU).2] at e
    simp only [hp, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination -e
  have ci : (S.image xc).card = 3 := by rw [Finset.card_image_of_injOn inj, h3]
  have le : (S.image xc).val ≤ p.roots := (Multiset.le_iff_subset (S.image xc).nodup).2 fun a ha => by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 ha
    exact (mem_roots p0).2 (root U hU)
  have eq : (S.image xc).val = p.roots :=
    Multiset.eq_of_le_of_card_le le (by rw [Finset.card_val, ci, ← nd]; exact card_roots' p)
  have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) (by rw [← eq, nd, Finset.card_val, ci])
  rw [lc, ← eq, ← Finset.prod_eq_multiset_prod, Finset.prod_image fun a ha b hb e => inj ha hb e] at this
  exact this.symm

theorem exS [IsAlgClosed K] (h1 : T.N1) (hΔ : W.Δ ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ S : Finset (Pt W), (∀ U, U ∈ S ↔ U ≠ 0 ∧ 2 • U = 0) ∧ S.card = 3 := by
  obtain ⟨-, hf, hc⟩ := h1 K W 2 hΔ two_ne_zero
  have hc := hc (by exact_mod_cast h2)
  have hfs : {P : Pt W | 2 • P = 0}.Finite := Set.finite_coe_iff.1 hf
  refine ⟨hfs.toFinset.erase 0, fun U => by simp [and_comm], ?_⟩
  rw [Finset.card_erase_of_mem (by simp), ← Set.ncard_eq_toFinset_card _ hfs, ← Nat.card_coe_set_eq]
  simp only [Set.coe_ofPred]
  rw [hc]; norm_num

theorem perm (γ : Pt W →+ Pt W) (C : Finset (Pt W)) (hC : ∀ P, P ∈ C ↔ γ P = 0) (ho : Odd C.card)
    (S : Finset (Pt W)) (hS : ∀ U, U ∈ S ↔ U ≠ 0 ∧ 2 • U = 0) (f : Pt W → ℤ) :
    ∑ U ∈ S, f (γ U) = ∑ U ∈ S, f U := by
  have z : ∀ U, γ U = 0 → 2 • U = 0 → U = 0 := fun U a b => by
    have ck : Nat.card γ.ker = C.card := by
      rw [← Fintype.card_coe C, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [AddMonoidHom.mem_ker, hC])
    have d1 := AddSubgroup.addOrderOf_dvd_natCard γ.ker (x := U) a
    have d2 := addOrderOf_dvd_of_nsmul_eq_zero b
    rw [ck] at d1
    rcases (Nat.dvd_prime Nat.prime_two).1 d2 with h | h
    · exact AddMonoid.addOrderOf_eq_one_iff.1 h
    · rw [h] at d1; exact absurd (Nat.odd_iff.1 ho) (by omega)
  have inj : Set.InjOn γ (S : Set (Pt W)) := fun P hP Q hQ e => by
    have := z (P - Q) (by rw [map_sub, e, sub_self]) (by rw [smul_sub, ((hS P).1 hP).2, ((hS Q).1 hQ).2, sub_self])
    exact sub_eq_zero.1 this
  have im : S.image γ = S := Finset.eq_of_subset_of_card_le (fun V hV => by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hV
    obtain ⟨a, b⟩ := (hS U).1 hU
    exact (hS _).2 ⟨fun h => a (z U h b), by rw [← map_nsmul, b, map_zero]⟩)
    (by rw [Finset.card_image_of_injOn inj])
  conv_rhs => rw [← im]
  rw [Finset.sum_image fun a ha b hb e => inj ha hb e]
open EllipticTateModule.OrdinaryReductionKernel WithZero

theorem ps_sq_eq_prod_twoTorsion {L : Type} [Field L] (j : K →+* L) (h2 : (2 : K) ≠ 0) (S : Finset (Pt W))
    (hS : ∀ U, U ∈ S ↔ U ≠ 0 ∧ 2 • U = 0) (h3 : S.card = 3) (ψ : Pt (W.map j)) (h0 : ψ ≠ 0) :
    ps ψ ^ 2 = 4 * ∏ U ∈ S, (xc ψ - j (xc U)) := by
  rw [ps_sq ψ h0]
  have := congrArg (eval₂ j (xc ψ)) (fac h2 S hS h3)
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_finsetProd, eval₂_sub, map_ofNat, eval₂_ofNat,
    map_mul] at this
  simp only [map_b₂, map_b₄, map_b₆]
  linear_combination this

def trE (γ : Pt W →+ Pt W) (m : ℕ) (B P₀ : Pt W) (h : γ (m • P₀) + B = 0) :
    {P : Pt W // γ (m • P) + B = 0} ≃ {P : Pt W // γ (m • P) = 0} where
  toFun P := ⟨P - P₀, by
    rw [smul_sub, map_sub, eq_neg_of_add_eq_zero_left P.2, eq_neg_of_add_eq_zero_left h, sub_self]⟩
  invFun P := ⟨P + P₀, by rw [smul_add, map_add, P.2, zero_add, h]⟩
  left_inv P := Subtype.ext (sub_add_cancel _ _)
  right_inv P := Subtype.ext (add_sub_cancel_right _ _)

theorem fib [IsAlgClosed K] (h1 : T.N1) (hW : W.Δ ≠ 0) (m : ℕ) (hm : (m : K) ≠ 0) (c : Pt W) :
    Nat.card {P : Pt W // m • P = c} = m ^ 2 ∧ Finite {P : Pt W // m • P = c} := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨s, f, n⟩ := h1 K W m hW m0
  obtain ⟨P₀, rfl⟩ := s c
  let e : {P : Pt W // m • P = m • P₀} ≃ {P : Pt W // m • P = 0} :=
    ⟨fun P => ⟨P - P₀, by rw [smul_sub, P.2, sub_self]⟩, fun P => ⟨P + P₀, by rw [smul_add, P.2, zero_add]⟩,
      fun P => Subtype.ext (sub_add_cancel _ _), fun P => Subtype.ext (add_sub_cancel_right _ _)⟩
  exact ⟨(Nat.card_congr e).trans (n hm), Finite.of_equiv _ e.symm⟩

theorem card_ker_comp_nsmul [IsAlgClosed K] (h1 : T.N1) (hW : W.Δ ≠ 0) (γ : Pt W →+ Pt W) (m : ℕ) (hm : (m : K) ≠ 0)
    (C : Finset (Pt W)) (hC : ∀ P, P ∈ C ↔ γ P = 0) : Nat.card {P : Pt W // γ (m • P) = 0} = m ^ 2 * C.card := by
  let e : {P : Pt W // γ (m • P) = 0} ≃ Σ c : C, {P : Pt W // m • P = c.1} :=
    ⟨fun P => ⟨⟨m • P.1, (hC _).2 P.2⟩, ⟨P.1, rfl⟩⟩, fun x => ⟨x.2.1, by rw [x.2.2]; exact (hC _).1 x.1.2⟩,
      fun P => rfl, by rintro ⟨⟨c, hc⟩, ⟨P, hP⟩⟩; simp only at hP; subst hP; rfl⟩
  have : ∀ c : C, Finite {P : Pt W // m • P = c.1} := fun c => (fib h1 hW m hm c.1).2
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [fun c : C => (fib h1 hW m hm c.1).1, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_comm]

variable (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hW : W.Δ ≠ 0)

include hD hW in
theorem gen (H : ParallelogramDegreeForm.Hy D) (χ : Pt (W.map D.j)) (hχ : χ ≠ 0)
    (hc : D.dg χ = 2 * Nat.card {i // D.ev i χ = 0}) (i : D.ι) :
    LocalNaiveHeight (D.v i) χ = exp (if D.ev i χ = 0 then 2 else 0) := by
  obtain ⟨-, -, -, -, -, -, fin, -⟩ := hD K W D hW
  have hf := H.fin χ hχ
  set s := hf.toFinset
  have cs : Nat.card {i // D.ev i χ = 0} = s.card := by
    rw [← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq]; rfl
  have ge : ∀ k ∈ s, 2 ≤ log (LocalNaiveHeight (D.v k) χ) := fun k hk => (((fin χ hχ).2 k).1).1 (by simpa [s] using hk)
  have out : ∀ k, D.ev k χ ≠ 0 → LocalNaiveHeight (D.v k) χ = 1 := fun k hk => H.two χ hχ k hk
  have sum : D.dg χ = ∑ k ∈ s, log (LocalNaiveHeight (D.v k) χ) := by
    unfold CurveFunctionField.dg
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    by_contra h
    apply hk
    simp only
    rw [out k (by simpa [s] using h), log_one]
  have eq := (Finset.sum_eq_sum_iff_of_le ge).1 (by rw [← sum, hc, cs, Finset.sum_const, nsmul_eq_mul, mul_comm])
  have h0 : LocalNaiveHeight (D.v i) χ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  split_ifs with h
  · rw [← exp_log h0, eq i (by simpa [s] using h)]
  · rw [out i h, exp_zero]
end TotallyRealModularity.X.K
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule EllipticTateModule.OrdinaryReductionKernel WithZero Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.K
variable {K : Type} [Field K] {W : WeierstrassCurve K}
variable (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hW : W.Δ ≠ 0)

include hD hW in
theorem localHeight_add_const [IsAlgClosed K] (h1 : T.N1) (H : ParallelogramDegreeForm.Hy D) (φ : Pt (W.map D.j)) (γ : Pt W →+ Pt W) (m : ℕ)
    (hm : (m : K) ≠ 0) (C : Finset (Pt W)) (hC : ∀ P, P ∈ C ↔ γ P = 0)
    (hev : ∀ i, D.ev i φ = γ (m • D.ev i D.g)) (hdg : D.dg φ = 2 * (m ^ 2 * C.card)) (i : D.ι) (B : Pt W) :
    LocalNaiveHeight (D.v i) (φ + cs D hP B) = exp (if γ (m • D.ev i D.g) + B = 0 then 2 else 0) := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have d : D.dg (φ + cs D hP B) = D.dg φ := H.dgc φ B
  have dpos : D.dg φ ≠ 0 := by
    rw [hdg]
    have := Finset.card_pos.2 ⟨0, (hC 0).2 (map_zero γ)⟩
    exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) (by exact_mod_cast this.ne'))
  have ev : ∀ k, D.ev k (φ + cs D hP B) = γ (m • D.ev k D.g) + B := fun k => by
    rw [H.eadd, hev, show cs D hP B = D.c B from rfl, H.evalConst₂]
  have χ0 : φ + cs D hP B ≠ 0 := fun h => dpos (by rw [← d, h]; exact H.curve_degree_zero)
  obtain ⟨k, hk⟩ := H.place (φ := φ + cs D hP B) (d ▸ dpos)
  rw [ev] at hk
  have cnt : Nat.card {k // D.ev k (φ + cs D hP B) = 0} = m ^ 2 * C.card := by
    rw [← card_ker_comp_nsmul h1 hW γ m hm C hC, ← Nat.card_congr (trE γ m B _ hk)]
    exact Nat.card_congr ((Equiv.ofBijective _ H.bij).subtypeEquiv fun k => by rw [ev]; exact Iff.rfl)
  rw [← ev]
  exact gen D hD hW H _ χ0 (by rw [d, hdg, cnt]; push_cast; ring) i

include hL hD hW in
theorem gx (ψ : Pt (W.map D.j)) (F : Pt W → Pt W)
    (hv : ∀ i B, LocalNaiveHeight (D.v i) (ψ + cs D hP B) = exp (if F (D.ev i D.g) + B = 0 then 2 else 0))
    (ne : ∀ B, ψ + cs D hP B ≠ 0) (i : D.ι) {B : Pt W} (hB : B ≠ 0) :
    D.v i (xc ψ - D.j (xc B)) = exp ((if F (D.ev i D.g) = 0 then 2 else 0) -
      (if F (D.ev i D.g) + B = 0 then 1 else 0) - (if F (D.ev i D.g) + -B = 0 then 1 else 0)) := by
  obtain ⟨g, -⟩ := hD K W D hW
  obtain ⟨inj, -, hx⟩ := (hP K D.L W).1 D.j _ rfl
  obtain ⟨t, t0, e, f⟩ := hL _ _ ψ (cs D hP B) (fun h0 => by simpa [h0] using (g i).int.Δ)
  have := f _ _ (g i).int
  have hx' : xc (cs D hP B) = D.j (xc B) := hx B
  have z := hv i 0
  rw [map_zero, add_zero, add_zero] at z
  have et := e (by simpa using ne 0) (fun h => hB (inj (h.trans (map_zero (cs D hP)).symm)))
    (fun h => ne (-B) (by simp [h])) (fun h => ne B (by simp [h]))
  have c1 : LocalNaiveHeight (D.v i) (cs D hP B) = 1 := by simpa [LocalNaiveHeight, hx'] using (D.cst i _).1
  rw [et, hx'] at this t0
  rw [← exp_log ((D.v i).ne_zero_iff.2 (pow_ne_zero_iff two_ne_zero |>.1 t0))]
  rw [sub_eq_add_neg ψ, ← map_neg, hv, hv, z, c1, map_pow,
    ← exp_log ((D.v i).ne_zero_iff.2 (pow_ne_zero_iff two_ne_zero |>.1 t0)), one_pow, mul_one, sq, sq] at this
  simp only [← exp_add, exp_inj] at this ⊢
  split_ifs at this ⊢ <;> omega

include hL hD hW in
theorem gy (h2 : (2 : K) ≠ 0) (S : Finset (Pt W)) (hS : ∀ U, U ∈ S ↔ U ≠ 0 ∧ 2 • U = 0) (h3 : S.card = 3)
    (ψ : Pt (W.map D.j)) (F : Pt W → Pt W)
    (hv : ∀ i B, LocalNaiveHeight (D.v i) (ψ + cs D hP B) = exp (if F (D.ev i D.g) + B = 0 then 2 else 0))
    (ne : ∀ B, ψ + cs D hP B ≠ 0) (i : D.ι) :
    D.v i (ps ψ) = exp (3 * (if F (D.ev i D.g) = 0 then 1 else 0) -
      ∑ U ∈ S, if F (D.ev i D.g) = U then 1 else 0) := by
  have ψ0 : ψ ≠ 0 := by simpa using ne 0
  have v4 : D.v i (4 : D.L) = 1 := by
    have c := D.cst i 4
    rw [map_ofNat] at c
    refine c.1.antisymm (not_lt.1 fun h => ?_)
    have := ((D.rd i).ker _ c.1).2 h
    rw [c.2] at this
    exact h2 (mul_self_eq_zero.1 (by linear_combination this))
  have each : ∀ U ∈ S, D.v i (xc ψ - D.j (xc U)) = exp (2 * (if F (D.ev i D.g) = 0 then 1 else 0) -
      2 * (if F (D.ev i D.g) = U then 1 else 0)) := fun U hU => by
    obtain ⟨a, b⟩ := (hS U).1 hU
    have nu : -U = U := (eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact b)).symm
    have c : (F (D.ev i D.g) + U = 0) ↔ F (D.ev i D.g) = U := by rw [add_eq_zero_iff_eq_neg, nu]
    rw [gx D hP hL hD hW ψ F hv ne i a, nu]
    simp only [c]
    congr 1
    split_ifs <;> norm_num
  have sq : D.v i (ps ψ) ^ 2 = exp (2 * (3 * (if F (D.ev i D.g) = 0 then 1 else 0) -
      ∑ U ∈ S, if F (D.ev i D.g) = U then 1 else 0)) := by
    rw [← map_pow, ps_sq_eq_prod_twoTorsion D.j h2 S hS h3 ψ ψ0, map_mul, v4, one_mul, map_prod, Finset.prod_congr rfl each, prod_exp_int_eq_exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, h3, ← Finset.mul_sum]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have n0 : D.v i (ps ψ) ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at sq; exact exp_ne_zero sq.symm
  rw [← exp_log n0] at sq ⊢
  rw [← exp_nsmul, exp_inj, nsmul_eq_mul] at sq
  rw [exp_inj]
  push_cast at sq
  linarith

include hR hD hW in
theorem pps (H : ParallelogramDegreeForm.Hy D) (i : D.ι) (ψ : Pt (W.map D.j)) (h : D.ev i ψ ≠ 0) :
    D.v i (ps ψ) ≤ 1 ∧ D.π i (ps ψ) = ps (D.ev i ψ) := by
  obtain ⟨g, -⟩ := hD K W D hW
  have a := rx hR (g i) (P := ψ) h
  rcases ψ with _ | ⟨x, y, hxy⟩
  · exact absurd (H.e0 i) h
  have ax : D.v i x ≤ 1 := a.1
  obtain ⟨vy, h', e⟩ := H.r4 i x y hxy ax
  rw [e]
  simp only [ps, map_a₁, map_a₃]
  have c2 := D.cst i 2
  rw [map_ofNat] at c2
  have r1 : D.v i (2 * y) ≤ 1 ∧ D.π i (2 * y) = 2 * D.π i y :=
    ⟨by rw [map_mul]; exact mul_le_one' c2.1 vy, by rw [(D.rd i).mul _ _ c2.1 vy, c2.2]⟩
  have r2 : D.v i (D.j W.a₁ * x) ≤ 1 ∧ D.π i (D.j W.a₁ * x) = W.a₁ * D.π i x :=
    ⟨by rw [map_mul]; exact mul_le_one' (D.cst i _).1 ax, by rw [(D.rd i).mul _ _ (D.cst i _).1 ax, (D.cst i _).2]⟩
  have r3 : D.v i (2 * y + D.j W.a₁ * x) ≤ 1 ∧ D.π i (2 * y + D.j W.a₁ * x) = 2 * D.π i y + W.a₁ * D.π i x :=
    ⟨(D.v i).map_add_le r1.1 r2.1, by rw [(D.rd i).add _ _ r1.1 r2.1, r1.2, r2.2]⟩
  exact ⟨(D.v i).map_add_le r3.1 (D.cst i _).1, by rw [(D.rd i).add _ _ r3.1 (D.cst i _).1, r3.2, (D.cst i _).2]⟩
end TotallyRealModularity.X.K
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule EllipticTateModule.OrdinaryReductionKernel WithZero
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.K

theorem valuation_prod_le_one_and_reduction_prod {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {π : K → K'} (h : IsResidueEmbedding v π) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∏ i ∈ s, f i) ≤ 1 ∧ π (∏ i ∈ s, f i) = ∏ i ∈ s, π (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert a s ha ih =>
    have ih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul _ _ ha' ih.1, ih.2, map_mul]
    exact ⟨mul_le_one' ha' ih.1, rfl⟩

variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem sum_kernel_ite_add_eq_zero (γ : Pt W →+ Pt W) (C : Finset (Pt W)) (hC : ∀ P, P ∈ C ↔ γ P = 0) (X : Pt W) (a : ℤ) :
    ∑ T ∈ C, (if X + T = 0 then a else 0) = if γ X = 0 then a else 0 := by
  simp_rw [add_eq_zero_iff_neg_eq]
  rw [Finset.sum_ite_eq]
  simp only [hC, map_neg, neg_eq_zero]

theorem functionFieldPoint_add_const_ne_zero (D : CurveFunctionField W) (H : ParallelogramDegreeForm.Hy D) (hP : T.PointMapAdditive) (φ : Pt (W.map D.j)) (γ : Pt W →+ Pt W) (m : ℕ)
    (hm : (m : K) ≠ 0) (C : Finset (Pt W)) (hC : ∀ P, P ∈ C ↔ γ P = 0) (hdg : D.dg φ = 2 * (m ^ 2 * C.card))
    (B : Pt W) : φ + cs D hP B ≠ 0 := fun h => by
  have m0 : (m : ℤ) ≠ 0 := by rintro h; rw [Int.natCast_eq_zero] at h; subst h; simp at hm
  have d : D.dg (φ + cs D hP B) = D.dg φ := H.dgc φ B
  rw [h, H.curve_degree_zero, hdg] at d
  have := Finset.card_pos.2 ⟨0, (hC 0).2 (map_zero γ)⟩
  exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ m0) (by exact_mod_cast this.ne')) d.symm

theorem nT (D : CurveFunctionField W) (H : ParallelogramDegreeForm.Hy D) (hP : T.PointMapAdditive) (m : ℕ) (hm : (m : K) ≠ 0) (T B : Pt W) :
    m • D.g + cs D hP T + cs D hP B ≠ 0 := fun h => by
  have m0 : (m : ℤ) ≠ 0 := by rintro h; rw [Int.natCast_eq_zero] at h; subst h; simp at hm
  have d1 : D.dg (m • D.g + cs D hP T + cs D hP B) = D.dg (m • D.g + cs D hP T) := H.dgc _ B
  have d2 : D.dg (m • D.g + cs D hP T) = D.dg (m • D.g) := H.dgc _ T
  have g2 : D.dg D.g = 2 := D.two
  rw [h, H.curve_degree_zero, d2, ← natCast_zsmul, ParallelogramDegreeForm.qsmul _ H.par, g2] at d1
  exact mul_ne_zero (pow_ne_zero _ m0) two_ne_zero d1.symm

theorem hvT (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hW : W.Δ ≠ 0) (m : ℕ)
    (hm : (m : K) ≠ 0) (T i B) : LocalNaiveHeight (D.v i) (m • D.g + cs D hP T + cs D hP B) =
      exp (if m • D.ev i D.g + T + B = 0 then 2 else 0) := by
  rw [add_assoc, ← map_add, hval D hP hG hR hD hW i m hm (T + B), add_assoc]

theorem evT (D : CurveFunctionField W) (H : ParallelogramDegreeForm.Hy D) (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (hW : W.Δ ≠ 0) (m : ℕ) (i T) :
    D.ev i (m • D.g + cs D hP T) = m • D.ev i D.g + T := by
  obtain ⟨g, -⟩ := hD K W D hW
  have e1 : D.ev i (m • D.g) = m • D.ev i D.g := map_nsmul (rho hR (g i)) m D.g
  rw [H.eadd, e1, show cs D hP T = D.c T from rfl, H.evalConst₂]

section
variable [IsAlgClosed K] (D : CurveFunctionField W) (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (h1 : T.N1)
  (hW : W.Δ ≠ 0) (φ : Pt (W.map D.j)) (γ : Pt W →+ Pt W) (m : ℕ) (hm : (m : K) ≠ 0) (C : Finset (Pt W))
  (hC : ∀ P, P ∈ C ↔ γ P = 0) (hev : ∀ i, D.ev i φ = γ (m • D.ev i D.g)) (hdg : D.dg φ = 2 * (m ^ 2 * C.card))
include hP hL hG hR hD h1 hW hm hC hev hdg

theorem kx (Q : Pt W) (hQ : Q ∉ C) : ∃ κ : K, κ ≠ 0 ∧ ∀ P ∉ C, xc (γ P) = κ * nx C Q P + xc (γ Q) := by
  have H := ParallelogramDegreeForm.hy hP hR hD D hW
  obtain ⟨g, -, -, -, -, -, -, bj, -, -, cn⟩ := hD K W D hW
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have γQ : γ Q ≠ 0 := fun h => hQ ((hC Q).2 h)
  have Q0 : Q ≠ 0 := fun h => γQ (by rw [h, map_zero])
  have hvφ := localHeight_add_const D hP hD hW h1 H φ γ m hm C hC hev hdg
  have nφ := functionFieldPoint_add_const_ne_zero D H hP φ γ m hm C hC hdg
  have xφ := fun k => gx D hP hL hD hW φ (fun P => γ (m • P)) hvφ nφ k γQ
  have xT := fun k T => gx D hP hL hD hW (m • D.g + cs D hP T) (fun P => m • P + T)
    (hvT D hP hG hR hD hW m hm T) (nT D H hP m hm T) k Q0
  set u := (xc φ - D.j (xc (γ Q))) / ∏ T ∈ C, (xc (m • D.g + cs D hP T) - D.j (xc Q)) with hu
  have vu : ∀ k, D.v k u = 1 := fun k => by
    rw [hu, map_div₀, map_prod, Finset.prod_congr rfl fun T _ => xT k T, prod_exp_int_eq_exp_sum, xφ k, ← exp_sub, ← exp_zero,
      exp_inj]
    simp only [Finset.sum_sub_distrib, add_right_comm _ _ Q, add_right_comm _ _ (-Q), sum_kernel_ite_add_eq_zero γ C hC, ← map_neg,
      ← map_add]
    ring
  obtain ⟨κ, hκ⟩ := cn u fun k => (vu k).le
  obtain ⟨k0, -⟩ := bj.2 0
  have u0 : u ≠ 0 := fun h => by have := vu k0; rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨κ, fun h => u0 (by rw [hκ, h, map_zero]), fun P hPC => ?_⟩
  obtain ⟨P', rfl⟩ := (h1 K W m hW m0).1 P
  obtain ⟨i, hi⟩ := bj.2 P'
  simp only at hi
  have ne1 : D.ev i φ ≠ 0 := by rw [hev, hi]; exact fun h => hPC ((hC _).2 h)
  have eT : ∀ T, D.ev i (m • D.g + cs D hP T) = m • P' + T := fun T => by rw [evT D H hP hR hD hW m i T, hi]
  have neT : ∀ T ∈ C, D.ev i (m • D.g + cs D hP T) ≠ 0 := fun T hT h => by
    rw [eT] at h
    exact hPC ((hC _).2 (by rw [eq_neg_of_add_eq_zero_left h, map_neg, (hC T).1 hT, neg_zero]))
  have a1 := rx hR (g i) (P := φ) ne1
  have aT := fun T hT => rx hR (g i) (P := m • D.g + cs D hP T) (neT T hT)
  have b1 := reduction_sub₃ (D.rd i) a1.1 (D.cst i (xc (γ Q))).1
  have bT := fun T hT => reduction_sub₃ (D.rd i) (aT T hT).1 (D.cst i (xc Q)).1
  have pr := valuation_prod_le_one_and_reduction_prod (D.rd i) C _ fun T hT => (bT T hT).1
  have p0 : ∏ T ∈ C, (xc (m • D.g + cs D hP T) - D.j (xc Q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun T _ h => exp_ne_zero (by rw [← xT i T, h, map_zero])
  have e : xc φ - D.j (xc (γ Q)) = D.j κ * ∏ T ∈ C, (xc (m • D.g + cs D hP T) - D.j (xc Q)) := by
    rw [← hκ, hu, div_mul_cancel₀ _ p0]
  have pq : ∏ T ∈ C, D.π i (xc (m • D.g + cs D hP T) - D.j (xc Q)) = ∏ T ∈ C, (xc (m • P' + T) - xc Q) :=
    Finset.prod_congr rfl fun T hT => by
      rw [(bT T hT).2, (aT T hT).2, (D.cst i _).2]
      congr 2
      exact eT T
  have := congrArg (D.π i) e
  rw [b1.2, (D.rd i).mul _ _ (D.cst i κ).1 pr.1, pr.2, pq, (D.cst i κ).2, (D.cst i (xc (γ Q))).2, a1.2] at this
  have e2 : xc (D.ev i φ) = xc (γ (m • P')) := by rw [hev, hi]
  rw [nx, ← this, sub_add_cancel]
  exact e2.symm

theorem ky (h2 : (2 : K) ≠ 0) (ho : Odd C.card) : ∃ e : K, e ≠ 0 ∧ ∀ P ∉ C, ps (γ P) = e * ny C P := by
  have H := ParallelogramDegreeForm.hy hP hR hD D hW
  obtain ⟨g, -, -, -, -, -, -, bj, -, -, cn⟩ := hD K W D hW
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨S, hS, h3⟩ := exS h1 hW h2
  have hvφ := localHeight_add_const D hP hD hW h1 H φ γ m hm C hC hev hdg
  have nφ := functionFieldPoint_add_const_ne_zero D H hP φ γ m hm C hC hdg
  have yφ := fun k => gy D hP hL hD hW h2 S hS h3 φ (fun P => γ (m • P)) hvφ nφ k
  have yT := fun k T => gy D hP hL hD hW h2 S hS h3 (m • D.g + cs D hP T) (fun P => m • P + T)
    (hvT D hP hG hR hD hW m hm T) (nT D H hP m hm T) k
  set u := ps φ / ∏ T ∈ C, ps (m • D.g + cs D hP T) with hu
  have vu : ∀ k, D.v k u = 1 := fun k => by
    rw [hu, map_div₀, map_prod, Finset.prod_congr rfl fun T _ => yT k T, prod_exp_int_eq_exp_sum, yφ k, ← exp_sub, ← exp_zero,
      exp_inj]
    have inner : ∀ U, ∑ T ∈ C, (if m • D.ev k D.g + T = U then (1 : ℤ) else 0) =
        if γ (m • D.ev k D.g) = γ U then 1 else 0 := fun U => by
      have : (if γ (m • D.ev k D.g) = γ U then (1 : ℤ) else 0) = if γ (m • D.ev k D.g - U) = 0 then 1 else 0 :=
        if_congr (by rw [map_sub, sub_eq_zero]) rfl rfl
      rw [this, ← sum_kernel_ite_add_eq_zero γ C hC]
      exact Finset.sum_congr rfl fun T _ => if_congr (by rw [sub_add_eq_add_sub, sub_eq_zero]) rfl rfl
    have pe := perm γ C hC ho S hS (fun V => if γ (m • D.ev k D.g) = V then (1 : ℤ) else 0)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kernel_ite_add_eq_zero γ C hC]
    rw [Finset.sum_comm]
    simp only [inner, pe]
    ring
  obtain ⟨e, he⟩ := cn u fun k => (vu k).le
  obtain ⟨k0, -⟩ := bj.2 0
  have u0 : u ≠ 0 := fun h => by have := vu k0; rw [h, map_zero] at this; exact zero_ne_one this
  refine ⟨e, fun h => u0 (by rw [he, h, map_zero]), fun P hPC => ?_⟩
  obtain ⟨P', rfl⟩ := (h1 K W m hW m0).1 P
  obtain ⟨i, hi⟩ := bj.2 P'
  simp only at hi
  have ne1 : D.ev i φ ≠ 0 := by rw [hev, hi]; exact fun h => hPC ((hC _).2 h)
  have eT : ∀ T, D.ev i (m • D.g + cs D hP T) = m • P' + T := fun T => by rw [evT D H hP hR hD hW m i T, hi]
  have neT : ∀ T ∈ C, D.ev i (m • D.g + cs D hP T) ≠ 0 := fun T hT h => by
    rw [eT] at h
    exact hPC ((hC _).2 (by rw [eq_neg_of_add_eq_zero_left h, map_neg, (hC T).1 hT, neg_zero]))
  have a1 := pps D hR hD hW H i φ ne1
  have aT := fun T hT => pps D hR hD hW H i _ (neT T hT)
  have pr := valuation_prod_le_one_and_reduction_prod (D.rd i) C _ fun T hT => (aT T hT).1
  have p0 : ∏ T ∈ C, ps (m • D.g + cs D hP T) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun T _ h => exp_ne_zero (by rw [← yT i T, h, map_zero])
  have e1 : ps φ = D.j e * ∏ T ∈ C, ps (m • D.g + cs D hP T) := by rw [← he, hu, div_mul_cancel₀ _ p0]
  have pq : ∏ T ∈ C, D.π i (ps (m • D.g + cs D hP T)) = ∏ T ∈ C, ps (m • P' + T) :=
    Finset.prod_congr rfl fun T hT => by rw [(aT T hT).2, eT]
  have := congrArg (D.π i) e1
  rw [a1.2, (D.rd i).mul _ _ (D.cst i e).1 pr.1, pr.2, pq, (D.cst i e).2, hev, hi] at this
  exact this
end
end TotallyRealModularity.X.K
end
end

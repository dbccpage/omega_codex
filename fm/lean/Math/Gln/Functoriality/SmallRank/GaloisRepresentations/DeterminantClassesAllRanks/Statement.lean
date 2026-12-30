import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.GeometricClass
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F

def ModulusPrimeIndex (n : ℕ) : Finset ℕ := insert 0 (n.divisors.erase 1)

def ModulusChoiceAnyRank : Prop := ∀ n p a B : ℕ, 3 ≤ n → p.Prime → p ≠ 2 → ¬ p ∣ n → 0 < a →
  ∃ (N u : ℕ) (e : ℕ → ℕ), N = e 0 * ∏ d ∈ n.divisors.erase 1, e d ∧
    (∀ d ∈ ModulusPrimeIndex n, (e d).Prime ∧ B < e d ∧ e d ≠ p) ∧
    (∀ d ∈ ModulusPrimeIndex n, ∀ d' ∈ ModulusPrimeIndex n, d ≠ d' → e d ≠ e d') ∧
    (∀ d ∈ n.divisors.erase 1, orderOf (u : ZMod (e d)) = d ∧ Odd (orderOf (p : ZMod (e d))) ∧
      (orderOf (p : ZMod (e d))).Coprime n) ∧
    1 < orderOf (u : ZMod (e 0)) ∧ orderOf (u : ZMod (e 0)) ∣ n ∧
    IsDworkParameterAnyRank N n u ∧ ¬ p ∣ N ∧ Squarefree N ∧ Nat.Coprime n N ∧
    (∀ i j : ℕ, (p : ZMod N) ^ i * (u : ZMod N) ^ j ≠ -1) ∧
    (∀ i j : ℕ, (p : ZMod N) ^ i = (u : ZMod N) ^ j → (p : ZMod N) ^ i = 1) ∧
    2 * n * n.totient * a ∣ orderOf (p : ZMod N) ∧
    4 * n ^ 2 * (p ^ a - 1) ∣ p ^ orderOf (p : ZMod N) - 1

def FermatDetIsNthPowerAnyRank : Prop := ∀ (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (L : Fld) (c : Qb), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → n < p →
  (Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) →
  FiniteDimensional ℚ L → K0 N n u ≤ L → PolarisedDeformation.CM (PolarisedDeformation.kp L) L → c ∈ PolarisedDeformation.kp L → c ≠ 0 →
  (∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  ∀ g ∈ Gal L, ∃ x : kl p, x ^ (p ^ f) = x ∧ x ^ n = (red (F.R c 0) g).val.det

def SubfieldUnitIsNthPowerOfDvd : Prop := ∀ (n p a f : ℕ) [Fact p.Prime] (x : kl p), 0 < n → 0 < a → x ≠ 0 → x ^ (p ^ a) = x →
  n * (p ^ a - 1) ∣ p ^ f - 1 → ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = x

def LocalMonodromyUnipotentDetTrace (N n l : ℕ) [Fact l.Prime] (rhob : DworkFamily.GK → GL (Fin n) (kl l)) : Prop :=
  ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ N = 1 → MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    (rhob g).val.trace = (n : kl l) ∧ (rhob g).val.det = 1

def GeometricDetClassTrivialAnyRank : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (Xp : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → n < p → 0 < f' → p ^ f' ≡ 1 [MOD N] →
  (Even n → LocalMonodromyUnipotentDetTrace N n p Fp.rhob) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) →
  ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
    ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det
end DworkFamily.DeterminantClassAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.SquareZeroTraceDet

variable {K : Type*} [Field K] {n : ℕ}

theorem trace_of_sq {A : Matrix (Fin n) (Fin n) K} (h : (A - 1) ^ 2 = 0) : A.trace = (n : K) := by
  have h0 : (A - 1).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, h⟩).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at h0
  exact h0

theorem det_of_sq {A : Matrix (Fin n) (Fin n) K} (h : (A - 1) ^ 2 = 0) : A.det = 1 := by
  have hN : IsNilpotent (1 - A) := ⟨2, by rw [← neg_sub A 1, neg_sq, h]⟩
  have hc : (1 - A).charpoly = Polynomial.X ^ n := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
    rw [Fintype.card_fin, sub_eq_zero] at this
    exact this
  have he := Matrix.eval_charpoly (1 - A) (1 : K)
  rw [hc] at he
  simpa using he.symm

end DworkFamily.DworkPicardLefschetz.SquareZeroTraceDet

namespace DworkFamily.DworkPicardLefschetz

theorem trace_det_of_picardLefschetz_unipotent {N n l : ℕ} [Fact l.Prime] {rhob : DworkFamily.GK → GL (Fin n) (kl l)} (h : DworkFamily.DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l rhob) :
    DworkFamily.DeterminantClassAllRanks.LocalMonodromyUnipotentDetTrace N n l rhob := fun t0 p g h1 h2 h3 =>
  have h2' := (h t0 p g h1 h2 h3).2
  ⟨SquareZeroTraceDet.trace_of_sq h2', SquareZeroTraceDet.det_of_sq h2'⟩

end DworkFamily.DworkPicardLefschetz

end
end
section

open scoped Classical
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.ModulusChineseRemainder

section prod
variable {S : Finset ℕ} {e : ℕ → ℕ}

lemma modEq_prod (hp : ∀ i ∈ S, (e i).Prime) (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i ≠ e j) {a b : ℕ}
    (h : ∀ i ∈ S, a ≡ b [MOD e i]) : a ≡ b [MOD ∏ i ∈ S, e i] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert k T hk ih =>
    rw [Finset.prod_insert hk]
    have hcop : (e k).Coprime (∏ i ∈ T, e i) := Nat.Coprime.prod_right fun i hiT =>
      (Nat.coprime_primes (hp k (by simp)) (hp i (by simp [hiT]))).2
        (hi k (by simp) i (by simp [hiT]) fun h' => hk (h' ▸ hiT))
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h k (by simp), ?_⟩
    exact ih (fun i h' => hp i (by simp [h']))
      (fun i h' j h'' => hi i (by simp [h']) j (by simp [h''])) (fun i h' => h i (by simp [h']))

lemma cast_eq_iff (hp : ∀ i ∈ S, (e i).Prime) (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i ≠ e j) (a b : ℕ) :
    (a : ZMod (∏ i ∈ S, e i)) = b ↔ ∀ i ∈ S, (a : ZMod (e i)) = b := by
  simp only [ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h i hiS => Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem e hiS) h, modEq_prod hp hi⟩

lemma pow_one_iff (hp : ∀ i ∈ S, (e i).Prime) (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i ≠ e j) (x m : ℕ) :
    (x : ZMod (∏ i ∈ S, e i)) ^ m = 1 ↔ ∀ i ∈ S, (x : ZMod (e i)) ^ m = 1 := by
  have := cast_eq_iff hp hi (x ^ m) 1
  simpa using this

lemma unit_sub (hp : ∀ i ∈ S, (e i).Prime) {u : ℕ} (h : ∀ i ∈ S, (u : ZMod (e i)) ≠ 1) :
    IsUnit ((1 : ZMod (∏ i ∈ S, e i)) - (u : ZMod (∏ i ∈ S, e i))) := by
  have N0 : NeZero (∏ i ∈ S, e i) := ⟨Finset.prod_ne_zero_iff.2 fun i hiS => (hp i hiS).ne_zero⟩
  obtain ⟨y, hy⟩ : ∃ y : ZMod (∏ i ∈ S, e i), y = 1 - (u : ZMod (∏ i ∈ S, e i)) := ⟨_, rfl⟩
  rw [← hy]
  have key := (ZMod.isUnit_iff_coprime y.val (∏ i ∈ S, e i)).2 (Nat.Coprime.prod_right fun i hiS => by
    refine (((hp i hiS).coprime_iff_not_dvd).2 fun hdv => ?_).symm
    have hd : e i ∣ ∏ i ∈ S, e i := Finset.dvd_prod_of_mem e hiS
    have h0 : ZMod.castHom hd (ZMod (e i)) y = 0 := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hdv
    rw [hy, map_sub, map_one, map_natCast] at h0
    exact h i hiS (sub_eq_zero.1 h0).symm)
  rwa [ZMod.natCast_zmod_val] at key

lemma ord_prod (hp : ∀ i ∈ S, (e i).Prime) (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i ≠ e j) {u n k : ℕ}
    (h : ∀ i ∈ S, orderOf (u : ZMod (e i)) ∣ n) (hkS : k ∈ S) (hk : orderOf (u : ZMod (e k)) = n) :
    orderOf (u : ZMod (∏ i ∈ S, e i)) = n := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((pow_one_iff hp hi u n).2 fun i hiS =>
    orderOf_dvd_iff_pow_eq_one.1 (h i hiS))) ?_
  have := orderOf_dvd_of_pow_eq_one ((pow_one_iff hp hi u _).1 (pow_orderOf_eq_one _) k hkS)
  rwa [hk] at this

end prod

lemma red_mul {q N : ℕ} (hd : q ∣ N) {p u i j : ℕ} (h : (p : ZMod N) ^ i * (u : ZMod N) ^ j = -1) :
    (p : ZMod q) ^ i * (u : ZMod q) ^ j = -1 := by
  have := congrArg (ZMod.castHom hd (ZMod q)) h
  rwa [map_mul, map_pow, map_pow, map_natCast, map_natCast, map_neg, map_one] at this

lemma red_eq {q N : ℕ} (hd : q ∣ N) {p u i j : ℕ} (h : (p : ZMod N) ^ i = (u : ZMod N) ^ j) :
    (p : ZMod q) ^ i = (u : ZMod q) ^ j := by
  have := congrArg (ZMod.castHom hd (ZMod q)) h
  rwa [map_pow, map_pow, map_natCast, map_natCast] at this

lemma neg_loc {q p u i j : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (ho : Odd (orderOf (p : ZMod q)))
    (h : (p : ZMod q) ^ i * (u : ZMod q) ^ j = -1) :
    ¬ orderOf (u : ZMod q) ∣ j * orderOf (p : ZMod q) ∧
      orderOf (u : ZMod q) ∣ 2 * (j * orderOf (p : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le h2.symm⟩
  have ho1 : (p : ZMod q) ^ orderOf (p : ZMod q) = 1 := pow_orderOf_eq_one _
  have h1 : (u : ZMod q) ^ (j * orderOf (p : ZMod q)) = -1 := by
    have g := congrArg (· ^ orderOf (p : ZMod q)) h
    simp only [mul_pow] at g
    rw [← pow_mul, mul_comm i, pow_mul, ho1, one_pow, one_mul, ← pow_mul, ho.neg_one_pow] at g
    exact g
  refine ⟨fun d => ?_, orderOf_dvd_of_pow_eq_one ?_⟩
  · have h3 := orderOf_dvd_iff_pow_eq_one.1 d
    rw [h1] at h3
    exact ZMod.neg_one_ne_one h3
  · rw [mul_comm 2, pow_mul, h1]
    norm_num

lemma neg_comb {n j o o' : ℕ} (c : o.Coprime n) (h1 : ¬ n ∣ j * o) (h2 : n ∣ 2 * (j * o))
    (h3 : Even n → ¬ (n / 2) ∣ j * o') : False := by
  rw [← mul_assoc] at h2
  have d : n ∣ 2 * j := c.symm.dvd_of_dvd_mul_right h2
  rcases Nat.even_or_odd n with ev | od
  · refine h3 ev (dvd_mul_of_dvd_left ?_ _)
    obtain ⟨m, rfl⟩ := ev
    obtain ⟨c', hc⟩ := d
    refine ⟨c', ?_⟩
    have e1 : (m + m) / 2 = m := by omega
    have e2 : 2 * j = 2 * (m * c') := by rw [hc]; ring
    rw [e1]
    omega
  · exact h1 (dvd_mul_of_dvd_left ((Nat.coprime_two_right.2 od).dvd_of_dvd_mul_left d) _)

lemma inter_loc {q p u i j n : ℕ} (c : (orderOf (p : ZMod q)).Coprime n) (hu : orderOf (u : ZMod q) = n)
    (h : (p : ZMod q) ^ i = (u : ZMod q) ^ j) : (p : ZMod q) ^ i = 1 := by
  have pf : (p : ZMod q) ^ orderOf (p : ZMod q) = 1 := pow_orderOf_eq_one _
  have un : (u : ZMod q) ^ n = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one _
  have g1 : orderOf ((p : ZMod q) ^ i) ∣ orderOf (p : ZMod q) :=
    orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pf, one_pow])
  have g2 : orderOf ((p : ZMod q) ^ i) ∣ n :=
    orderOf_dvd_of_pow_eq_one (by rw [h, ← pow_mul, mul_comm, pow_mul, un, one_pow])
  have g3 := Nat.dvd_gcd g1 g2
  rw [c] at g3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 g3)

lemma ord_div {e d : ℕ} (he : e.Prime) (hd : d ∣ e - 1) : ∃ x : ℕ, orderOf (x : ZMod e) = d := by
  have : Fact e.Prime := ⟨he⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod e)ˣ)
  have hc : orderOf g = e - 1 := by rw [hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have e2 := he.two_le
  obtain ⟨c, hc'⟩ := hd
  have c0 : c ≠ 0 := by
    rintro rfl
    omega
  have d0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · omega
    · exact h
  have hcd : c ∣ orderOf g := ⟨d, by rw [hc, hc', mul_comm]⟩
  have o := orderOf_pow_of_dvd c0 hcd
  refine ⟨(((g ^ c : (ZMod e)ˣ) : ZMod e)).val, ?_⟩
  rw [ZMod.natCast_zmod_val, orderOf_units, o, hc, hc']
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero c0)

lemma seq_ex {P : ℕ → Prop} (W : ℕ) (h : ∀ W, ∃ e, W ≤ e ∧ P e) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, W ≤ s i ∧ P (s i) :=
  Nat.exists_strictMono_subsequence (P := fun e => W ≤ e ∧ P e) fun M => by
    obtain ⟨e, h1, h2⟩ := h (max M W + 1)
    exact ⟨e, by omega, by omega, h2⟩

lemma cop_M {n p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) (a0 : 0 < a) :
    Nat.Coprime p (4 * n ^ 2 * (p ^ a - 1)) := by
  refine (hp.coprime_iff_not_dvd).2 fun h => ?_
  rcases (hp.dvd_mul).1 h with h | h
  · rcases (hp.dvd_mul).1 h with h | h
    · have h' : p ∣ 2 ^ 2 := by norm_num; exact h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h'))
    · exact hpn (hp.dvd_of_dvd_pow h)
  · have h1 : p ∣ p ^ a := dvd_pow_self p a0.ne'
    have h2 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
    have h3 : p ∣ p ^ a - (p ^ a - 1) := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self h2] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

end DworkFamily.DeterminantClassAllRanks.ModulusChineseRemainder
end
end
section

open scoped Classical
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.ModulusChineseRemainder

theorem assemble {n p a B : ℕ} (e : ℕ → ℕ) (u : ℕ) (hn : 3 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n)
    (a0 : 0 < a) (hpr : ∀ i ∈ ModulusPrimeIndex n, (e i).Prime) (hgt : ∀ i ∈ ModulusPrimeIndex n, B + n + p + 3 ≤ e i)
    (hinj : ∀ i ∈ ModulusPrimeIndex n, ∀ j ∈ ModulusPrimeIndex n, i ≠ j → e i ≠ e j)
    (hD : ∀ d ∈ n.divisors.erase 1, orderOf (u : ZMod (e d)) = d ∧ Odd (orderOf (p : ZMod (e d))) ∧
      (orderOf (p : ZMod (e d))).Coprime n)
    (h1 : 1 < orderOf (u : ZMod (e 0))) (h2 : orderOf (u : ZMod (e 0)) ∣ n)
    (hK : 2 * n * n.totient * a * (4 * n ^ 2 * (p ^ a - 1)).totient ∣ orderOf (p : ZMod (e 0))) :
    ∃ (N u : ℕ) (e : ℕ → ℕ), N = e 0 * ∏ d ∈ n.divisors.erase 1, e d ∧
    (∀ d ∈ ModulusPrimeIndex n, (e d).Prime ∧ B < e d ∧ e d ≠ p) ∧
    (∀ d ∈ ModulusPrimeIndex n, ∀ d' ∈ ModulusPrimeIndex n, d ≠ d' → e d ≠ e d') ∧
    (∀ d ∈ n.divisors.erase 1, orderOf (u : ZMod (e d)) = d ∧ Odd (orderOf (p : ZMod (e d))) ∧
      (orderOf (p : ZMod (e d))).Coprime n) ∧
    1 < orderOf (u : ZMod (e 0)) ∧ orderOf (u : ZMod (e 0)) ∣ n ∧
    IsDworkParameterAnyRank N n u ∧ ¬ p ∣ N ∧ Squarefree N ∧ Nat.Coprime n N ∧
    (∀ i j : ℕ, (p : ZMod N) ^ i * (u : ZMod N) ^ j ≠ -1) ∧
    (∀ i j : ℕ, (p : ZMod N) ^ i = (u : ZMod N) ^ j → (p : ZMod N) ^ i = 1) ∧
    2 * n * n.totient * a ∣ orderOf (p : ZMod N) ∧
    4 * n ^ 2 * (p ^ a - 1) ∣ p ^ orderOf (p : ZMod N) - 1 := by
  have h0S : 0 ∈ ModulusPrimeIndex n := Finset.mem_insert_self _ _
  have hDS : ∀ d ∈ n.divisors.erase 1, d ∈ ModulusPrimeIndex n := fun d hd => Finset.mem_insert_of_mem hd
  have h0D : 0 ∉ n.divisors.erase 1 := by simp
  have hnD : n ∈ n.divisors.erase 1 := by
    simp only [Finset.mem_erase, Nat.mem_divisors, dvd_refl, true_and]
    omega
  have hN : ∏ i ∈ ModulusPrimeIndex n, e i = e 0 * ∏ d ∈ n.divisors.erase 1, e d := Finset.prod_insert h0D
  have hdvd : ∀ i ∈ ModulusPrimeIndex n, e i ∣ ∏ i ∈ ModulusPrimeIndex n, e i := fun i hi => Finset.dvd_prod_of_mem e hi
  have he2 : ∀ i ∈ ModulusPrimeIndex n, e i ≠ 2 := fun i hi => by
    have := hgt i hi
    omega
  have hcases : ∀ i ∈ ModulusPrimeIndex n, i = 0 ∨ i ∈ n.divisors.erase 1 := fun i hi => Finset.mem_insert.1 hi
  have hord : ∀ i ∈ ModulusPrimeIndex n, orderOf (u : ZMod (e i)) ∣ n := fun i hi => by
    rcases hcases i hi with rfl | hd
    · exact h2
    · rw [(hD i hd).1]
      exact Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
  have hne1 : ∀ i ∈ ModulusPrimeIndex n, (u : ZMod (e i)) ≠ 1 := fun i hi h => by
    rcases hcases i hi with rfl | hd
    · rw [h, orderOf_one] at h1
      omega
    · have g := (hD i hd).1
      rw [h, orderOf_one] at g
      exact (Finset.mem_erase.1 hd).1 g.symm
  have oN := ord_prod hpr hinj hord (hDS n hnD) (hD n hnD).1
  have hM : ∀ i j : ℕ, (p : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) ^ i * (u : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) ^ j ≠ -1 := by
    intro i j h
    have loc : ∀ d ∈ n.divisors.erase 1, ¬ d ∣ j * orderOf (p : ZMod (e d)) ∧
        d ∣ 2 * (j * orderOf (p : ZMod (e d))) := fun d hd => by
      have g := neg_loc (hpr d (hDS d hd)) (he2 d (hDS d hd)) (hD d hd).2.1 (red_mul (hdvd d (hDS d hd)) h)
      rwa [(hD d hd).1] at g
    refine neg_comb (o' := orderOf (p : ZMod (e (n / 2)))) (hD n hnD).2.2 (loc n hnD).1 (loc n hnD).2 fun ev => ?_
    refine (loc (n / 2) ?_).1
    obtain ⟨m, rfl⟩ := ev
    have e1 : (m + m) / 2 = m := by omega
    rw [e1]
    simp only [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨by omega, ⟨2, by ring⟩, by omega⟩
  have hI : ∀ i j : ℕ, (p : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) ^ i = (u : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) ^ j →
      (p : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) ^ i = 1 := by
    intro i j h
    have hl := red_eq (hdvd n (hDS n hnD)) h
    have q := inter_loc (hD n hnD).2.2 (hD n hnD).1 hl
    rw [q] at hl
    have d : orderOf (u : ZMod (e n)) ∣ j := orderOf_dvd_of_pow_eq_one hl.symm
    rw [(hD n hnD).1, ← oN] at d
    rw [h]
    exact orderOf_dvd_iff_pow_eq_one.1 d
  have dK : 2 * n * n.totient * a * (4 * n ^ 2 * (p ^ a - 1)).totient ∣
      orderOf (p : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) :=
    hK.trans (orderOf_dvd_of_pow_eq_one ((pow_one_iff hpr hinj p _).1 (pow_orderOf_eq_one _) 0 h0S))
  have hcp : ∀ i ∈ ModulusPrimeIndex n, ∀ m : ℕ, 0 < m → m < e i → Nat.Coprime m (e i) := fun i hi m m0 hm =>
    (((hpr i hi).coprime_iff_not_dvd).2 fun h => by
      have := Nat.le_of_dvd m0 h
      omega).symm
  have N0 : (∏ i ∈ ModulusPrimeIndex n, e i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (hpr i hi).ne_zero
  refine ⟨∏ i ∈ ModulusPrimeIndex n, e i, u, e, hN, fun d hd => ⟨hpr d hd, ?_, ?_⟩, hinj, hD, h1, h2, ?_, ?_, ?_, ?_, hM, hI,
    (Dvd.intro _ rfl).trans dK, ?_⟩
  · have := hgt d hd
    omega
  · have := hgt d hd
    omega
  · refine ⟨?_, ?_, ⟨by omega, by omega, by omega⟩, hn, oN, unit_sub hpr hne1, ?_⟩
    · exact Nat.coprime_two_left.1 (Nat.Coprime.prod_right fun i hi => hcp i hi 2 (by omega) (by
        have := hgt i hi
        omega))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero N0) (hdvd 0 h0S)
      have := hgt 0 h0S
      omega
    · rintro ⟨j, -, hj⟩
      have := hM 0 j
      rw [pow_zero, one_mul] at this
      exact this hj.symm
  · intro h
    have hc : Nat.Coprime p (∏ i ∈ ModulusPrimeIndex n, e i) := Nat.Coprime.prod_right fun i hi =>
      hcp i hi p hp.pos (by
        have := hgt i hi
        omega)
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd (dvd_refl p) h))
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i hi j hj hij => ?_) fun i hi => (hpr i hi).prime.squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hpr i hi) (hpr j hj)).2 (hinj i hi j hj hij))
  · exact Nat.Coprime.prod_right fun i hi => hcp i hi n (by omega) (by
      have := hgt i hi
      omega)
  · obtain ⟨c, hc⟩ := dK
    have cop := cop_M (n := n) (a := a) hp hp2 hpn a0
    have t := (Nat.ModEq.pow_totient cop).pow (2 * n * n.totient * a * c)
    rw [one_pow, ← pow_mul] at t
    have hh : orderOf (p : ZMod (∏ i ∈ ModulusPrimeIndex n, e i)) =
        Nat.totient (4 * n ^ 2 * (p ^ a - 1)) * (2 * n * n.totient * a * c) := by
      rw [hc]
      ring
    rw [hh]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 t.symm

end DworkFamily.DeterminantClassAllRanks.ModulusChineseRemainder
end
end
section

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
namespace RootOfUnityNthRoot

theorem root_of (K : Type*) [Field K] [IsAlgClosed K] (n B c : ℕ) (hm : ((n * B * c : ℕ) : K) ≠ 0) (x : K)
    (hxB : x ^ B = 1) : ∃ y : K, y ^ (n * B * c) = 1 ∧ y ^ n = x := by
  have : NeZero ((n * B * c : ℕ) : K) := ⟨hm⟩
  have : NeZero (n * B * c) := .of_neZero_natCast K
  have hpos : 0 < B * c := by
    have h0 := NeZero.ne (n * B * c)
    refine Nat.pos_of_ne_zero fun h => h0 ?_
    rw [mul_assoc, h, mul_zero]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (n * B * c)
  have hxm : x ^ (n * B * c) = 1 := by
    rw [show n * B * c = B * (n * c) by ring, pow_mul, hxB, one_pow]
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hxm
  have h1 : ζ ^ (i * (B * c)) = 1 := by
    rw [← mul_assoc, pow_mul, pow_mul, hxB, one_pow]
  have hd : n * (B * c) ∣ i * (B * c) := by
    have := hζ.dvd_of_pow_eq_one _ h1
    rwa [mul_assoc] at this
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hpos hd
  refine ⟨ζ ^ j, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · rw [← pow_mul, mul_comm]

end RootOfUnityNthRoot

theorem subfield_unit_isNthPower_of_dvd : SubfieldUnitIsNthPowerOfDvd := by
  intro n p a f _ x hn ha hx hxa h
  have hp : p.Prime := Fact.out
  have : IsAlgClosed (AutomorphyLiftingStatement.kl p) := ValuationSubring.isAlgClosed_residueField _
  have : CharP (AutomorphyLiftingStatement.kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  by_cases hf : f = 0
  · subst hf
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hn
    exact ⟨y, by simp, hy⟩
  obtain ⟨B, hB⟩ : ∃ B, p ^ a = B + 1 := ⟨p ^ a - 1, by have := hp.pos; have := Nat.pow_pos (n := a) hp.pos; omega⟩
  have hxB : x ^ B = 1 := mul_right_cancel₀ hx (by rw [← pow_succ, ← hB, hxa, one_mul])
  have hq : 1 ≤ p ^ f := Nat.pow_pos hp.pos
  have hcast : ((p ^ f - 1 : ℕ) : AutomorphyLiftingStatement.kl p) = -1 := by
    rw [Nat.cast_sub hq, Nat.cast_pow, CharP.cast_eq_zero (AutomorphyLiftingStatement.kl p) p, zero_pow hf]
    simp
  rw [hB, Nat.add_sub_cancel] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨y, hy1, hy2⟩ := RootOfUnityNthRoot.root_of (AutomorphyLiftingStatement.kl p) n B c
    (by rw [← hc, hcast]; exact neg_ne_zero.2 one_ne_zero) x hxB
  refine ⟨y, ?_, hy2⟩
  rw [← hc] at hy1
  have : p ^ f = (p ^ f - 1) + 1 := by omega
  rw [this, pow_succ, hy1, one_mul]

end DworkFamily.DeterminantClassAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity DworkFamily.Q.GeometricDetClass

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank

theorem memPowersMod_one {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) : MemPowersMod N n u 1 := ⟨0, hpar.np.pos, by simp⟩

theorem om_one_of_mem_Gal_cyc {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) {σ : G} (hσ : σ ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N σ 1 := fun z hz => by
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  rw [ZMod.val_one, pow_one]
  exact fix_root hσ hz

theorem inG0_of_Gm {N n u : ℕ} (hpar : IsDworkParameterAnyRank N n u) {g : GK} (hg : IsOverCyclotomicGalois N g) : ScalesParameterByRootOfUnity N n u g := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  exact ⟨σ, 1, z, ho, memPowersMod_one hpar, om_one_of_mem_Gal_cyc hpar hσ, hz, ht⟩

theorem character_trivial_on_geometric {A : Type} [CommGroup A] {N n : ℕ} {L : GK → A} (hL : IsOpenMultiplicativeFunction N L) (hn : Odd n)
    (hN : Odd N) (hnN : Nat.Coprime n N)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L h = 1)
    (hexp : ∀ g, Geo g → L g ^ n = 1) : ∀ g, Geo g → L g = 1 := by
  have hN0 : 0 < N := hN.pos
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨M, y, hM, hy, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL (nthRootsFinset N (1 : Qb)) (fun a p ha h hh hs =>
    hun a p (fun h1 => ha ((mem_nthRootsFinset hN0 _).2 h1)) h hh hs)
  intro g hg
  by_contra hne
  have hord1 : orderOf (L g) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
  have hl : (orderOf (L g)).minFac.Prime := Nat.minFac_prime hord1
  have hlo : (orderOf (L g)).minFac ∣ orderOf (L g) := Nat.minFac_dvd _
  have hln : (orderOf (L g)).minFac ∣ n := hlo.trans (orderOf_dvd_of_pow_eq_one (hexp g hg))
  have hl2 : (orderOf (L g)).minFac ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hln)
  have hlN : ¬ (orderOf (L g)).minFac ∣ N := fun h => Nat.not_coprime_of_dvd_of_dvd hl.one_lt hln h hnN
  obtain ⟨s, b, hs, hb, hb1⟩ := root_exists (M := M) hl hl2 hN hlN hM
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨h, ho, ht1, -, -⟩ := exists_decomposition_elt_scaling p0 s 1 one_ne_zero (by simp)
  have ht : h tt = tt := by rw [ht1, constant_one₃, one_mul]
  have hh : IsOverCyclotomicGalois N h := ⟨s, hs, ho, 1, one_pow _, ht1⟩
  have hcg := geo_conj hg ho ht
  have hpg := Geo_pow hg b
  have hw : Geo ((g ^ b)⁻¹ * (h * g * h⁻¹)) := Geo_mul (Geo_inv hpg) hcg
  have hL1 : L ((g ^ b)⁻¹ * (h * g * h⁻¹)) = 1 := by
    refine hfix _ hw fun a ha => ?_
    have ha1 : a ^ N = 1 := (mem_nthRootsFinset hN0 _).1 ha
    have hya := hy a ha
    have hy0 : y a ≠ 0 := fun h0 => (root_facts hM hya).1 (h0 ▸ isAlgebraic_zero)
    have hf : h (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, ht]
      show _ - h (kc a) = _
      rw [ho, fix_root hs ha1]
      rfl
    have hgf : g (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, hg.2]
      show _ - g (kc a) = _
      rw [hg.1]
      rfl
    show (g ^ b).symm ((h * g * h⁻¹) (y a)) = y a
    rw [conj_apply hM hg ho hb hya hf hgf hy0, RingEquiv.symm_apply_eq]
  rw [hL.mul _ _ (Gm_inv (Geo_gm hpg)) (Geo_gm hcg), hL.inv (Geo_gm hpg), hL.pow (Geo_gm hg),
    hL.conj hh (Geo_gm hg)] at hL1
  have hxb : L g ^ b = L g ^ 1 := by
    rw [pow_one]
    exact (inv_mul_eq_one.1 hL1)
  exact hb1 ((pow_eq_pow_iff_modEq.1 hxb).of_dvd hlo)

theorem cl_unip {K : Type} [Field K] {n p f : ℕ} [Fact p.Prime] [CharP K p] (hn0 : 0 < n) (hnp : n < p)
    {c : Kˣ} {A : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) (c • A)) (htr : A.val.trace = (n : K))
    (hdet : A.val.det = 1) : cl (p ^ f) A = 1 := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have hnK : (n : K) ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd hn0 ((CharP.cast_eq_zero_iff K p n).1 h0)) (by omega)
  have ht : (c • A).val.trace = (c : K) * n := by
    rw [smul_val, Matrix.trace_smul, htr, smul_eq_mul]
  have hq : ((c • A).val.trace) ^ (p ^ f) = (c • A).val.trace := by
    rw [Matrix.trace, ← iterateFrobenius_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, iterateFrobenius_def]
    exact h i i
  have hnq : (n : K) ^ (p ^ f) = n := by
    rw [← iterateFrobenius_def, map_natCast]
  rw [ht, mul_pow, hnq] at hq
  have hc : (c : K) ^ (p ^ f) = c := mul_right_cancel₀ hnK hq
  rw [cl_eq hn0 h, QuotientGroup.eq_one_iff]
  refine ⟨c, Units.ext (by rw [Units.val_pow_eq_pow_val, hc]), ?_⟩
  rw [dU_smul_eq_pow_mul, show dU A = 1 from Units.ext (by rw [coe_detUnit, hdet]; rfl), mul_one]

section
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)

include Fp in
theorem rhob_one_of_parX (hpar : IsDworkParameterAnyRank N n u) : Fp.rhob 1 = 1 := by
  have := Fp.mul 1 1 (inG0_of_Gm hpar (Gm_one N)) (inG0_of_Gm hpar (Gm_one N))
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

include Fp in
theorem rhob_eq_one_of_geo_of_stabilizes (hpar : IsDworkParameterAnyRank N n u) (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (h : GK) (hh : Geo h)
    (hs : ∀ z, h z ∈ p'.O ↔ z ∈ p'.O) : Fp.rhob h = 1 := by
  have hN0 : 0 < N := by have := hpar.three; omega
  have hG0 := inG0_of_Gm hpar (Geo_gm (N := N) hh)
  have hd : MoretBaillyTheory.DecOn p' h Set.univ (1 : G) := ⟨hs, fun x _ => hh.1 x⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨X, hX⟩ := Fp.spec0 p'
    have hv : Fp.V0 1 1 = 1 := by
      have := Fp.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
      rw [mul_one (1 : G), map_one, mul_one] at this
      exact mul_eq_left.1 this.symm
    rw [hX h 1 1 hG0 hd (by rw [hh.2, constant_one₃, one_mul]), hv, reductionGL_one, mul_one, mul_inv_cancel]
  · obtain ⟨X, hX⟩ := Fp.spec a p' ha0 ha
    have hfd := fd_K0 hN0 n u
    have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have hrep := Fp.rep (K0 N n u ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
      ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
      (inv_ne_zero (pow_ne_zero _ ha0))
      (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
    have h1 : Fp.R (a ^ N)⁻¹ 1 1 = 1 := by
      have := hrep.1 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      exact mul_eq_left.1 this.symm
    have h2 : red (Fp.R (a ^ N)⁻¹ 1) 1 = 1 := by
      show Matrix.GeneralLinearGroup.map _ (Fp.R (a ^ N)⁻¹ 1 1) = 1
      rw [h1, map_one]
    rw [hX h 1 hG0 hd, h2, mul_one, mul_inv_cancel]
end
end DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank

namespace DworkFamily.DeterminantClassAllRanks
open GeometricDetClassAnyRank

theorem geometric_detClass_trivial_any_rank : GeometricDetClassTrivialAnyRank := by
  intro N n u p f' _ jp Jp Fp Xp hpar _ hnN hnp _ _ hPL hrat g hg c hc
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := hpar.np.pos
  have hodd := hpar.odd
  have hpr : ∀ g, ScalesParameterByRootOfUnity N n u g → IsProjectivelyRational (p ^ f') (Xp * Fp.rhob g * Xp⁻¹) := hrat
  let L : GK → (kl p)ˣ ⧸ Pw (kl p) n (p ^ f') := fun g => cl (p ^ f') (Xp * Fp.rhob g * Xp⁻¹)
  have hL : IsOpenMultiplicativeFunction N L := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · have h1 := inG0_of_Gm hpar hg
      have h2 := inG0_of_Gm hpar hh
      show cl _ _ = cl _ _ * cl _ _
      rw [Fp.mul _ _ h1 h2, conj_mul_eq_conj_mul_conj, cl_mul hn0 (hpr _ h1) (hpr _ h2)]
    · obtain ⟨S, hS⟩ := Fp.cont
      refine ⟨S, fun g hg hf => ?_⟩
      show cl _ _ = 1
      rw [hS g 1 (inG0_of_Gm hpar hg) (inG0_of_Gm hpar (Gm_one N)) hf, rhob_one_of_parX Fp hpar, mul_one, mul_inv_cancel,
        cl_one hn0]
  have hine : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 :=
    fun a p' ha h hh hs => by
      show cl _ _ = 1
      rw [rhob_eq_one_of_geo_of_stabilizes Fp hpar a p' ha h hh hs, mul_one, mul_inv_cancel, cl_one hn0]
  have h1 : L g = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · have hun : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ (∅ : Finset Qb) → ∀ h, Geo h →
          (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 := fun a p' _ h hh hs => by
        by_cases ha : a ^ N = 1
        · obtain ⟨c', hc'⟩ := hrat h (inG0_of_Gm hpar (Geo_gm hh))
          obtain ⟨htr, hdet⟩ := hPL he a p' h ha ⟨hs, fun x _ => hh.1 x⟩ hh.2
          refine cl_unip hn0 hnp hc' ?_ ?_
          · rw [Units.val_mul, Units.val_mul]
            rw [← htr]
            exact Matrix.trace_units_conj Xp _
          · rw [Units.val_mul, Units.val_mul, ← hdet]
            exact Matrix.det_units_conj Xp _
        · exact hine a p' ha h hh hs
      obtain ⟨M, y, -, -, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL ∅ hun
      exact hfix g hg (by simp)
    · exact character_trivial_on_geometric hL ho hodd hnN hine
        (fun g hg => cl_pow hn0 (hpr _ (inG0_of_Gm hpar (Geo_gm hg)))) g hg
  exact cl_triv hn0 hc h1
end DworkFamily.DeterminantClassAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity DworkFamily.Q.GeometricDetClass

noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase.UnipotentDetClass

theorem class_eq_one_of_trace_eq_of_det_eq_one {K : Type} [Field K] {n p f : ℕ} [Fact p.Prime] [CharP K p] (hn0 : 0 < n) (hnp : ¬ p ∣ n)
    {c : Kˣ} {A : GL (Fin n) K} (h : DworkFamily.M.HasFrobeniusFixedEntries (p ^ f) (c • A)) (htr : A.val.trace = (n : K))
    (hdet : A.val.det = 1) : cl (p ^ f) A = 1 := by
  have : ExpChar K p := ExpChar.prime Fact.out
  have hnK : (n : K) ≠ 0 := fun h0 => hnp ((CharP.cast_eq_zero_iff K p n).1 h0)
  have ht : (c • A).val.trace = (c : K) * n := by
    rw [smul_val, Matrix.trace_smul, htr, smul_eq_mul]
  have hq : ((c • A).val.trace) ^ (p ^ f) = (c • A).val.trace := by
    rw [Matrix.trace, ← iterateFrobenius_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, iterateFrobenius_def]
    exact h i i
  have hnq : (n : K) ^ (p ^ f) = n := by
    rw [← iterateFrobenius_def, map_natCast]
  rw [ht, mul_pow, hnq] at hq
  have hc : (c : K) ^ (p ^ f) = c := mul_right_cancel₀ hnK hq
  rw [cl_eq hn0 h, QuotientGroup.eq_one_iff]
  refine ⟨c, Units.ext (by rw [Units.val_pow_eq_pow_val, hc]), ?_⟩
  rw [dU_smul_eq_pow_mul, show dU A = 1 from Units.ext (by rw [coe_detUnit, hdet]; rfl), mul_one]

end DworkFamily.FontaineMazurCoprimeCase.UnipotentDetClass

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.DeterminantClassAllRanks DworkFamily.DeterminantClassAllRanks.GeometricDetClassAnyRank UnipotentDetClass

def GeometricDetClassTrivialCoprime : Prop := ∀ (N n u p f' : ℕ) [Fact p.Prime] (jp : Qb →+* Ql p) (Jp : Jac p jp) (Fp : Fam N n u p jp Jp)
  (Xp : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → ¬ p ∣ n → 0 < f' → p ^ f' ≡ 1 [MOD N] →
  (Even n → LocalMonodromyUnipotentDetTrace N n p Fp.rhob) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) →
  ∀ g, Geo g → ∀ c : (kl p)ˣ, M.HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹)) →
    ∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det

theorem geometric_detClass_trivial_coprime : GeometricDetClassTrivialCoprime := by
  intro N n u p f' _ jp Jp Fp Xp hpar _ hnN hnp _ _ hPL hrat g hg c hc
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := hpar.np.pos
  have hodd := hpar.odd
  have hpr : ∀ g, ScalesParameterByRootOfUnity N n u g → IsProjectivelyRational (p ^ f') (Xp * Fp.rhob g * Xp⁻¹) := hrat
  let L : GK → (kl p)ˣ ⧸ Pw (kl p) n (p ^ f') := fun g => cl (p ^ f') (Xp * Fp.rhob g * Xp⁻¹)
  have hL : IsOpenMultiplicativeFunction N L := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · have h1 := inG0_of_Gm hpar hg
      have h2 := inG0_of_Gm hpar hh
      show cl _ _ = cl _ _ * cl _ _
      rw [Fp.mul _ _ h1 h2, conj_mul_eq_conj_mul_conj, cl_mul hn0 (hpr _ h1) (hpr _ h2)]
    · obtain ⟨S, hS⟩ := Fp.cont
      refine ⟨S, fun g hg hf => ?_⟩
      show cl _ _ = 1
      rw [hS g 1 (inG0_of_Gm hpar hg) (inG0_of_Gm hpar (Gm_one N)) hf, rhob_one_of_parX Fp hpar, mul_one, mul_inv_cancel,
        cl_one hn0]
  have hine : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 :=
    fun a p' ha h hh hs => by
      show cl _ _ = 1
      rw [rhob_eq_one_of_geo_of_stabilizes Fp hpar a p' ha h hh hs, mul_one, mul_inv_cancel, cl_one hn0]
  have h1 : L g = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · have hun : ∀ (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ (∅ : Finset Qb) → ∀ h, Geo h →
          (∀ z, h z ∈ p'.O ↔ z ∈ p'.O) → L h = 1 := fun a p' _ h hh hs => by
        by_cases ha : a ^ N = 1
        · obtain ⟨c', hc'⟩ := hrat h (inG0_of_Gm hpar (Geo_gm hh))
          obtain ⟨htr, hdet⟩ := hPL he a p' h ha ⟨hs, fun x _ => hh.1 x⟩ hh.2
          refine class_eq_one_of_trace_eq_of_det_eq_one hn0 hnp hc' ?_ ?_
          · rw [Units.val_mul, Units.val_mul]
            rw [← htr]
            exact Matrix.trace_units_conj Xp _
          · rw [Units.val_mul, Units.val_mul, ← hdet]
            exact Matrix.det_units_conj Xp _
        · exact hine a p' ha h hh hs
      obtain ⟨M, y, -, -, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL ∅ hun
      exact hfix g hg (by simp)
    · exact character_trivial_on_geometric hL ho hodd hnN hine
        (fun g hg => cl_pow hn0 (hpr _ (inG0_of_Gm hpar (Geo_gm hg)))) g hg
  exact cl_triv hn0 hc h1
end DworkFamily.FontaineMazurCoprimeCase

end
end

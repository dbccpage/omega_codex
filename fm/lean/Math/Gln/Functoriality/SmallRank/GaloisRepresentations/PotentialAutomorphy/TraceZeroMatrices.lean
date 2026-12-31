import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SubfieldMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DworkMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistedMonodromy
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.KrasnerCrystalline
section
open scoped Matrix Classical
open Matrix
noncomputable section
namespace TotallyRealModularity.D.d
open TotallyRealModularity.D.c
variable {k : Type} [Field k] {K : Subfield k}
theorem exists_sq_add_mul_sq_eq [Finite K] (h2 : (2 : k) ≠ 0) {d e : k} (hd : d ∈ K) (d0 : d ≠ 0) (he : e ∈ K) :
    ∃ x ∈ K, ∃ y ∈ K, x * x + d * (y * y) = e := by
  have := Fintype.ofFinite K
  have ch : ringChar K ≠ 2 := fun c => h2 (by
    have : ((2 : ℕ) : K) = 0 := c ▸ ringChar.Nat.cast_ringChar
    have := congrArg K.subtype this
    rw [map_natCast, map_zero] at this
    exact_mod_cast this)
  let D : K := ⟨d, hd⟩
  let E : K := ⟨e, he⟩
  have D0 : D ≠ 0 := fun z => d0 (congrArg Subtype.val z)
  obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.X ^ 2 - Polynomial.C E) (g := Polynomial.C D * Polynomial.X ^ 2)
    (Polynomial.degree_X_pow_sub_C (by norm_num) E) (by simp [Polynomial.degree_C_mul D0])
    (FiniteField.odd_card_of_char_ne_two ch)
  refine ⟨a, a.2, b, b.2, ?_⟩
  have h' := congrArg Subtype.val h
  simp [D, E] at h'
  linear_combination h'
def cp (d : k) (d0 : d ≠ 0) : M2 k := mk 0 (-d) 1 0 (by simpa using d0)
theorem cmp [Finite K] (h2 : (2 : k) ≠ 0) {A : M2 k} (hA : A ∈ GLTwoOverSubfield K) (t : A.val.trace = 0) {d : k}
    (hd : A.val.det = d) (d0 : d ≠ 0) : ∃ P ∈ SLTwoOverSubfield K, A * P = P * cp d d0 := by
  rw [trace_fin_two] at t
  rw [det_fin_two] at hd
  have e : A.val 1 1 = -A.val 0 0 := by linear_combination t
  have mem : d ∈ K := by
    rw [← hd, ← det_fin_two]
    exact det_mem hA
  have key : ∀ x y : k, x ∈ K → y ∈ K → x * (A.val 1 0 * x + A.val 1 1 * y) - (A.val 0 0 * x + A.val 0 1 * y) * y ≠ 0 →
      ∃ P ∈ SLTwoOverSubfield K, A * P = P * cp d d0 := by
    intro x y hx hy h
    have m1 := add_mem (mul_mem (hA 0 0) hx) (mul_mem (hA 0 1) hy)
    have m2 := add_mem (mul_mem (hA 1 0) hx) (mul_mem (hA 1 1) hy)
    set D := x * (A.val 1 0 * x + A.val 1 1 * y) - (A.val 0 0 * x + A.val 0 1 * y) * y with hD
    have mD : D ∈ K := sub_mem (mul_mem hx m2) (mul_mem m1 hy)
    obtain ⟨u, mu, v, mv, n⟩ := exists_sq_add_mul_sq_eq h2 mem d0 (inv_mem mD)
    have n0 : u * u - (-d * v) * v ≠ 0 := by
      intro z
      exact inv_ne_zero h (by rw [← n]; linear_combination z)
    refine ⟨mk x _ y _ h * mk u (-d * v) v u n0,
      ⟨mul_mem (ent hx m1 hy m2) (ent mu (mul_mem (neg_mem mem) mv) mv mu), ?_⟩, ?_⟩
    · rw [Units.val_mul, det_mul, mk_val, mk_val, det_fin_two_of, det_fin_two_of]
      rw [show u * u - -d * v * v = D⁻¹ by rw [← n]; ring]
      exact mul_inv_cancel₀ h
    · have e1 : A * mk x _ y _ h = mk x _ y _ h * cp d d0 := by
        refine Units.ext (Matrix.ext fun i j => ?_)
        fin_cases i <;> fin_cases j <;> simp [cp, mk_val, Matrix.mul_apply, Fin.sum_univ_two, e]
        · rw [← hd, e]; ring
        · rw [← hd, e]; ring
      have e2 : cp d d0 * mk u (-d * v) v u n0 = mk u (-d * v) v u n0 * cp d d0 :=
        Units.ext (by simp [cp, mk_val]; ring_nf; simp)
      rw [← mul_assoc, e1, mul_assoc, e2, mul_assoc]
  by_cases c1 : A.val 1 0 = 0
  · by_cases c2 : A.val 0 1 = 0
    · refine key 1 1 (one_mem _) (one_mem _) fun z => ?_
      rw [c1, c2, e] at z
      have a0 : A.val 0 0 = 0 := (mul_eq_zero.1 (show 2 * A.val 0 0 = 0 by linear_combination -z)).resolve_left h2
      exact d0 (by rw [← hd, a0, c1]; simp)
    · exact key 0 1 (zero_mem _) (one_mem _) (by simpa using c2)
  · exact key 1 0 (one_mem _) (zero_mem _) (by simpa using c1)
theorem exists_specialLinear_conj_of_trace_eq_zero [Finite K] (h2 : (2 : k) ≠ 0) {A B : M2 k} (hA : A ∈ GLTwoOverSubfield K) (hB : B ∈ GLTwoOverSubfield K) (t : A.val.trace = 0)
    (t' : B.val.trace = 0) (d : A.val.det = B.val.det) : ∃ x ∈ SLTwoOverSubfield K, A * x * B⁻¹ = x := by
  obtain ⟨P, hP, e⟩ := cmp h2 hA t d (det_ne B)
  obtain ⟨Q, hQ, e'⟩ := cmp h2 hB t' rfl (det_ne B)
  generalize cp B.val.det (det_ne B) = C at e e'
  refine ⟨P * Q⁻¹, mul_mem hP (inv_mem hQ), ?_⟩
  rw [← mul_assoc, e, eq_mul_inv_of_mul_eq e']
  group
end TotallyRealModularity.D.d
end
end
section
namespace TotallyRealModularity.D.d
open TotallyRealModularity.D.n
theorem big {p a N x : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (a0 : 0 < a) (hx : x = p ^ a) (x37 : 37 ≤ x)
    (dv : N ∣ x ^ 2 + x + 1) (le : x ^ 2 + x + 1 ≤ 3 * N) : RankTwoDworkParameters N ∧ ¬ p ∣ N ∧ Ord N p (3 * a) := by
  have hpo : Odd p := hp.odd_of_ne_two p2
  have hxo : Odd x := hx ▸ hpo.pow
  have h7 : 7 ≤ N := by nlinarith
  have hNo : Odd N := Odd.of_dvd_nat (Even.add_one (hxo.pow.add_odd hxo)) dv
  have hpN : ¬ p ∣ N := by
    intro h
    have h1 : p ∣ x := hx ▸ dvd_pow_self p a0.ne'
    have h3 : p ∣ x ^ 2 + x := (dvd_pow h1 two_ne_zero).add h1
    have := (Nat.dvd_add_right h3).1 (h.trans dv)
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have size : ∀ m, 2 * m ≤ 3 * a → ¬ N ≤ 2 * p ^ m := fun m hm h => by
    have h1 : (p ^ m) ^ 2 ≤ x ^ 3 := by
      rw [hx, ← pow_mul, ← pow_mul, mul_comm m, mul_comm a]
      exact Nat.pow_le_pow_right hp.pos hm
    have h2 : N ^ 2 ≤ 4 * x ^ 3 := by nlinarith [Nat.pow_le_pow_left h 2]
    have h3 : (x ^ 2) ^ 2 ≤ (3 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : 0 < x ^ 3 := by positivity
    have h5 : x ^ 4 = x * x ^ 3 := by ring
    nlinarith
  have hpow : ∀ i, (p : ZMod N) ^ i = ((p ^ i : ℕ) : ZMod N) := fun i => by push_cast; rfl
  have hone : (p : ZMod N) ^ (3 * a) = 1 := by
    have h1 : (x : ZMod N) ^ 2 + x + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) N).2 dv
      exact_mod_cast this
    have h3 : (p : ZMod N) ^ (3 * a) = (x : ZMod N) ^ 3 := by
      rw [hx, mul_comm, pow_mul]
      push_cast
      rfl
    rw [h3]
    linear_combination ((x : ZMod N) - 1) * h1
  have hf : 0 < 3 * a := by omega
  have hord : orderOf (p : ZMod N) = 3 * a := by
    have hd := orderOf_dvd_of_pow_eq_one hone
    have ho : 0 < orderOf (p : ZMod N) := Nat.pos_of_dvd_of_pos hd hf
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · refine absurd ?_ (size (orderOf (p : ZMod N)) (by nlinarith))
      have h1 : 1 < p ^ orderOf (p : ZMod N) := Nat.one_lt_pow ho.ne' hp.one_lt
      have h3 : ((p ^ orderOf (p : ZMod N) - 1 : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_sub h1.le, ← hpow, pow_orderOf_eq_one]
        simp
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
      omega
  refine ⟨dworkParameters_two_of_odd hNo h7, hpN, hord, hf, fun i e => ?_⟩
  have e1 : (p : ZMod N) ^ (i % (3 * a)) = -1 := by
    rw [← e, ← hord]
    exact pow_mod_orderOf _ _
  obtain ⟨m, hm⟩ : ∃ m, m = i % (3 * a) := ⟨_, rfl⟩
  rw [← hm] at e1
  have hm3 : m < 3 * a := hm ▸ Nat.mod_lt _ hf
  have e2 : (p : ZMod N) ^ (2 * m) = 1 := by
    rw [mul_comm, pow_mul, e1]
    simp
  have hd := orderOf_dvd_of_pow_eq_one e2
  rw [hord] at hd
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra hcc
    have : 3 * a * 2 ≤ 3 * a * c := Nat.mul_le_mul_left _ (by omega)
    omega
  have hm2 : 2 * m ≤ 3 * a := by
    interval_cases c <;> omega
  refine absurd ?_ (size m hm2)
  have h3 : ((p ^ m + 1 : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_add, ← hpow, e1]
    simp
  have h4 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  have h5 : 0 < p ^ m := pow_pos hp.pos m
  omega
theorem exp_of {p L : ℕ} (hp : p.Prime) (L0 : L ≠ 0) :
    ∃ e, 0 < e ∧ ∀ d, d ∣ L → d.Coprime p → p ^ e ≡ 1 [MOD d] := by
  have co := Nat.coprime_ordCompl hp L0
  refine ⟨Nat.totient (L / p ^ L.factorization p), Nat.totient_pos.2 (Nat.ordCompl_pos p L0), fun d hd c => ?_⟩
  have h1 : d ∣ L / p ^ L.factorization p := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self L p] at hd
    exact (c.pow_right _).dvd_of_dvd_mul_left hd
  exact (Nat.ModEq.pow_totient co.symm.symm).of_dvd h1
theorem three_of {x r : ℕ} (h : x ≡ 1 [MOD r]) (d : r ∣ x ^ 2 + x + 1) : r ∣ 3 := by
  have : x ^ 2 + x + 1 ≡ 3 [MOD r] := ((h.pow 2).add h).add_right 1
  exact (Nat.modEq_zero_iff_dvd.1 (this.symm.trans (Nat.modEq_zero_iff_dvd.2 d)))
theorem existsCoprimeModulusOfOrder_aux : ExistsCoprimeModulusOfOrder := by
  intro p a M hp p2 a0 M0
  obtain ⟨e, e0, he⟩ := exp_of (L := 9 * M) hp (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = 37 * (a * e) := ⟨_, rfl⟩
  have ae : 0 < a * e := Nat.mul_pos a0 e0
  have b37 : 37 ≤ b := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = p ^ b := ⟨_, rfl⟩
  have x37 : 37 ≤ x := by
    have := Nat.lt_pow_self hp.one_lt (n := b)
    omega
  have hmod : ∀ d, d ∣ 9 * M → d.Coprime p → x ≡ 1 [MOD d] := fun d hd c => by
    have := (he d hd c).pow (37 * a)
    rwa [← pow_mul, one_pow, show e * (37 * a) = b by rw [hb]; ring, ← hx] at this
  obtain ⟨n, hn⟩ : ∃ n, n = x ^ 2 + x + 1 := ⟨_, rfl⟩
  have hpn : ¬ p ∣ n := by
    intro h
    have h1 : p ∣ x := hx ▸ dvd_pow_self p (by omega)
    have h3 : p ∣ x ^ 2 + x := (dvd_pow h1 two_ne_zero).add h1
    rw [hn] at h
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h3).1 h))
  have com : ∀ r, r.Prime → r ∣ n → r ∣ M → r = 3 := fun r hr d m => by
    have c : r.Coprime p := (Nat.coprime_primes hr hp).2 fun e => hpn (e ▸ d)
    have := three_of (hmod r (m.mul_left 9) c) (hn ▸ d)
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 this
  obtain ⟨N, dN, lN, cN⟩ : ∃ N, N ∣ n ∧ n ≤ 3 * N ∧ N.Coprime M := by
    by_cases h3 : 3 ∣ n
    · obtain ⟨N, hN⟩ := h3
      refine ⟨N, Dvd.intro_left 3 hN.symm, hN.le, Nat.coprime_of_dvd fun r hr d m => ?_⟩
      obtain rfl := com r hr (d.trans (Dvd.intro_left 3 hN.symm)) m
      have d9 : 9 ∣ n := hN ▸ Nat.mul_dvd_mul_left 3 d
      have c9 : Nat.Coprime 9 p := by
        have : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 fun e => hpn (e ▸ ⟨N, hN⟩)
        exact Nat.Coprime.pow_left 2 this
      have := three_of (hmod 9 (Nat.dvd_mul_right 9 M) c9) (hn ▸ d9)
      omega
    · exact ⟨n, dvd_rfl, by omega, Nat.coprime_of_dvd fun r hr d m => h3 (com r hr d m ▸ d)⟩
  obtain ⟨h1, h2, h3⟩ := big hp p2 (by omega) hx x37 (hn ▸ dN) (hn ▸ lN)
  exact ⟨N, 3 * b, h1, h2, cN, ⟨3 * 37 * e, by rw [hb]; ring⟩, h3⟩
end TotallyRealModularity.D.d
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over kc tt Kb rd)
open DworkFamily.M (HasFrobeniusFixedEntries om rs)
open DworkFamily.R (Sg FunctionFieldGaloisGroup MemPlaceDecompositionGroup)
noncomputable section
namespace TotallyRealModularity.D.d
open TotallyRealModularity.D.c
variable {l : ℕ} [Fact l.Prime] {F : Fld}
theorem main₂ (mb : MoretBaillyTheory.MoretBaillyTotallyReal) {p N : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (N0 : N ≠ 0) (tF : TR F) (S : Sg F)
    {K : Subfield (kl p)} {K' : Subfield (kl l)} [Finite K] [Finite K'] (lt : Nat.card K ^ 2 < l)
    {V : Qb → Rep 2 (kl p)} {V' : Qb → Rep 2 (kl l)} {A A'} (s : Side S N K V A) (s' : Side S N K' V' A')
    {T : Rep 2 (kl p)} (t : c.IsRationalInverseCyclotomicDetRep F K T) (h0 : IsHom (Gal F) (V 0)) (h0' : IsHom (Gal F) (V' 0)) (sm : Sm (Gal F) (V' 0))
    (R : Finset (Ideal Zb)) (hR : ∀ P ∈ R, P.IsMaximal ∧ ∃ c ∈ Gal F, (c = 1 ∨ ((T c).val.trace = 0 ∧ (V 0 c).val.trace = 0)) ∧
      ∀ σ ∈ loc F P, ∃ n : ℕ, T σ = T c ^ n ∧ V 0 σ = V 0 c ^ n) :
    ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') T (V a) ∧
      Iso (Gal F') (V' 0) (V' a) ∧
      ∀ P ∈ R, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∀ O, IsValuationRingOf O (g • P) → O.valuation a < 1 := by
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 (algebraMap F Qb 0)
  have z0 : algebraMap F Qb 0 = 0 := map_zero _
  have n0 : algebraMap F Qb 0 ^ N ≠ 1 := by simp [N0]
  have lift : ∀ σ ∈ Gal F, ∃ h, MemPlaceDecompositionGroup p0 h ∧ S.σ h = σ := fun σ hσ => S.lift _ p0 σ hσ (by simp)
  obtain ⟨X, hX⟩ := s.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  obtain ⟨X', hX'⟩ := s'.spc _ p0 F n0 tF.1 le_rfl (0 : F).2
  have hA : ∀ h, MemPlaceDecompositionGroup p0 h → A h = X * V 0 (S.σ h) * X⁻¹ := fun h hs => by rw [hX h hs (S.mem h), z0]
  have hA' : ∀ h, MemPlaceDecompositionGroup p0 h → A' h = X' * V' 0 (S.σ h) * X'⁻¹ := fun h hs => by rw [hX' h hs (S.mem h), z0]
  have t' : c.IsRationalInverseCyclotomicDetRep F K' fun g => X' * V' 0 g * X'⁻¹ := by
    refine ⟨hom_conj h0' _, levelCoprimality_conj sm _, fun g hg => ?_, fun g hg => ?_⟩ <;> obtain ⟨h, hs, rfl⟩ := lift g hg
    exacts [hA' h hs ▸ s'.rat h, hA' h hs ▸ s'.det h]
  obtain ⟨φ, hφ⟩ := ex_act A (tg S t.hom) s.rat (fun h => t.rat _ (S.mem h)) (det_eq s t)
    A' (tg S t'.hom) s'.rat (fun h => t'.rat _ (S.mem h)) (det_eq s' t')
  have triv : ∀ h, A h = 1 → A' h = 1 → tg S t.hom h = 1 → tg S t'.hom h = 1 → φ h = 1 := fun h a b c d =>
    Equiv.ext fun x => (hφ h x x).2 (by simp [a, b, c, d])
  have g1 : ∀ h, S.σ h = 1 → tg S t.hom h = 1 ∧ tg S t'.hom h = 1 := fun h e =>
    ⟨(congrArg T e).trans (AutomorphyLiftingStatement.IsHom.one t.hom), (congrArg (fun g => X' * V' 0 g * X'⁻¹) e).trans (AutomorphyLiftingStatement.IsHom.one t'.hom)⟩
  have two : (2 : kl p) ≠ 0 := fun e => p2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    ((CharP.cast_eq_zero_iff (kl p) p 2).1 (by exact_mod_cast e)))
  have ref : ∀ c, (c = 1 ∨ IsComplexConjugation₄ c ∨ (c ∈ Gal F ∧ (T c).val.trace = 0 ∧ (V 0 c).val.trace = 0)) → ∀ Hs : Set G,
      (∀ σ ∈ Hs, ∃ n : ℕ, T σ = T c ^ n ∧ V 0 σ = V 0 c ^ n) →
      ∃ x : SLTwoOverSubfield K × SLTwoOverSubfield K', MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) Hs 0 p0 x := by
    intro c hc Hs hH
    obtain ⟨x, hx, ex⟩ : ∃ x ∈ SLTwoOverSubfield K, X * V 0 c * X⁻¹ * x * (T c)⁻¹ = x := by
      rcases hc with rfl | hc | ⟨cF, t1, t2⟩
      · exact ⟨1, one_mem _, by simp [AutomorphyLiftingStatement.IsHom.one t.hom, AutomorphyLiftingStatement.IsHom.one h0]⟩
      · have cF := EllipticTateModule.ComplexConjugationCMFields.complexConjugation_mem_gal_of_totallyReal tF hc
        have cc := MoretBaillyTheory.WeierstrassNormalFormTorsion.cc_sq hc
        obtain ⟨h, hs, rfl⟩ := lift c cF
        have d := t.det _ cF
        have d' := s.det h
        rw [coe_wc_eq_neg_one_of_Cc hc] at d d'
        refine hA h hs ▸ inv_conj two (s.rat h) (t.rat _ cF) ?_ ?_ (by linear_combination -d')
          (by linear_combination -d)
        · rw [hA h hs, ← hom_conj h0 X _ cF _ cF, cc]
          exact AutomorphyLiftingStatement.IsHom.one (hom_conj h0 X)
        · rw [← t.hom _ cF _ cF, cc, AutomorphyLiftingStatement.IsHom.one t.hom]
      · obtain ⟨h, hs, rfl⟩ := lift c cF
        refine hA h hs ▸ exists_specialLinear_conj_of_trace_eq_zero two (s.rat h) (t.rat _ cF) ?_ t1 (det_eq s t h)
        rw [hA h hs, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, t2]
    have sb : SemiconjBy x (T c) (X * V 0 c * X⁻¹) := (mul_inv_eq_iff_eq_mul.1 ex).symm
    refine ⟨(⟨x, hx⟩, 1), fun h d => ?_, fun σ hσ h d => (hφ _ _ _).2 ⟨?_, ?_⟩, by simp [N0]⟩
    · have e : S.σ h = 1 := AlgEquiv.ext (sigma_eq_of_decOn S d)
      refine triv h ?_ ?_ (g1 h e).1 (g1 h e).2
      · simp [hA h d.1, e, AutomorphyLiftingStatement.IsHom.one h0]
      · simp [hA' h d.1, e, AutomorphyLiftingStatement.IsHom.one h0']
    · have e : S.σ h = σ := AlgEquiv.ext (sigma_eq_of_decOn S d)
      show A h * x * (T (S.σ h))⁻¹ = x
      obtain ⟨n, a, b⟩ := hH σ hσ
      rw [hA h d.1, e, a, b, ← conj_pow, mul_inv_eq_iff_eq_mul]
      exact (sb.pow_right n).eq.symm
    · show A' h * 1 * (X' * V' 0 (S.σ h) * X'⁻¹)⁻¹ = 1
      rw [← hA' h d.1, mul_one, mul_inv_cancel]
  obtain ⟨R', sub, dis, cov⟩ := MoretBaillyTheory.WeierstrassNormalFormTorsion.reps F R
  have ex : ∀ P : Ideal Zb, ∃ x : SLTwoOverSubfield K × SLTwoOverSubfield K', P ∈ R' → MoretBaillyTheory.ReferencePoint φ (Polynomial.X ^ N - 1 : F[X]) (loc F P) 0 p0 x := fun P => by
    by_cases hP : P ∈ R'
    · obtain ⟨-, c, cF, hc, h⟩ := hR P (sub hP)
      exact (ref c (hc.elim .inl fun e => .inr (.inr ⟨cF, e⟩)) _ h).imp fun _ a _ => a
    · exact ⟨1, fun a => (hP a).elim⟩
  choose x₀ hx₀ using ex
  obtain ⟨F', a, pl, x, gal, tr, aF, ne, fix, lo⟩ := mb F tF R' (fun P hP => (hR P (sub hP)).1) dis _ _ φ (Polynomial.X ^ N - 1)
    (by
      obtain ⟨T₁, h₁⟩ := s.opn
      obtain ⟨T₂, h₂⟩ := s'.opn
      obtain ⟨M₃, f₃, e₃⟩ := t.sm
      obtain ⟨M₄, f₄, e₄⟩ := t'.sm
      obtain ⟨T₃, h₃⟩ := exists_finset_fixing_imp_mem_Gal S M₃ f₃
      obtain ⟨T₄, h₄⟩ := exists_finset_fixing_imp_mem_Gal S M₄ f₄
      exact ⟨T₁ ∪ T₂ ∪ T₃ ∪ T₄, fun h hz => triv h (h₁ h fun z m => hz z (by simp [m])) (h₂ h fun z m => hz z (by simp [m]))
        (e₃ _ (S.mem h) (h₃ h fun z m => hz z (by simp [m]))) (e₄ _ (S.mem h) (h₄ h fun z m => hz z (by simp [m])))⟩)
    (fun x y => by
      obtain ⟨h, hk, e, e'⟩ := goursat_SLTwoOverSubfield Fact.out (CharP.cast_eq_zero (kl l) l) lt S.σ.ker A A' (fun g _ => s.rat g)
        (fun g hg => ⟨s'.rat g, by simpa [show S.σ g = 1 from hg] using s'.det g⟩) s.sur s'.sur
        _ (mul_mem y.1.2 (inv_mem x.1.2)) _ (mul_mem y.2.2 (inv_mem x.2.2))
      exact ⟨h, (S.geo h).2 hk, (hφ _ _ _).2 (by simp [e, e', g1 h hk])⟩)
    (fun _ => 0) (fun _ => 1) (fun _ => p0) x₀ (fun P hP => ⟨one_ne_zero, hx₀ P hP⟩)
    (fun c hc => ⟨0, p0, ref c (.inr (.inl hc)) {c} fun σ e => ⟨1, by rw [show σ = c from e, pow_one, pow_one]; exact ⟨rfl, rfl⟩⟩⟩)
  have aN : a ^ N ≠ 1 := fun e => ne (by simp [e])
  have fx : ∀ h, MemPlaceDecompositionGroup pl h → S.σ h ∈ Gal F' → φ h • x = x := fun h hs hg =>
    fix h ⟨hs, fun c hc => (S.act h c).trans (congrArg kc (mem_Gal.1 hg c hc))⟩
  refine ⟨F', a, gal, tr, aF, aN, iso_of s pl aN tr.1 gal.1 aF x.1 fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).1, ?_,
    fun P hP g hg => ?_⟩
  · obtain ⟨Y, hY⟩ := iso_of (T := fun g => X' * V' 0 g * X'⁻¹) s' pl aN tr.1 gal.1 aF x.2
      fun h hs hg => ((hφ _ _ _).1 (fx h hs hg)).2
    exact ⟨Y * X', fun g hg => by rw [hY g hg]; group⟩
  · obtain ⟨g', hg', P', hP', rfl⟩ := cov P hP
    have m := mul_mem hg hg'
    rw [← mul_smul]
    refine ⟨((lo P' hP').1 _ m).1, fun O hO => ?_⟩
    have c := MoretBaillyTheory.AbsoluteGaloisTransfer.centre_comap_smul hO (g * g')⁻¹
    rw [inv_smul_smul] at c
    have := ((lo P' hP').1 _ (inv_mem m)).2 _ c
    rw [ZeroMemClass.coe_zero, sub_zero, OneMemClass.coe_one, map_one, MoretBaillyTheory.AbsoluteGaloisTransfer.cm_lt] at this
    have e : MoretBaillyTheory.AbsoluteGaloisTransfer.ti (g * g')⁻¹ ((g * g')⁻¹ a) = a := by
      show ((g * g')⁻¹⁻¹ * (g * g')⁻¹) a = a
      rw [inv_mul_cancel, AlgEquiv.one_apply]
    rwa [e] at this
end TotallyRealModularity.D.d
namespace TotallyRealModularity.D
theorem existsCoprimeModulusOfOrder_holds : ExistsCoprimeModulusOfOrder := d.existsCoprimeModulusOfOrder_aux
open TotallyRealModularity.D.c TotallyRealModularity.D.d in
theorem curveTracelessFrobenius_implication : CurveTracelessFrobeniusImplication := by
  intro mb dv N p q l _ _ jp jl Jp Jl Fp Fl Yp Yl F ρb Z S hN p2 pN lN ⟨f, f0, hq⟩ lt mp ml tF hK fz hρ hS
  subst hq
  obtain ⟨Sσ⟩ := DworkFamily.R.sig F
  have N0 : N ≠ 0 := by have := hN.2; omega
  have n0 : (0 : Qb) ^ N ≠ 1 := by simp [N0]
  have l2 : l ≠ 2 := by
    have := Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt
    nlinarith
  obtain ⟨A, s⟩ := side Sσ Fp hN hK mp
  obtain ⟨A', s'⟩ := side Sσ Fl hN hK (f := 1) (by rwa [pow_one])
  obtain ⟨fp, cd⟩ := finite_Fq_and_card_le_pow (k := kl p) (p := p) f0
  have fl := (finite_Fq_and_card_le_pow (k := kl l) (p := l) one_pos).1
  have rp := (dv N p _ jp Jp Fp Yp F 0 hN p2 mp tF hK (zero_mem _) n0 pN).1
  have rl := (dv N l _ jl Jl Fl Yl F 0 hN l2 ml tF hK (zero_mem _) n0 lN).1
  have t : c.IsRationalInverseCyclotomicDetRep F (IterateFrobeniusFixedField (kl p) p f) fun g => Z⁻¹ * ρb g * Z⁻¹⁻¹ := by
    refine ⟨hom_conj fz.1 _, levelCoprimality_conj (fz.2.imp fun _ h => ⟨h.1, fun g a b => h.2 g ⟨a, b⟩⟩) _, fun g hg => ?_,
      fun g hg => ?_⟩
    · exact (hρ g hg).1
    · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj, coe_wc_eq_ek, (hρ g hg).2]
  obtain ⟨F', a, h1, h2, h3, h4, ⟨Y, hY⟩, h6⟩ := main₂ mb p2 N0 tF Sσ ((Nat.pow_le_pow_left cd 2).trans_lt lt) s s' t
    (AutomorphyLiftingStatement.IsHom.red rp.1) (AutomorphyLiftingStatement.IsHom.red rl.1) (PolarisedDeformation.th2.sm_red_of_isRep rl) S fun P hP => by
      obtain ⟨m, c, cF, hc, h⟩ := hS P hP
      refine ⟨m, c, cF, hc.imp_right fun e => ⟨?_, e.2⟩, fun σ hσ => (h σ hσ).imp fun n e => ⟨?_, e.2⟩⟩
      · show (Z⁻¹ * ρb c * Z⁻¹⁻¹).val.trace = 0
        rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj, e.1]
      · show Z⁻¹ * ρb σ * Z⁻¹⁻¹ = (Z⁻¹ * ρb c * Z⁻¹⁻¹) ^ n
        rw [e.1, conj_pow]
  exact ⟨F', a, h1, h2, h3, h4, ⟨Y * Z⁻¹, fun g hg => by rw [hY g hg]; group⟩, h6⟩
end TotallyRealModularity.D
end
end
section
namespace TotallyRealModularity.D
theorem residualPotentialAutomorphy_finiteField_cyclotomicIndex : G.ResidualPotAutomorphyCyclotomicDegree 24 G.cT := top2Of DworkFamily.G.fam₂ existsCoprimeModulusOfOrder_holds TotallyRealModularity.D.mon dworkFibreDeterminant_holds (curveTracelessFrobenius_implication MoretBaillyTheory.moretBaillyTotallyReal_holds dworkFibreDeterminant_holds) (wtOf DworkFamily.Z.stk)
  (seedOf DworkFamily.Z.stk LocalLanglandsCorrespondence.Top.theoremC cc) (prime_switch_implication galGL (residual_automorphy_implication bcX (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (liftingStepReduction_holds unramifiedLiftingStep_holds (iwahoriLevelBaseChange_holds CyclicBaseChange.tb0) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni) G.lgK G.intersectionSolubleTotallyReal_holds chebotarevDegreeOne_holds
theorem fontaineMazur_totallyReal : FontaineMazurTotallyReal.FontaineMazurOddRankTwo := fontaineMazurTotallyReal_of fontaine_mazur_any_residue_field
end TotallyRealModularity.D
end

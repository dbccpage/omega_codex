import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.AuxiliaryPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.FrobeniusOnRadicals
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.FermatFibreDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.FrobeniusAndRoots
section

open scoped Classical
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
open DworkFamily
open DworkFamily.Q.FermatFibreDeterminant (PowersModFinset mem_As prod_eq_sign_mul_pow_card W_prod)

variable {N n u : ℕ}

lemma u_pow (par : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _

lemma mul_memPowersMod₂ (par : IsDworkParameterAnyRank N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) : MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  exact ⟨(i + j) % n, Nat.mod_lt _ par.np.pos, by rw [← pow_add, pow_eq_pow_mod _ (u_pow par)]⟩

lemma exists_memPowersMod_left_inv (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : ∃ b, MemPowersMod N n u b ∧ b * a = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ par.np.pos, rfl⟩, ?_⟩
  rw [← pow_eq_pow_mod _ (u_pow par), ← pow_add, Nat.sub_add_cancel hi.le, u_pow par]

lemma memPowersMod_isUnit (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : IsUnit a := by
  obtain ⟨b, -, h⟩ := exists_memPowersMod_left_inv par ha
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)

lemma zero_not_memPowersMod (par : IsDworkParameterAnyRank N n u) : ¬ MemPowersMod N n u (0 : ZMod N) := fun h => by
  haveI : Fact (1 < N) := ⟨by have := par.three; omega⟩
  exact not_isUnit_zero (memPowersMod_isUnit par h)

lemma memPowersMod_mul_left_iff (par : IsDworkParameterAnyRank N n u) {t x : ZMod N} (ht : MemPowersMod N n u t) : MemPowersMod N n u (t * x) ↔ MemPowersMod N n u x := by
  refine ⟨fun h => ?_, mul_memPowersMod₂ par ht⟩
  obtain ⟨b, hb, e⟩ := exists_memPowersMod_left_inv par ht
  have := mul_memPowersMod₂ par hb h
  rwa [← mul_assoc, e, one_mul] at this

lemma label_mul_left (par : IsDworkParameterAnyRank N n u) {t : ZMod N} (ht : MemPowersMod N n u t) (x : ZMod N) :
    lab N n u (t * x) = t * lab N n u x := by
  have h0 : t * x = 0 ↔ x = 0 := (memPowersMod_isUnit par ht).mul_right_eq_zero
  simp only [lab, h0, memPowersMod_mul_left_iff par ht]
  split_ifs <;> simp

lemma card_As (par : IsDworkParameterAnyRank N n u) : (PowersModFinset N n u).card = n := by
  rw [PowersModFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' : i < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hi
  have hj' : j < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hj
  exact pow_injOn_Iio_orderOf hi' hj' h

section
variable {L : Type} [Field L] (Gs : ZMod N → L) (Qv : L)

variable [NeZero N]

lemma prod_fin (par : IsDworkParameterAnyRank N n u) (f : ZMod N → L) : ∏ k : Fin N, f ((k.val : ℕ) : ZMod N) = ∏ x : ZMod N, f x := by
  have hb : Function.Bijective (fun k : Fin N => ((k.val : ℕ) : ZMod N)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact hb.prod_comp f

lemma prod_t (par : IsDworkParameterAnyRank N n u) {t : ZMod N} (ht : MemPowersMod N n u t) (b : ZMod N) :
    ∏ k : Fin N, Gs (t * (lab N n u ((k.val : ℕ) : ZMod N) + b)) = ∏ x : ZMod N, Gs (lab N n u x + t * b) := by
  rw [prod_fin par (fun x => Gs (t * (lab N n u x + b)))]
  have hb : Function.Bijective (fun x : ZMod N => t * x) := by
    obtain ⟨w, rfl⟩ := memPowersMod_isUnit par ht
    exact (Units.mulLeft_bijective w)
  rw [← hb.prod_comp (fun x => Gs (lab N n u x + t * b))]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [label_mul_left par ht, mul_add]

lemma prod_c (par : IsDworkParameterAnyRank N n u) (hG : ∀ x, Gs x ≠ 0) (c : ZMod N) :
    (∏ x : ZMod N, Gs (lab N n u x + c)) * ∏ a ∈ PowersModFinset N n u, Gs (a + c) = (∏ x : ZMod N, Gs x) * Gs c ^ n := by
  have h0 : (0 : ZMod N) ∉ PowersModFinset N n u := fun h => zero_not_memPowersMod par (mem_As.1 h)
  set S := insert (0 : ZMod N) (PowersModFinset N n u) with hS
  have pt : ∀ x : ZMod N, Gs (lab N n u x + c) * (if x ∈ S then Gs (x + c) else 1) =
      Gs (x + c) * (if x ∈ S then Gs c else 1) := fun x => by
    by_cases hx : x ∈ S
    · have : x = 0 ∨ MemPowersMod N n u x := by simpa [hS, mem_As] using hx
      simp only [hx, if_true, lab, this, zero_add]
      ring
    · have : ¬ (x = 0 ∨ MemPowersMod N n u x) := by simpa [hS, mem_As] using hx
      simp [hx, lab, this]
  have e := Finset.prod_congr (rfl : (Finset.univ : Finset (ZMod N)) = Finset.univ) fun x _ => pt x
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
    Finset.univ_inter, hS, Finset.prod_insert h0, Finset.prod_insert h0, zero_add, Finset.prod_const,
    card_As par] at e
  have hT : ∏ x : ZMod N, Gs (x + c) = ∏ x : ZMod N, Gs x := Fintype.prod_equiv (Equiv.addRight c) _ _ fun x => rfl
  rw [hT] at e
  apply mul_left_cancel₀ (hG c)
  calc _ = (∏ x : ZMod N, Gs (lab N n u x + c)) * (Gs c * ∏ a ∈ PowersModFinset N n u, Gs (a + c)) := by ring
    _ = _ := e
    _ = _ := by ring

theorem gauss_gen (par : IsDworkParameterAnyRank N n u) (hG : ∀ x, Gs x ≠ 0)
    (hpair : ∀ x : ZMod N, x ≠ 0 → Gs x * Gs (-x) = Qv ∨ Gs x * Gs (-x) = -Qv) {b : ZMod N} (hb : MemPowersMod N n u (-b))
    (t : Fin n → ZMod N) (ht : ∀ i, MemPowersMod N n u (t i)) (hinj : Function.Injective t) :
    ∃ (η : L) (M : ℕ), (η = 1 ∨ η = -1) ∧ 2 * M = n * (n - 1) ∧
      (∏ i, ∏ k : Fin N, Gs (t i * (lab N n u ((k.val : ℕ) : ZMod N) + b))) * (Gs 0 ^ n * (η * Qv ^ M)) =
        ((∏ x : ZMod N, Gs x) * ∏ i, Gs (t i * b)) ^ n := by
  obtain ⟨η, M, hη, hM, e⟩ := W_prod Gs Qv hpair (PowersModFinset N n u)
  rw [card_As par] at hM e
  have him : Finset.univ.image (fun i => t i * (-b)) = PowersModFinset N n u := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_As.2 (mul_memPowersMod₂ par (ht i) hb)
    · have hinj' : Function.Injective (fun i => t i * (-b)) := fun i j h => by
        obtain ⟨w, hw⟩ := memPowersMod_isUnit par hb
        apply hinj
        rw [← hw] at h
        exact (Units.mul_left_inj w).1 h
      rw [Finset.card_image_of_injective _ hinj', card_As par, Finset.card_univ, Fintype.card_fin]
  have hW : ∏ i, ∏ a ∈ PowersModFinset N n u, Gs (a + t i * b) = ∏ a' ∈ PowersModFinset N n u, ∏ a ∈ PowersModFinset N n u, Gs (a - a') := by
    rw [← him, Finset.prod_image]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr ?_ fun a _ => ?_
      · exact him.symm ▸ rfl
      · congr 1
        ring
    · intro i _ j _ h
      obtain ⟨w, hw⟩ := memPowersMod_isUnit par hb
      apply hinj
      rw [← hw] at h
      exact (Units.mul_left_inj w).1 h
  have hp : (∏ i, ∏ x : ZMod N, Gs (lab N n u x + t i * b)) * ∏ i, ∏ a ∈ PowersModFinset N n u, Gs (a + t i * b) =
      ((∏ x : ZMod N, Gs x) * ∏ i, Gs (t i * b)) ^ n := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [prod_c Gs par hG]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
      Finset.prod_pow]
  rw [hW, e] at hp
  refine ⟨η, M, hη, hM, ?_⟩
  have h1 : ∏ i, ∏ k : Fin N, Gs (t i * (lab N n u ((k.val : ℕ) : ZMod N) + b)) =
      ∏ i, ∏ x : ZMod N, Gs (lab N n u x + t i * b) :=
    Finset.prod_congr rfl fun i _ => prod_t Gs par (ht i) b
  rw [h1]
  exact hp
end

lemma sum_zmod (par : IsDworkParameterAnyRank N n u) [NeZero N] : ∑ x : ZMod N, x = 0 := by
  have h1 : ∑ x : ZMod N, x = ∑ x : ZMod N, -x := Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ x : ZMod N, x = 0 := by linear_combination h1
  have hu : IsUnit ((2 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 par.odd)
  exact (hu.mul_right_eq_zero).1 (by exact_mod_cast h2)

lemma sum_As (par : IsDworkParameterAnyRank N n u) : ∑ a ∈ PowersModFinset N n u, a = 0 := by
  have h1 : ∑ a ∈ PowersModFinset N n u, a = ∑ i ∈ Finset.range n, (u : ZMod N) ^ i := by
    rw [PowersModFinset, Finset.sum_image]
    intro i hi j hj h
    have hi' : i < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hi
    have hj' : j < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hj
    exact pow_injOn_Iio_orderOf hi' hj' h
  have h2 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow par, sub_self] at h2
  have hu := par.unit1
  rw [h1]
  exact (hu.mul_right_eq_zero).1 h2

lemma sum_t (par : IsDworkParameterAnyRank N n u) (t : Fin n → ZMod N) (ht : ∀ i, MemPowersMod N n u (t i)) (hinj : Function.Injective t) :
    ∑ i, t i = 0 := by
  have him : Finset.univ.image t = PowersModFinset N n u := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_As.2 (ht i)
    · rw [Finset.card_image_of_injective _ hinj, card_As par, Finset.card_univ, Fintype.card_fin]
  rw [← sum_As par, ← him, Finset.sum_image fun i _ j _ h => hinj h]

end DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
open DworkFamily DworkFamily.G.TeichmullerCharacterLift
open DworkFamily.Q.FermatFibreDeterminant (GaussSumOfPower Gs_zero_eq_neg_one Gs_mul_Gs_neg_eq_card_or_neg_card gaussSum_frobenius_congruence int_z int_root psi_int val_sum nat_frob neg_frob pow_val root_q)

variable {N n u : ℕ}

theorem nth_Fp {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {n f : ℕ} (hf : 0 < f)
    {z : k} (hz0 : z ≠ 0) (hz : z ^ p = z) (hd : n * (p - 1) ∣ p ^ f - 1) :
    ∃ y : k, y ^ (p ^ f) = y ∧ y ^ n = z := by
  have hp : p.Prime := Fact.out
  have h2 : 2 ≤ p ^ f := hp.two_le.trans (Nat.le_self_pow hf.ne' p)
  obtain ⟨m, hm⟩ : ∃ m, m = p ^ f - 1 := ⟨_, rfl⟩
  rw [← hm] at hd
  have hm0 : 0 < m := by omega
  have hpf : p ^ f = m + 1 := by omega
  have hmk : (m : k) ≠ 0 := fun h => by
    have : ((p ^ f : ℕ) : k) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow hf.ne']
    rw [hpf] at this
    push_cast at this
    rw [h, zero_add] at this
    exact one_ne_zero this
  haveI : NeZero (m : k) := ⟨hmk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  obtain ⟨e, he⟩ := hd
  have hz1 : z ^ (p - 1) = 1 := by
    have : z ^ (p - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le, hz, one_mul]
    exact mul_right_cancel₀ hz0 this
  have hpr : IsPrimitiveRoot (ζ ^ n) ((p - 1) * e) := hζ.pow hm0 (by rw [he, mul_assoc])
  have hzz : z ^ ((p - 1) * e) = 1 := by rw [pow_mul, hz1, one_pow]
  haveI : NeZero ((p - 1) * e) := ⟨fun h => by
    rw [he, mul_assoc, h, mul_zero] at hm0
    exact lt_irrefl _ hm0⟩
  obtain ⟨i, -, hi⟩ := hpr.eq_pow_of_pow_eq_one hzz
  refine ⟨ζ ^ i, ?_, ?_⟩
  · rw [hpf, pow_succ, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  · rw [← pow_mul, mul_comm, pow_mul, hi]

section
variable {F : Type} [Field F] [Fintype F] {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
variable [NeZero N] (θ : MulChar F Qb) (ψ : AddChar F Qb)

theorem core (par : IsDworkParameterAnyRank N n u) (hψ : ψ.IsPrimitive) (hN : ∀ c : ℕ, θ ^ c = 1 ↔ N ∣ c)
    (hθ : ∀ y : F, y ≠ 0 → θ y ^ N = 1) (ρ : Zb →+* k) (f : ℕ) (hq : p ^ f ≡ 1 [MOD N])
    (ht : ((p ^ f : ℕ) : F) ≠ 0) (hρ : (Fintype.card F : k) ≠ 0) {b : ZMod N} (hb : MemPowersMod N n u (-b))
    (t : Fin n → ZMod N) (hta : ∀ i, MemPowersMod N n u (t i)) (hinj : Function.Injective t) :
    ∃ Num Den Z : Zb, ρ Den ≠ 0 ∧ ρ Den ^ (p ^ f) = ρ Den ∧ ρ Num ^ (p ^ f) = ρ Num ∧
      ρ Z ≠ 0 ∧ ρ Z ^ p = ρ Z ∧ (Odd n → Z = 1) ∧
      (∏ i, (-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
          ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) * algebraMap Zb Qb Den ^ n *
        algebraMap Zb Qb Z = algebraMap Zb Qb Num ^ n := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  set Q : Qb := (Fintype.card F : Qb) with hQ
  have hQ0 : Q ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG : ∀ x : ZMod N, GaussSumOfPower θ ψ x ≠ 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx, Gs_zero_eq_neg_one θ ψ hψ]
      simp
    · intro h0
      rcases Gs_mul_Gs_neg_eq_card_or_neg_card θ ψ hψ hN hx with h | h <;> rw [h0, zero_mul] at h
      · exact hQ0 h.symm
      · exact hQ0 (neg_eq_zero.1 h.symm)
  obtain ⟨η, M, hη, hM, E⟩ := gauss_gen (GaussSumOfPower θ ψ) Q par hG (fun x hx => Gs_mul_Gs_neg_eq_card_or_neg_card θ ψ hψ hN hx) hb t hta hinj
  have hint : ∀ (c : ℕ) (y : F), IsIntegral ℤ ((θ ^ c) y) := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero]
      exact isIntegral_zero
    · refine int_root hN0 ?_
      rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow]
  have hqq : ∀ (c : ℕ) (y : F), (θ ^ c) y ^ (p ^ f) = (θ ^ c) y := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · exact root_q hN1 hq (by rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow])
  have gint : ∀ x : ZMod N, IsIntegral ℤ (GaussSumOfPower θ ψ x) := fun x =>
    IsIntegral.sum _ fun y _ => (hint _ y).mul (psi_int ψ y)
  choose gz hgz using fun x => int_z (gint x)
  obtain ⟨wz, hwz⟩ := int_z (int_root hN0 (hθ _ ht))
  have wN : wz ^ N = 1 := inj_z (by rw [map_pow, hwz, hθ _ ht, map_one])
  have fr : ∀ x : ZMod N, ρ wz ^ x.val * ρ (gz x) ^ (p ^ f) = ρ (gz x) := fun x => by
    have := gaussSum_frobenius_congruence (p := p) ρ f (θ ^ x.val) ψ (hint _) (hqq _) ht (g := gz x) (w := wz ^ x.val) (hgz x)
      (by rw [map_pow, hwz, pow_val θ ht])
    rwa [map_pow] at this
  have pf : ∀ {ι : Type} (S : Finset ι) (c : ι → ZMod N), ∑ i ∈ S, c i = 0 →
      ρ (∏ i ∈ S, gz (c i)) ^ (p ^ f) = ρ (∏ i ∈ S, gz (c i)) := fun S c h => by
    have e := Finset.prod_congr (rfl : S = S) fun i _ => fr (c i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at e
    obtain ⟨d, hd⟩ := val_sum S c h
    have w1 : ρ wz ^ N = 1 := by rw [← map_pow, wN, map_one]
    rw [hd, pow_mul, w1, one_pow, one_mul] at e
    rw [map_prod, e]
  have hT := pf Finset.univ (fun x : ZMod N => x) (sum_zmod par)
  have hB := pf Finset.univ (fun i => t i * b) (by rw [← Finset.sum_mul, sum_t par t hta hinj, zero_mul])
  set Tz := ∏ x : ZMod N, gz x with hTz
  set Bz := ∏ i, gz (t i * b) with hBz
  have tQ : algebraMap Zb Qb Tz = ∏ x : ZMod N, GaussSumOfPower θ ψ x := by simp [hTz, map_prod, hgz]
  have bQ : algebraMap Zb Qb Bz = ∏ i, GaussSumOfPower θ ψ (t i * b) := by simp [hBz, map_prod, hgz]
  have hval : (∏ i, (-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
      ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) =
      (-1) ^ n * ((Q⁻¹) ^ n * ∏ i, ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, par.odd.neg_one_pow]
  rw [Gs_zero_eq_neg_one θ ψ hψ] at E
  set V := ∏ i, ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)) with hV
  have key : ∀ ηz : Zb, algebraMap Zb Qb ηz = η → (∀ g, ρ ηz ^ (p ^ g) = ρ ηz) → ρ ηz ≠ 0 → ∃ Num Den Z : Zb, ρ Den ≠ 0 ∧
      ρ Den ^ (p ^ f) = ρ Den ∧ ρ Num ^ (p ^ f) = ρ Num ∧ ρ Z ≠ 0 ∧ ρ Z ^ p = ρ Z ∧ (Odd n → Z = 1) ∧
      (∏ i, (-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
          ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) * algebraMap Zb Qb Den ^ n *
        algebraMap Zb Qb Z = algebraMap Zb Qb Num ^ n := fun ηz h1 h2 h3 => by
    have h22 : η * η = 1 := by rcases hη with rfl | rfl <;> simp
    rcases Nat.even_or_odd n with he | no
    · have hZ : ρ ((Fintype.card F : Zb) ^ M) ≠ 0 := by
        rw [map_pow, map_natCast]
        exact pow_ne_zero _ hρ
      refine ⟨Tz * Bz, (Fintype.card F : Zb), ηz * (Fintype.card F : Zb) ^ M, ?_, ?_, ?_, ?_, ?_,
        fun h => absurd h (Nat.not_odd_iff_even.2 he), ?_⟩
      · rw [map_natCast]
        exact hρ
      · rw [map_natCast, nat_frob]
      · rw [map_mul, mul_pow, hT, hB]
      · rw [map_mul]
        exact mul_ne_zero h3 hZ
      · have := h2 1
        rw [pow_one] at this
        rw [map_mul, mul_pow, this, map_pow, map_natCast, pow_right_comm]
        have e := nat_frob (k := k) (p := p) 1 (Fintype.card F)
        rw [pow_one] at e
        rw [e]
      · rw [hval, map_natCast, map_mul, map_mul, map_pow, map_natCast, h1, tQ, bQ, he.neg_one_pow,
          ← E, he.neg_one_pow, ← hQ, inv_pow]
        field_simp
    · obtain ⟨m, hm⟩ := no
      have hMe : M = n * m := by
        have : n - 1 = 2 * m := by omega
        rw [this] at hM
        nlinarith
      subst hMe
      have no : Odd n := ⟨m, hm⟩
      refine ⟨ηz * Tz * Bz, (Fintype.card F : Zb) ^ (m + 1), 1, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩
      · rw [map_pow, map_natCast]
        exact pow_ne_zero _ hρ
      · rw [map_pow, map_natCast, ← pow_mul, mul_comm, pow_mul, nat_frob]
      · rw [map_mul, map_mul, mul_pow, mul_pow, h2, hT, hB]
      · rw [map_one]
        exact one_ne_zero
      · simp
      · have hηn : η ^ n = η := by
          rcases hη with rfl | rfl
          · simp
          · exact no.neg_one_pow
        rw [hval, map_one, mul_one, map_pow, map_natCast, map_mul, map_mul, h1, tQ, bQ, mul_pow, mul_pow,
          hηn, mul_assoc η, ← mul_pow _ (∏ i, GaussSumOfPower θ ψ (t i * b)), ← E, no.neg_one_pow, inv_pow]
        have e1 : (Q ^ (m + 1)) ^ n = Q ^ n * Q ^ (n * m) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [← hQ, e1]
        field_simp
        linear_combination V * h22
  rcases hη with rfl | rfl
  · exact key 1 (map_one _) (by simp) (by simp)
  · exact key (-1) (by simp) (fun g => by rw [map_neg, map_one]; exact neg_frob g)
      (by rw [map_neg, map_one]; simp)
end
end DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
end
end
section

open scoped Classical
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open DworkFamily.DeterminantClassAllRanks.ModulusChineseRemainder

theorem modulus_choice_of_prime_odd_order (hC : CharactersWithLocalConditions.Chebotarev) (hE : DworkFamily.DeterminantClassAllRanks.ExistsPrimeOddOrder) : DworkFamily.DeterminantClassAllRanks.ModulusChoiceAnyRank := by
  intro n p a B hn hp hp2 hpn a0
  have n0 : 0 < n := by omega
  obtain ⟨s, sm, hs⟩ := seq_ex (P := fun e => e.Prime ∧ n ∣ e - 1 ∧ Odd (orderOf (p : ZMod e)) ∧
      (orderOf (p : ZMod e)).Coprime n) (B + n + p + 3) (fun W => by
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := hE n p W n0 hp hp2 hpn
    exact ⟨e, h2, h1, h3, h4, h5⟩)
  have pa : 1 < p ^ a := Nat.one_lt_pow a0.ne' hp.one_lt
  have M0 : 0 < 4 * n ^ 2 * (p ^ a - 1) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos n0 2)) (by omega)
  have K0 : 0 < 2 * n * n.totient * a * (4 * n ^ 2 * (p ^ a - 1)).totient :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.totient_pos.2 n0)) a0) (Nat.totient_pos.2 M0)
  obtain ⟨l, hl, hl2, hln⟩ : ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ (Odd n → l ∣ n) := by
    by_cases od : Odd n
    · refine ⟨n.minFac, Nat.minFac_prime (by omega), fun h => ?_, fun _ => Nat.minFac_dvd n⟩
      have d := Nat.minFac_dvd n
      rw [h] at d
      exact (Nat.not_even_iff_odd.2 od) (even_iff_two_dvd.2 d)
    · exact ⟨3, Nat.prime_three, by norm_num, fun h => (od h).elim⟩
  obtain ⟨e0, he0, W0, dl, dK, -⟩ := DworkFamily.Q.KummerCyclotomicElements.e3_ex hC (s n + 1) hl hl2 hp hp2 K0
  have s0 : B + n + p + 3 ≤ s n := (hs n).1
  obtain ⟨x0, o1, o2⟩ : ∃ x : ℕ, 1 < orderOf (x : ZMod e0) ∧ orderOf (x : ZMod e0) ∣ n := by
    by_cases od : Odd n
    · obtain ⟨x, hx⟩ := ord_div he0 dl
      exact ⟨x, hx ▸ hl.one_lt, hx ▸ hln od⟩
    · have h2 : 2 ∣ e0 - 1 := by
        have := he0.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := this
        exact ⟨k, by omega⟩
      obtain ⟨x, hx⟩ := ord_div he0 h2
      exact ⟨x, by omega, hx ▸ even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 od)⟩
  obtain ⟨e, e_0, e_d⟩ : ∃ e : ℕ → ℕ, e 0 = e0 ∧ ∀ d, d ≠ 0 → e d = s d :=
    ⟨fun i => if i = 0 then e0 else s i, by simp, fun d h => by simp [h]⟩
  have hcases : ∀ i ∈ ModulusPrimeIndex n, i = 0 ∨ i ∈ n.divisors.erase 1 := fun i hi => Finset.mem_insert.1 hi
  have hDd : ∀ d ∈ n.divisors.erase 1, d ≠ 0 ∧ d ∣ n ∧ d ≤ n := fun d hd => by
    have g := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    exact ⟨fun h => by simp [h] at hd, g, Nat.le_of_dvd n0 g⟩
  have hlt : ∀ d ∈ n.divisors.erase 1, e d < e 0 := fun d hd => by
    rw [e_0, e_d d (hDd d hd).1]
    have := sm.monotone (hDd d hd).2.2
    omega
  have hpr : ∀ i ∈ ModulusPrimeIndex n, (e i).Prime := fun i hi => by
    rcases hcases i hi with rfl | hd
    · rwa [e_0]
    · rw [e_d i (hDd i hd).1]
      exact (hs i).2.1
  have hgt : ∀ i ∈ ModulusPrimeIndex n, B + n + p + 3 ≤ e i := fun i hi => by
    rcases hcases i hi with rfl | hd
    · rw [e_0]
      omega
    · rw [e_d i (hDd i hd).1]
      exact (hs i).1
  have hinj : ∀ i ∈ ModulusPrimeIndex n, ∀ j ∈ ModulusPrimeIndex n, i ≠ j → e i ≠ e j := fun i hi j hj hij => by
    rcases hcases i hi with rfl | hd <;> rcases hcases j hj with rfl | hd'
    · exact (hij rfl).elim
    · exact (hlt j hd').ne'
    · exact (hlt i hd).ne
    · rw [e_d i (hDd i hd).1, e_d j (hDd j hd').1]
      exact fun h => hij (sm.injective h)
  have hx : ∀ d ∈ n.divisors.erase 1, ∃ x : ℕ, orderOf (x : ZMod (e d)) = d := fun d hd => by
    rw [e_d d (hDd d hd).1]
    exact ord_div (hs d).2.1 ((hDd d hd).2.1.trans (hs d).2.2.1)
  choose! g hg using hx
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset (fun i => if i = 0 then x0 else g i) e (ModulusPrimeIndex n)
    (fun i hi => (hpr i hi).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hpr i hi) (hpr j hj)).2 (hinj i hi j hj hij))
  have hu' : ∀ i ∈ ModulusPrimeIndex n, (u : ZMod (e i)) = ((if i = 0 then x0 else g i : ℕ) : ZMod (e i)) := fun i hi =>
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hu i hi)
  have u0 : (u : ZMod (e 0)) = (x0 : ZMod (e 0)) := by
    simpa using hu' 0 (Finset.mem_insert_self _ _)
  subst e_0
  exact assemble e u hn hp hp2 hpn a0 hpr hgt hinj (fun d hd => by
      have hd0 := (hDd d hd).1
      have h1 := hu' d (Finset.mem_insert_of_mem hd)
      rw [if_neg hd0] at h1
      refine ⟨by rw [h1]; exact hg d hd, ?_⟩
      rw [e_d d hd0]
      exact (hs d).2.2.2)
    (by rw [u0]; exact o1) (by rw [u0]; exact o2) dK

end DworkFamily.DeterminantClassAllRanks

end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.TwoPowerResiduePrime
open DworkFamily.F.FrobeniusOrderModulo DworkFamily.F.FrobeniusOnRadicals DworkFamily.Q.KummerCyclotomicElements

lemma exists_galois_fix_real_root {M p t u : ℕ} (hp : p.Prime) (hM : 0 < M) (hu : 2 ^ (u + 1) ∣ M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M)
    {ι : Qb →+* ℂ} {c : G} (hc : ∀ x, ι (c x) = conj (ι x)) {b : Qb} {r : ℝ} (r0 : 0 < r) (hbr : ι b = r)
    (hr : r ^ 2 ^ (u + 2) = p) (hb : b ^ 2 ^ (u + 2) = p) {τ : G} (h1 : τ ζ = ζ ^ t)
    (h2 : τ (b ^ 2 ^ (u + 1)) = b ^ 2 ^ (u + 1)) : ∃ σ : G, σ ζ = ζ ^ t ∧ σ b = b := by
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have b0 : b ≠ 0 := fun e => by
    rw [e, zero_pow (by positivity)] at hb
    exact pc hb.symm
  obtain ⟨a, had⟩ : ∃ a, a = b ^ 2 ^ u := ⟨_, rfl⟩
  have a2 : a ^ 2 = b ^ 2 ^ (u + 1) := by rw [had, ← pow_mul, pow_succ]
  have a4 : a ^ 4 = p := by rw [had, ← pow_mul, ← hb]; congr 1; ring
  have r4 : (r ^ 2 ^ u) ^ 4 = p := by rw [← pow_mul, ← hr]; congr 1; ring
  have hN := b_notin hp hM hz hc (r := r ^ 2 ^ u) (by positivity) (by rw [had, map_pow, hbr]; simp) r4 a4
  set C : Fld := IntermediateField.adjoin ℚ ({ζ, a ^ 2} : Set Qb) with hCdef
  have wC : a ^ 2 ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have zC : ζ ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have KC : IntermediateField.adjoin ℚ {ζ} ≤ C := IntermediateField.adjoin.mono _ _ _ (by simp)
  have irr : Irreducible (X ^ 2 - Polynomial.C (⟨a ^ 2, wC⟩ : C)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y hy => hN ?_
    have hy' : (y : Qb) ^ 2 = a ^ 2 := by
      have := congrArg (fun x : C => (x : Qb)) hy
      simpa using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy' with e | e
    · have hy2 := y.2
      rw [e] at hy2
      exact hy2
    · have hy2 := neg_mem y.2
      have e' : -(y : Qb) = a := by rw [e]; simp
      rw [e'] at hy2
      exact hy2
  obtain ⟨h, f1, f2⟩ := fix_of_irr C two_ne_zero irr (x := a) (y := -a) rfl (by simp)
  have a0 : a ≠ 0 := by rw [had]; exact pow_ne_zero _ b0
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀, ξ₀ = h b / b := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = τ b / b := ⟨_, rfl⟩
  have hb' : h b = ξ₀ * b := by rw [hξ₀]; field_simp
  have tb' : τ b = ξ * b := by rw [hξ]; field_simp
  have x1 : ξ₀ ^ 2 ^ u = -1 := by
    rw [hξ₀, div_pow, ← map_pow, ← had, f2]
    field_simp
  have x2 : ξ₀ ^ 2 ^ (u + 1) = 1 := by
    rw [pow_succ, pow_mul, x1]
    norm_num
  have x3 : ¬ ξ₀ ^ 2 ^ u = 1 := fun e => by
    rw [x1] at e
    have h2' : (2 : Qb) = 0 := by linear_combination -e
    exact two_ne_zero h2'
  have fp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have pr : IsPrimitiveRoot ξ₀ (2 ^ (u + 1)) := by
    have := orderOf_eq_prime_pow x3 x2
    rw [← this]
    exact IsPrimitiveRoot.orderOf ξ₀
  have y1 : (ξ⁻¹) ^ 2 ^ (u + 1) = 1 := by
    rw [inv_pow, hξ, div_pow, ← map_pow, h2, div_self (pow_ne_zero _ b0), inv_one]
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one y1
  have fK : ∀ x ∈ IntermediateField.adjoin ℚ {ζ}, h x = x := fun x hx => f1 x (KC hx)
  have ξ₀K := mem_K hM hu hz x2
  have ξK := mem_K hM hu hz (inv_pow ξ _ ▸ y1 |> fun e => by simpa using e : ξ ^ 2 ^ (u + 1) = 1)
  have e1 : (h ^ i) b = ξ₀ ^ i * b := pw (fK _ ξ₀K) hb' i
  have e3 : ∀ x ∈ IntermediateField.adjoin ℚ {ζ}, (h ^ i) x = x := fun x hx => by
    have := pw (h := h) (x := x) (ξ := 1) (map_one h) (by rw [fK _ hx, one_mul]) i
    simpa using this
  have zK : ζ ∈ IntermediateField.adjoin ℚ {ζ} := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have ξ0 : ξ ≠ 0 := fun e => by
    rw [e] at y1
    simp at y1
  refine ⟨h ^ i * τ, ?_, ?_⟩
  · change (h ^ i) (τ ζ) = ζ ^ t
    rw [h1, map_pow, e3 _ zK]
  · change (h ^ i) (τ b) = b
    rw [tb', map_mul, e3 _ ξK, e1, hi]
    field_simp

theorem exists_prime_two_power_residue (hC : CharactersWithLocalConditions.Chebotarev) {M m p t u : ℕ} (W : ℕ) {ω : Qb} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M)
    (hm : Odd m) (hm1 : 1 < m) (hmM : m ∣ M) (h4 : 4 * p ∣ M) (h2 : 2 ^ (u + 2) ∣ M) (ht : t ≡ 1 [MOD 4 * p])
    (hct : t.Coprime M) (hω : ω ^ m = 1) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) ∧
      (∀ k, e - 1 = 2 ^ (u + 2) * k → (p : ZMod e) ^ k = 1) := by
  obtain ⟨ζ, hz⟩ := prim_ex hM
  obtain ⟨ι, c, hc⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨b₂, r, r0, hbr, hr, hb₂⟩ := real_root ι (by positivity : 0 < 2 ^ (u + 2)) hp.pos (n := 2 ^ (u + 2))
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) (by omega : 0 < m)
  obtain ⟨τ, h1⟩ := exists_galois_primitiveRoot_eq_pow hM hct hz
  have hw : (b₂ ^ 2 ^ (u + 1)) ^ 2 = (p : Qb) := by rw [← pow_mul, ← pow_succ, hb₂]
  have fx := t_fix hC hp hp2 hM h4 ht hz hw h1
  have hu : 2 ^ (u + 1) ∣ M := (pow_dvd_pow 2 (by omega)).trans h2
  obtain ⟨σ₂, g1, g2⟩ := exists_galois_fix_real_root hp hM hu hz hc r0 hbr hr hb₂ h1 fx
  have cv : Nat.Coprime (2 ^ (u + 2)) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  obtain ⟨σ, s1, s2, s3⟩ := exists_galois_combining_radical_actions 1 hm hm1 cv hp hM hmM h2 hz hb hb₂ hω g1 (by simpa using g2)
  obtain ⟨d, rfl⟩ := hmM
  obtain ⟨e, he, eW, c1, c2, c3⟩ := core2 hC W (ω₂ := ((1 : ℤ) : Qb)) hM (by omega) (by positivity) hz hb hb₂
    (by rw [pow_mul, hω, one_pow]) (by simp) s1 s2 s3 hp
  refine ⟨e, he, eW, c1, c2, fun k hk => ?_⟩
  simpa using (c3 k hk 1).2 (by simp)

end DworkFamily.DeterminantClassAllRanks.TwoPowerResiduePrime
namespace DworkFamily.DeterminantClassAllRanks
open DworkFamily.Q.KummerCyclotomicElements DworkFamily.DeterminantClassAllRanks.TwoPowerResiduePrime

theorem existsPrimeOddOrder_of_chebotarev (hC : CharactersWithLocalConditions.Chebotarev) : ExistsPrimeOddOrder := by
  intro n p W hn0 hp hp2 _
  obtain ⟨s, n', hn', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0.ne'
  have pod : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨m, hmd⟩ : ∃ m, m = n' * p := ⟨_, rfl⟩
  have hm : Odd m := hmd ▸ hn'.mul pod
  have m0 : 0 < m := hm.pos
  have dnm : n' ∣ m := hmd ▸ Dvd.intro _ rfl
  have dpm : p ∣ m := hmd ▸ Dvd.intro_left _ rfl
  have hm1 : 1 < m := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd m0 dpm)
  obtain ⟨t, ct, t2, tm, -⟩ := exists_coprime_three_congruences (w := s + 2) (R := 1) (by omega) hm one_pos (Nat.coprime_one_left _)
  have M0 : 0 < 2 ^ (s + 2 + 1) * m ^ 2 * 1 := by positivity
  have dmM : m ∣ 2 ^ (s + 2 + 1) * m ^ 2 * 1 := ((dvd_pow_self m two_ne_zero).mul_left _).mul_right 1
  have dpm2 : p ∣ m ^ 2 := dpm.trans (dvd_pow_self m two_ne_zero)
  have d4 : 4 ∣ 2 ^ (s + 2 + 1) := pow_dvd_pow 2 (by omega : 2 ≤ s + 2 + 1)
  have d4' : 4 ∣ 2 ^ (s + 2) := pow_dvd_pow 2 (by omega : 2 ≤ s + 2)
  have h4 : 4 * p ∣ 2 ^ (s + 2 + 1) * m ^ 2 * 1 := (mul_dvd_mul d4 dpm2).mul_right 1
  have h2 : 2 ^ (s + 2) ∣ 2 ^ (s + 2 + 1) * m ^ 2 * 1 :=
    ((pow_dvd_pow 2 (by omega : s + 2 ≤ s + 2 + 1)).mul_right _).mul_right 1
  have c4p : Nat.Coprime 4 p := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 pod)
    simpa using this
  have ht : t ≡ 1 [MOD 4 * p] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul c4p).1 ⟨?_, ?_⟩
    · exact (t2.of_dvd d4).trans ((Nat.modEq_zero_iff_dvd.2 d4').add_left 1)
    · exact (tm.of_dvd dpm2).trans ((Nat.modEq_zero_iff_dvd.2 dpm).add_left 1)
  obtain ⟨e, he, eW, c1, c2, c3⟩ := exists_prime_two_power_residue hC (W + m + 5) (ω := 1) (u := s) hp hp2 M0 hm hm1 dmM h4 h2 ht ct (one_pow m)
  have e2 : e ≡ 1 + 2 ^ (s + 2) [MOD 2 ^ (s + 2) * 2] := by
    rw [← pow_succ]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro _ rfl) 1)).trans t2
  have em : e ≡ 1 + m [MOD m * m] := by
    rw [← sq]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) 1)).trans tm
  obtain ⟨k, hk, k1⟩ := k_of m0 (by omega) em
  obtain ⟨x, hx, x1⟩ := k_of (by positivity : 0 < 2 ^ (s + 2)) (by omega) e2
  have ck : k.Coprime m := by
    rw [Nat.Coprime, k1.gcd_eq]
    simp
  have xo : Odd x := Nat.odd_iff.2 (by simpa [Nat.ModEq] using x1)
  have pk : (p : ZMod e) ^ (k * 1) = 1 := (c2 k hk 1).2 (by simp)
  have dk : orderOf (p : ZMod e) ∣ k := orderOf_dvd_of_pow_eq_one (by simpa using pk)
  have dx : orderOf (p : ZMod e) ∣ x := orderOf_dvd_of_pow_eq_one (c3 x hx)
  have fo : Odd (orderOf (p : ZMod e)) := Odd.of_dvd_nat xo dx
  have d1 : 2 ^ s ∣ e - 1 := by
    rw [hx]
    exact (pow_dvd_pow 2 (by omega : s ≤ s + 2)).mul_right x
  have d2 : n' ∣ e - 1 := by
    rw [hk]
    exact dnm.mul_right k
  have cn : Nat.Coprime (2 ^ s) n' := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hn')
  refine ⟨e, he, by omega, cn.mul_dvd_of_dvd_of_dvd d1 d2, fo, ?_⟩
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 fo))
    (Nat.Coprime.coprime_dvd_left dk (Nat.Coprime.coprime_dvd_right dnm ck))

end DworkFamily.DeterminantClassAllRanks
end
end
section

open scoped Classical Pointwise Matrix commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.FermatDeterminantAnyRank
open DworkFamily DworkFamily.Q.FermatFibreDeterminant

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fd_K0 (par : IsDworkParameterAnyRank N n u) : FiniteDimensional ℚ (K0 N n u) := by
  have hN : 0 < N := by have := par.three; omega
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (k0_le N n u)).toLinearMap
    (IntermediateField.inclusion (k0_le N n u)).injective

lemma u_pow (par : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _

lemma sum_u (par : IsDworkParameterAnyRank N n u) : ∑ i : Fin n, (u : ZMod N) ^ i.val = 0 := by
  have h := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow par, sub_self] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (u : ZMod N) ^ i) n]
  exact (par.unit1.mul_right_eq_zero).1 h

theorem det_c (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u) {L : Fld} {c : Qb} (fL : FiniteDimensional ℚ L)
    (hK : K0 N n u ≤ L) (hc : c ∈ L) (hc0 : c ≠ 0) {g : G} (hg : g ∈ Gal L) :
    (F.R c 0 g).val.det = (F.R 1 0 g).val.det := by
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  obtain ⟨X, hX⟩ := F.v0c L c γ fL hK hc hγ hc0
  have hgK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have gc : g c = c := mem_Gal.1 hg c hc
  have hγ0 : γ ≠ 0 := fun h => hc0 (by rw [← hγ, h, zero_pow hN.ne'])
  set z := γ / g γ with hz
  have zN : z ^ N = 1 := by
    rw [hz, div_pow, ← map_pow, hγ, gc, div_self hc0]
  have one : (1 : G) ∈ Gal (K0 N n u) := one_mem _
  have e1 : F.V0 g z = F.V0 1 z * F.R 1 0 g := by
    have := F.v0mul 1 g z 1 one hgK zN (one_pow _)
    rw [one_mul, map_one, mul_one] at this
    rw [this, F.v0R g hgK]
  obtain ⟨e, -, he⟩ := F.v0z
  have d1 : (F.V0 1 z).val.det = 1 := by
    apply Subtype.val_injective
    have h1 : ((gn (F.V0 1 z)).val).det = (((F.V0 1 z).val.det : Ol p) : Ql p) := by
      have := RingHom.map_det (algebraMap (Ol p) (Ql p)) (F.V0 1 z).val
      exact this.symm
    have h2 := he z zN
    rw [← h1.trans rfl, h2, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i : Fin n, e * (u : ZMod N) ^ i.val = 0 := by
      rw [← Finset.mul_sum, sum_u par, mul_zero]
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨d, hd⟩ := val_sum Finset.univ _ hs
    rw [hd, pow_mul, ← map_pow, zN, map_one, one_pow]
    rfl
  have hx : F.R c 0 g = X * F.V0 g z * X⁻¹ := hX g hg
  rw [hx, e1, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, d1, one_mul,
    mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

lemma pow_n (par : IsDworkParameterAnyRank N n u) {g : G} (hg : g ∈ Gal (K0 N n u)) : g ^ n ∈ Gal (cyc N) := by
  have hN : 1 < N := by have := par.three; omega
  obtain ⟨a, ⟨i, -, rfl⟩, hi⟩ := DworkFamily.DworkGeometryAllRanks.k0a N n u par g hg
  have h1 := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN hi n
  rw [← pow_mul, mul_comm, pow_mul, u_pow par, one_pow] at h1
  exact DworkFamily.F.RootOfUnityExponent.mem_gal_cyclotomic_of_actsByPow_one hN h1

end DworkFamily.DeterminantClassAllRanks.FermatDeterminantAnyRank

namespace DworkFamily.DeterminantClassAllRanks
open DworkFamily DworkFamily.Q.FermatFibreDeterminant DworkFamily.DeterminantClassAllRanks.FermatDeterminantAnyRank

theorem fermat_det_isNthPower_of_generator (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hC : DworkFamily.DeterminantClassAllRanks.CyclotomicDetIsNthPower) (hG : DworkFamily.DeterminantClassAllRanks.GeneratorDetIsNthPower) : DworkFamily.DeterminantClassAllRanks.FermatDetIsNthPowerAnyRank := by
  intro N n u p f _ j J F L c par hpN hnN hf hq hnp hev fL hK hCM hc hc0 hs0 g hg
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have h0N : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow hN0.ne']; exact zero_ne_one
  set r := F.R 1 0 with hrd
  have fK := fd_K0 par
  have repK : IsRep (Gal (K0 N n u)) r := F.rep _ 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero h0N
  have repL : IsRep (Gal L) r := F.rep L 1 0 fL hK (one_mem _) (zero_mem _) one_ne_zero h0N
  have hrK := DworkFamily.F.QuadraticStepLemmas.hom_red repK
  have hD : IsHom (Gal (K0 N n u)) (fun x => (red r x).val.det) := fun a ha b hb => by
    simp only [hrK a ha b hb, Units.val_mul, Matrix.det_mul]
  have D1 : (red r 1).val.det = 1 := by
    have h1 := hrK 1 (one_mem _) 1 (one_mem _)
    have : red r 1 = 1 := by simpa using h1
    rw [this]
    simp
  have gK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have hdet : (red (F.R c 0) g).val.det = (red r g).val.det := by
    rw [red_det, det_c F par fL hK (hCM.le hc) hc0 hg, ← red_det]
  rcases Nat.even_or_odd n with he | ho
  ·
    obtain ⟨σ, σK, hσ, y, qy, ny⟩ := hG N n u p f j J F par hpN hnN hf hq (hev he)
    obtain ⟨a, ⟨i, -, rfl⟩, ha⟩ := DworkFamily.DworkGeometryAllRanks.k0a N n u par g gK
    have pK : σ ^ i ∈ Gal (K0 N n u) := pow_mem σK i
    have hi := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN1 hσ i
    have hh : (σ ^ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      have h1 := hi z hz
      have h2 := ha z hz
      rw [AlgEquiv.mul_apply, h2, ← h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    obtain ⟨y', -, q', n'⟩ := hC N n u p f j J F _ par hpN hf hq hev hh
    have Dp : ∀ k, (red r (σ ^ k)).val.det = (red r σ).val.det ^ k := fun k => by
      induction k with
      | zero => simpa using D1
      | succ k ih =>
        have h := hD _ (pow_mem σK k) _ σK
        rw [pow_succ]
        refine h.trans ?_
        show (red r (σ ^ k)).val.det * (red r σ).val.det = _
        rw [ih, pow_succ]
    have hg' : (red r g).val.det = (red r (σ ^ i)).val.det * (red r ((σ ^ i)⁻¹ * g)).val.det := by
      have := hD _ pK _ (mul_mem (inv_mem pK) gK)
      simp only [mul_inv_cancel_left] at this
      exact this
    refine ⟨y ^ i * y', ?_, ?_⟩
    · rw [mul_pow, q', pow_right_comm, qy]
    · rw [hdet, hg', Dp, mul_pow, n', pow_right_comm, ny]
  obtain ⟨s, hcs⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have hs : s ∈ Gal (PolarisedDeformation.kp L) := DworkFamily.BrauerDescentCMFields.conj_mem hcs
  have hs' : s ∉ Gal L := hCM.cx s hcs
  have gF : g ∈ Gal (PolarisedDeformation.kp L) := Gal_anti hCM.le hg
  have hsg : s * g ∉ Gal L := fun h => hs' (by simpa using mul_mem h (inv_mem hg))
  have hconj : s * g * s⁻¹ ∈ Gal L :=
    hCM.two _ (mul_mem hs gF) _ (inv_mem hs) hsg (fun h => hs' (by simpa using inv_mem h))
  have cK : s * g * s⁻¹ ∈ Gal (K0 N n u) := Gal_anti hK hconj
  have polarization_condition := F.pol L 1 0 fL hK hCM (one_mem _) (zero_mem _) one_ne_zero h0N hs0
  have pd := pol_det polarization_condition repL.1 hs hs' hg hconj
  obtain ⟨eo, cn, he, hcn⟩ := exists_integral_eps_residue_eq_natCast (p := p) g
  have pO : eo ^ ((N - 2) * n) * (r (s * g * s⁻¹)).val.det * (r g).val.det = 1 := by
    apply Subtype.val_injective
    simpa [he] using pd
  have pk := congrArg (IsLocalRing.residue (Ol p)) pO
  rw [map_mul, map_mul, map_pow, map_one, hcn, ← red_det, ← red_det] at pk
  obtain ⟨a₁, ha₁⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 s
  obtain ⟨a₂, ha₂⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 g
  have hcomm : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
    have := DworkFamily.F.Fr.comm_cyc ha₁ ha₂
    rwa [commutatorElement_def] at this
  have hpow : g ^ n ∈ Gal (cyc N) := pow_n par gK
  obtain ⟨y₁, -, q₁, n₁⟩ := hC N n u p f j J F _ par hpN hf hq hev hcomm
  obtain ⟨y₂, y₂0, q₂, n₂⟩ := hC N n u p f j J F _ par hpN hf hq hev hpow
  set d := (red r g).val.det with hd
  set a' := (red r (s * g * s⁻¹)).val.det with ha'
  have e1 : y₁ ^ n * d = a' := by
    have h1 := hD _ cK _ (inv_mem gK)
    have h2 := hD _ (inv_mem gK) _ gK
    simp only [inv_mul_cancel, D1] at h1 h2
    rw [n₁, h1, mul_assoc, ← h2, mul_one]
  have e2 : y₂ ^ n = d ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
    rw [n₂]
    exact DworkFamily.F.RootOfUnityExponent.hom_pow hD gK k
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ho.exists_bit1.imp fun _ h => h
  set v := (cn : kl p) ^ (N - 2) * y₁ with hv
  have e3 : v ^ n * d ^ 2 = 1 := by
    rw [hv, mul_pow, ← pow_mul, sq, ← mul_assoc, mul_assoc ((cn : kl p) ^ ((N - 2) * n)), e1]
    exact pk
  have qv : v ^ (p ^ f) = v := by
    rw [hv, mul_pow, q₁, pow_right_comm, nat_frob]
  refine ⟨y₂ * v ^ m, ?_, ?_⟩
  · rw [mul_pow, q₂, pow_right_comm, qv]
  · rw [hdet, mul_pow, e2, ← pow_mul, mul_comm m, pow_mul]
    calc d ^ n * (v ^ n) ^ m = d * ((v ^ n * d ^ 2) ^ m) := by
          rw [mul_pow, hm]
          ring
      _ = d := by rw [e3, one_pow, mul_one]
end DworkFamily.DeterminantClassAllRanks

end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
open DworkFamily
open DworkFamily.Q.FermatFibreDeterminant (val_sum)

alias k0_le := DworkFamily.Q.FermatFibreDeterminant.k0_le
alias conj_cyc := DworkFamily.Q.FermatFibreDeterminant.conj_cyc
alias red_det := DworkFamily.Q.FermatFibreDeterminant.red_det
alias exists_integral_eps_residue_eq_natCast := DworkFamily.Q.FermatFibreDeterminant.exists_integral_eps_residue_eq_natCast
alias pol_det := DworkFamily.Q.FermatFibreDeterminant.pol_det

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma u_cop (P : IsDworkParameterAnyRank N n u) : u.Coprime N := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [P.ord]; exact P.np.pos
  exact (ZMod.isUnit_iff_coprime u N).1 (orderOf_pos_iff.1 h0).isUnit

lemma exists_actsOnRootsOfUnityByPow_natCast (P : IsDworkParameterAnyRank N n u) : ∃ σ : G, ActsOnRootsOfUnityByPow N σ (u : ZMod N) := by
  have h0 : 0 < N := by have := P.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := DworkFamily.M.MonodromyDecompositionGroup.ex_prim h0
  have hu := hζ.pow_of_coprime u (u_cop P)
  have hc : IsConjRoot ℚ (ζ ^ u) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hu h0,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ h0]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hσ, ZMod.val_natCast, ← pow_mul, mul_comm, pow_mul, ← pow_eq_pow_mod u hz]

theorem mem_gal_K0_of_actsOnRootsOfUnityByPow {M : ℕ} (hp : IsDworkParameterAnyRank (M + 1) n u) {σ : G} {a : ZMod (M + 1)} (ia : MemPowersMod (M + 1) n u a)
    (om : ActsOnRootsOfUnityByPow (M + 1) σ a) : σ ∈ Gal (K0 (M + 1) n u) := by
  refine mem_Gal.2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨ζ, hζ, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := ia
    have hu : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hp.ord, pow_orderOf_eq_one]
    have s := DworkFamily.G.DworkEigenspaceBasics.sum_shift (n := n) (fun m => ζ ^ (u ^ m)) (fun m => DworkFamily.G.DworkGenericSpecialisation.pow_congr hζ (by
      push_cast
      rw [pow_add, hu, mul_one])) i
    rw [map_sum, ← s]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, om ζ hζ, ← pow_mul]
    refine DworkFamily.G.DworkGenericSpecialisation.pow_congr hζ ?_
    simp [pow_add, mul_comm]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma fd_K0 (par : IsDworkParameterAnyRank N n u) : FiniteDimensional ℚ (K0 N n u) := by
  have hN : 0 < N := by have := par.three; omega
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (k0_le N n u)).toLinearMap
    (IntermediateField.inclusion (k0_le N n u)).injective

lemma sig (par : IsDworkParameterAnyRank N n u) : ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have hN : 1 < N := by have := par.three; omega
  obtain ⟨s, hs⟩ := exists_actsOnRootsOfUnityByPow_natCast par
  have ia : MemPowersMod N n u (u : ZMod N) := ⟨1, par.np.one_lt, (pow_one _).symm⟩
  have hK : s ∈ Gal (K0 N n u) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact mem_gal_K0_of_actsOnRootsOfUnityByPow par ia hs
  exact ⟨fun i => s ^ i.val, fun i => ⟨pow_mem hK _, DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN hs _⟩⟩

lemma ne_cyc (par : IsDworkParameterAnyRank N n u) {σ : Fin n → G} (hσ : ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
    {h : G} (hh : h ∈ Gal (cyc N)) {a b : Fin n} (hab : a ≠ b) : (σ a)⁻¹ * h * σ b ∉ Gal (cyc N) := fun hx => by
  have hN : 1 < N := by have := par.three; omega
  have o1 : ActsOnRootsOfUnityByPow N (h * σ b) ((u : ZMod N) ^ b.val) := fun z hz => by
    have h1 : (σ b z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show h (σ b z) = _
    rw [DworkFamily.F.Fr.gal_cyc_root hh h1]
    exact (hσ b).2 z hz
  have o2 : ActsOnRootsOfUnityByPow N (σ a * ((σ a)⁻¹ * h * σ b)) ((u : ZMod N) ^ a.val) := fun z hz => by
    show σ a (((σ a)⁻¹ * h * σ b) z) = _
    rw [DworkFamily.F.Fr.gal_cyc_root hx hz]
    exact (hσ a).2 z hz
  have e : σ a * ((σ a)⁻¹ * h * σ b) = h * σ b := by group
  rw [e] at o2
  have := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_unique_of_one_lt hN o1 o2
  have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
  have hb : b.val < orderOf (u : ZMod N) := by rw [par.ord]; exact b.2
  exact hab (Fin.ext (pow_injOn_Iio_orderOf ha hb this.symm))

theorem det_cyc (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∃ b : ZMod N, MemPowersMod N n u (-b) ∧ ∀ h ∈ Gal (cyc N), (((F.R 1 0 h).val.det : Ol p) : Ql p) =
      ∏ i, ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ * h * σ i) : Ol p) : Ql p) := by
  have hM : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (k0_le N n u)
  obtain ⟨θ, b, e, hb, -, -, hval, hind⟩ := F.fer (K0 N n u) 1 (fd_K0 par) le_rfl (one_mem _) one_ne_zero
  refine ⟨b, hb, fun h hh => ?_⟩
  obtain ⟨W, hW, X, hX⟩ := hind σ hσ
  rw [hM] at hval hW
  have hhK : h ∈ Gal (K0 N n u) := Gal_anti (k0_le N n u) hh
  have hd : (W h).val = Matrix.diagonal fun i => ((θ ((σ i)⁻¹ * h * σ i) : (Ol p)ˣ) : Ol p) := by
    ext a b'
    rw [hW h hhK a b', Matrix.diagonal_apply]
    by_cases e1 : a = b'
    · subst e1
      simp [conj_cyc hh]
    · simp [e1, ne_cyc par hσ hh e1]
  have hdet : (F.R 1 0 h).val.det = (W h).val.det := by
    rw [hX h hhK, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  rw [hdet, hd, Matrix.det_diagonal]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hval 1 (one_pow _) _ (conj_cyc (s := σ i) hh)
  simpa using this

theorem det_c (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u) {L : Fld} {c : Qb} (fL : FiniteDimensional ℚ L)
    (hK : K0 N n u ≤ L) (hc : c ∈ L) (hc0 : c ≠ 0) {g : G} (hg : g ∈ Gal L) :
    (F.R c 0 g).val.det = (F.R 1 0 g).val.det := by
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  obtain ⟨X, hX⟩ := F.v0c L c γ fL hK hc hγ hc0
  have hgK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have gc : g c = c := mem_Gal.1 hg c hc
  have hγ0 : γ ≠ 0 := fun h => hc0 (by rw [← hγ, h, zero_pow hN.ne'])
  set z := γ / g γ with hz
  have zN : z ^ N = 1 := by
    rw [hz, div_pow, ← map_pow, hγ, gc, div_self hc0]
  have one : (1 : G) ∈ Gal (K0 N n u) := one_mem _
  have e1 : F.V0 g z = F.V0 1 z * F.R 1 0 g := by
    have := F.v0mul 1 g z 1 one hgK zN (one_pow _)
    rw [one_mul, map_one, mul_one] at this
    rw [this, F.v0R g hgK]
  obtain ⟨e, -, he⟩ := F.v0z
  have d1 : (F.V0 1 z).val.det = 1 := by
    apply Subtype.val_injective
    have h1 : ((gn (F.V0 1 z)).val).det = (((F.V0 1 z).val.det : Ol p) : Ql p) := by
      have := RingHom.map_det (algebraMap (Ol p) (Ql p)) (F.V0 1 z).val
      exact this.symm
    have h2 := he z zN
    rw [← h1.trans rfl, h2, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i : Fin n, e * (u : ZMod N) ^ i.val = 0 := by
      rw [← Finset.mul_sum, sum_t par (fun i : Fin n => (u : ZMod N) ^ i.val)
        (fun i => ⟨i.val, i.2, rfl⟩) (fun a b h => by
          have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
          have hb : b.val < orderOf (u : ZMod N) := by rw [par.ord]; exact b.2
          exact Fin.ext (pow_injOn_Iio_orderOf ha hb h)), mul_zero]
    haveI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨d, hd⟩ := val_sum Finset.univ _ hs
    rw [hd, pow_mul, ← map_pow, zN, map_one, one_pow]
    rfl
  have hx : F.R c 0 g = X * F.V0 g z * X⁻¹ := hX g hg
  rw [hx, e1, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, d1, one_mul,
    mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

variable {K : Fld}

lemma ex_i (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) :
    ∃ i : Fin n, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  obtain ⟨a, ⟨j, hj, e⟩, ha⟩ := DworkFamily.DworkGeometryAllRanks.CyclotomicTraceField.k0a N n u par g (Gal_anti hK0 hg)
  exact ⟨⟨j, hj⟩, e ▸ ha⟩

lemma pow_n (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) : g ^ n ∈ Gal (K ⊔ cyc N) := by
  have hN : 1 < N := by have := par.three; omega
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  have h1 := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN hi n
  rw [← pow_mul, mul_comm, pow_mul, h5, one_pow] at h1
  exact mem_Gal_sup.2 ⟨pow_mem hg n, DworkFamily.F.RootOfUnityExponent.mem_gal_cyclotomic_of_actsByPow_one hN h1⟩

end DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
open DworkFamily DworkFamily.G.TeichmullerCharacterLift
open DworkFamily.Q.FermatFibreDeterminant (PowersModFinset mem_As GaussSumOfPower fermatTwistedCount_eq_prod_Gs fermatJacobiTwistedCount_smul max_smul nat_smul integralClosureToPadicIntegers coe_jz_eq_algebraMap cop_ne)

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma fin_bij (par : IsDworkParameterAnyRank N n u) [NeZero N] : Function.Bijective (fun k : Fin N => ((k.val : ℕ) : ZMod N)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this

lemma sum_label_eq_zero₃ (par : IsDworkParameterAnyRank N n u) [NeZero N] : ∑ x : ZMod N, lab N n u x = 0 := by
  have h0 : (0 : ZMod N) ∉ PowersModFinset N n u := fun h => zero_not_memPowersMod par (mem_As.1 h)
  have pt : ∀ x : ZMod N, lab N n u x + (if x ∈ insert (0 : ZMod N) (PowersModFinset N n u) then x else 0) = x := fun x => by
    by_cases hx : x ∈ insert (0 : ZMod N) (PowersModFinset N n u)
    · have : x = 0 ∨ MemPowersMod N n u x := by simpa [mem_As] using hx
      simp [hx, lab, this]
    · have : ¬ (x = 0 ∨ MemPowersMod N n u x) := by simpa [mem_As] using hx
      simp [hx, lab, this]
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod N)) = Finset.univ) fun x _ => pt x
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_insert h0, sum_As par, sum_zmod par] at e
  simpa using e

lemma a_ne (par : IsDworkParameterAnyRank N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (x : ZMod N) : lab N n u x + b ≠ 0 := fun h => by
  have h1 : lab N n u x = -b := eq_neg_of_add_eq_zero_left h
  by_cases hx : x = 0 ∨ MemPowersMod N n u x
  · rw [lab, if_pos hx] at h1
    exact zero_not_memPowersMod par (h1 ▸ hb)
  · rw [lab, if_neg hx] at h1
    exact hx (Or.inr (h1 ▸ hb))

lemma a_sum (par : IsDworkParameterAnyRank N n u) [NeZero N] (b : ZMod N) :
    ∑ k : Fin N, (lab N n u ((k.val : ℕ) : ZMod N) + b) = 0 := by
  rw [(fin_bij par).sum_comp (fun x => lab N n u x + b), Finset.sum_add_distrib, sum_label_eq_zero₃ par]
  simp

theorem cl_phi (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) {f : ℕ} (hf : 0 < f) (hq : p ^ f ≡ 1 [MOD N])
    (hev : Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) {P : Ideal Zb} [hP : P.IsMaximal] (hpP : (p : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob (cyc N) P φ) :
    ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) φ⁻¹).val.det := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  haveI : NumberField (cyc N) := { to_finiteDimensional := fC }
  obtain ⟨σ, hσ⟩ := sig par
  obtain ⟨b, hb, hdet⟩ := det_cyc F par hσ
  obtain ⟨p', r, hp', hp'P, hr, hQ⟩ := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_eq_prime_pow (cyc N) P
  have hmod := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_cyclotomic_modEq_one hNP hφ
  set Q := GaloisComparison.qq (cyc N) P with hQd
  obtain ⟨E, iE, fE, θ, ψ, hc, hψ, hθN, hθ, hgs⟩ := fermatTwistedCount_eq_prod_Gs N N P Q p' r hN0 hN0 hNP hp' hp'P hr hQ hmod
  have hpp : p ≠ p' := fun h => hpP (h ▸ hp'P)
  have hcop : (p ^ f).Coprime Q := by
    rw [hQ]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Fact.out : p.Prime) hp').2 hpp)
  have ht : ((p ^ f : ℕ) : E) ≠ 0 := fun h0 =>
    cop_ne hcop h0 (by rw [← hc]; exact Nat.cast_card_eq_zero E)
  have hρ : (Fintype.card E : kl p) ≠ 0 := by
    rw [hc]
    exact cop_ne hcop (by
      rw [Nat.cast_pow, CharP.cast_eq_zero (kl p) p, zero_pow hf.ne'])
  choose t hta ht1 using fun i : Fin n => exists_memPowersMod_left_inv par (a := (u : ZMod N) ^ i.val) ⟨i.val, i.2, rfl⟩
  have hinj : Function.Injective t := fun a c h => by
    have e : (u : ZMod N) ^ a.val = (u : ZMod N) ^ c.val := by
      calc _ = (t c * (u : ZMod N) ^ c.val) * (u : ZMod N) ^ a.val := by rw [ht1, one_mul]
        _ = (t a * (u : ZMod N) ^ a.val) * (u : ZMod N) ^ c.val := by rw [h]; ring
        _ = _ := by rw [ht1, one_mul]
    have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
    have hc' : c.val < orderOf (u : ZMod N) := by rw [par.ord]; exact c.2
    exact Fin.ext (pow_injOn_Iio_orderOf ha hc' e)
  set ρ : Zb →+* kl p := (IsLocalRing.residue (Ol p)).comp (integralClosureToPadicIntegers j) with hρd
  obtain ⟨Num, Den, Z, d0, dq, nq, z0, zp, z1, key⟩ := core (p := p) θ ψ par hψ hθN hθ ρ f hq ht hρ hb t hta hinj
  have one : ∀ i : Fin n, ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ * φ⁻¹ * σ i) : Ol p) : Ql p) =
      j ((-1 : Qb) ^ N * ((Fintype.card E : Qb)⁻¹ *
        ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) := fun i => by
    have hmx := max_smul (P := P) (σ i)⁻¹
    have tr : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr (σ i)⁻¹ (cyc N) (cyc N) := fun g => ⟨fun h => by simpa using conj_cyc (s := σ i) h,
      fun h => by simpa [mul_assoc] using conj_cyc (s := (σ i)⁻¹) h⟩
    have fr : IsFrob (cyc N) ((σ i)⁻¹ • P) ((σ i)⁻¹ * φ * σ i) := (tr.frob).2 (by simpa [mul_assoc] using hφ)
    have hom : ActsOnRootsOfUnityByPow N (σ i)⁻¹ (t i) := DworkFamily.G.DworkFibreRepresentation.actsOnRootsOfUnityByPow_inv (hσ i).2 (by rw [mul_comm]; exact ht1 i) hN1
    have qe : GaloisComparison.qq (cyc N) ((σ i)⁻¹ • P) = Q :=
      DworkFamily.InitialDataFieldChoice.residueCard_smul_eq (fun x h => by simpa using conj_cyc (s := σ i) h)
        (fun x h => by simpa using conj_cyc (s := (σ i)⁻¹) h)
    have := J.frob N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ • P) _ hN0 hpN (by omega)
      (fun k => a_ne par hb _) (a_sum par b) hmx (nat_smul _ hpP) (nat_smul _ hNP) fr
    have e : ((σ i)⁻¹ * φ * σ i)⁻¹ = (σ i)⁻¹ * φ⁻¹ * σ i := by group
    rw [e, qe, fermatJacobiTwistedCount_smul _ N N _ hN1 hNP hom, hgs _ (fun k => by
      intro h0
      exact a_ne par hb _ ((memPowersMod_isUnit par (hta i)).mul_right_eq_zero.1 h0)) (by
        rw [← Finset.mul_sum, a_sum par b, mul_zero]), ← hc] at this
    rw [this]
    simp only [map_mul, map_pow, map_neg, map_one]
  have hd := hdet φ⁻¹ (inv_mem hφ.1)
  have hE : (((F.R 1 0 φ⁻¹).val.det : Ol p) : Ql p) = j (∏ i, (-1 : Qb) ^ N * ((Fintype.card E : Qb)⁻¹ *
      ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) := by
    rw [hd, map_prod]
    exact Finset.prod_congr rfl fun i _ => one i
  have hOl : (F.R 1 0 φ⁻¹).val.det * integralClosureToPadicIntegers j Den ^ n * integralClosureToPadicIntegers j Z = integralClosureToPadicIntegers j Num ^ n := by
    apply Subtype.val_injective
    have := congrArg j key
    rw [map_mul, map_mul, map_pow, map_pow, ← hE] at this
    simpa [coe_jz_eq_algebraMap] using this
  have hres := congrArg (IsLocalRing.residue (Ol p)) hOl
  rw [map_mul, map_mul, map_pow, map_pow, ← red_det] at hres
  have hρ' : ∀ z, IsLocalRing.residue (Ol p) (integralClosureToPadicIntegers j z) = ρ z := fun z => rfl
  rw [hρ', hρ', hρ'] at hres
  obtain ⟨w, wq, wn⟩ : ∃ w : kl p, w ^ (p ^ f) = w ∧ w ^ n = ρ Z := by
    rcases Nat.even_or_odd n with he | ho
    · exact nth_Fp hf z0 zp (dvd_trans ⟨4 * n, by ring⟩ (hev he))
    · exact ⟨1, one_pow _, by rw [z1 ho, map_one, one_pow]⟩
  have w0 : w ≠ 0 := fun h => z0 (by rw [← wn, h, zero_pow par.np.ne_zero])
  refine ⟨ρ Num / (ρ Den * w), by rw [div_pow, mul_pow, dq, nq, wq], ?_⟩
  rw [div_pow, mul_pow, wn, ← hres]
  have d1 := pow_ne_zero n d0
  field_simp

theorem cl_cyc (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u) (hpN : ¬ p ∣ N) {f : ℕ} (hf : 0 < f)
    (hq : p ^ f ≡ 1 [MOD N]) (hev : Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) {h : G} (hh : h ∈ Gal (cyc N)) :
    ∃ y : kl p, y ≠ 0 ∧ y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) h).val.det := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  have rep : IsRep (Gal (cyc N)) (F.R 1 0) := F.rep (cyc N) 1 0 fC (k0_le N n u) (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN0.ne']; exact zero_ne_one)
  obtain ⟨M0, fM, hM0⟩ := exists_ker fC rep
  obtain ⟨P, hP, hOff, -, -, φ, hφ, hx⟩ := cheb (cyc N) (cyc N ⊔ M0) le_sup_left inferInstance h hh
    (insert p N.primeFactors)
  have hpP : (p : Zb) ∉ P := hOff p (Finset.mem_insert_self _ _) Fact.out
  have hNP : (N : Zb) ∉ P := fun hm => by
    obtain ⟨q', hq', hd, hm'⟩ := DworkFamily.CharacterTwistImage.prime_mem hP N hN0 hm
    exact hOff q' (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hq', hd, hN0.ne'⟩)) hq' hm'
  haveI := hP
  obtain ⟨y, hy1, hy2⟩ := cl_phi F par hpN hf hq hev hpP hNP hφ
  have hr := DworkFamily.F.QuadraticStepLemmas.hom_red rep
  have e1 : red (F.R 1 0) h = red (F.R 1 0) φ := by
    have a := hM0 _ (Gal_sup_le_right hx)
    have := hr φ hφ.1 _ a.1
    rw [a.2, mul_one, mul_inv_cancel_left] at this
    exact this
  have e2 : (red (F.R 1 0) φ⁻¹).val.det * (red (F.R 1 0) φ).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← hr _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel]
    have : red (F.R 1 0) 1 = 1 := by
      have := hr 1 (one_mem _) 1 (one_mem _)
      simpa using this
    rw [this]
    simp
  have y0 : y ≠ 0 := fun h0 => by
    rw [← hy2, h0, zero_pow par.np.ne_zero, zero_mul] at e2
    exact zero_ne_one e2
  refine ⟨y⁻¹, inv_ne_zero y0, by rw [inv_pow, hy1], ?_⟩
  rw [e1, inv_pow, hy2]
  exact inv_eq_of_mul_eq_one_right e2

end DworkFamily.DeterminantClassAllRanks.CyclotomicDetClass
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace DworkFamily.DeterminantClassAllRanks

theorem cyclotomicDetIsNthPower_of_chebotarev (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : CyclotomicDetIsNthPower := by
  intro N n u p f _ j J F h par hpN hf hq hev hh
  exact CyclotomicDetClass.cl_cyc cheb F par hpN hf hq hev hh

end DworkFamily.DeterminantClassAllRanks

end
section

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks

theorem modulus_choice_any_rank (hC : CharactersWithLocalConditions.Chebotarev) : ModulusChoiceAnyRank := modulus_choice_of_prime_odd_order hC (existsPrimeOddOrder_of_chebotarev hC)

theorem fermat_det_isNthPower_any_rank (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : FermatDetIsNthPowerAnyRank := fermat_det_isNthPower_of_generator cheb (cyclotomicDetIsNthPower_of_chebotarev cheb) (generator_det_isNthPower_of_gaussSum cheb gaussSumFrobeniusFormula_holds)

theorem subfieldUnitIsNthPowerOfDvd_holds : SubfieldUnitIsNthPowerOfDvd := subfield_unit_isNthPower_of_dvd
theorem geometricDetClassTrivialAnyRank_holds : GeometricDetClassTrivialAnyRank := geometric_detClass_trivial_any_rank

end DworkFamily.DeterminantClassAllRanks

end
end

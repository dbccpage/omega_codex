import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F

def ExistsPrimeOddOrder : Prop := ∀ n p W : ℕ, 0 < n → p.Prime → p ≠ 2 → ¬ p ∣ n →
  ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ n ∣ e - 1 ∧ Odd (orderOf (p : ZMod e)) ∧ (orderOf (p : ZMod e)).Coprime n

def CyclotomicDetIsNthPower : Prop := ∀ (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J) (h : G),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → 0 < f → p ^ f ≡ 1 [MOD N] → (Even n → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) →
  h ∈ Gal (cyc N) → ∃ y : kl p, y ≠ 0 ∧ y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) h).val.det

def GaussSumFrobeniusFormula : Prop := ∀ (N n u p f p' r : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] (θ : MulChar F Qb)
  (ψ : AddChar F Qb) (k : Type) [Field k] [CharP k p] (ρ : Zb →+* k) (b : ZMod N),
  IsDworkParameterAnyRank N n u → Nat.Coprime n N → p'.Prime → CharP F p' → 0 < r → Fintype.card F = (p' ^ r) ^ n →
  p' ^ r ≡ u [MOD N] → ψ.IsPrimitive → (∀ c : ℕ, θ ^ c = 1 ↔ N ∣ c) → (∀ y : F, y ≠ 0 → θ y ^ N = 1) →
  p ^ f ≡ 1 [MOD N] → ((p ^ f : ℕ) : F) ≠ 0 → (Fintype.card F : k) ≠ 0 →
  (∀ z : k, z ≠ 0 → (z ^ p = z ∨ z ^ (4 * n * N) = 1) → ∃ y : k, y ^ (p ^ f) = y ∧ y ^ n = z) →
  MemPowersMod N n u (-b) →
  ∃ Num Den Z : Zb, ρ Den ≠ 0 ∧ ρ Den ^ (p ^ f) = ρ Den ∧ ρ Num ^ (p ^ f) = ρ Num ∧
    (∃ y : k, y ^ (p ^ f) = y ∧ y ^ n = ρ Z) ∧
    ((-1 : Qb) ^ N * ((Fintype.card F : Qb)⁻¹ *
        ∏ x : Fin N, DworkFamily.Q.FermatFibreDeterminant.GaussSumOfPower θ ψ (lab N n u ((x.val : ℕ) : ZMod N) + b))) * algebraMap Zb Qb Den ^ n =
      algebraMap Zb Qb Num ^ n * algebraMap Zb Qb Z

def GeneratorDetIsNthPower : Prop := ∀ (N n u p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1 →
  ∃ σ : G, σ ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N σ (u : ZMod N) ∧
    ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) σ).val.det
end DworkFamily.DeterminantClassAllRanks
end
end
section

open scoped Classical
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GaussSumRationality
open DworkFamily DworkFamily.Q.FermatFibreDeterminant

variable {N n u : ℕ}

lemma u_pow (par : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _

lemma memPowersMod_mul_of_parX (par : IsDworkParameterAnyRank N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) : MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  exact ⟨(i + j) % n, Nat.mod_lt _ par.np.pos, by rw [← pow_add, pow_eq_pow_mod _ (u_pow par)]⟩

lemma memPowersMod_exists_left_inv (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : ∃ b, MemPowersMod N n u b ∧ b * a = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ par.np.pos, rfl⟩, ?_⟩
  rw [← pow_eq_pow_mod _ (u_pow par), ← pow_add, Nat.sub_add_cancel hi.le, u_pow par]

lemma isUnit_of_memPowersMod₄ (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : IsUnit a := by
  obtain ⟨b, -, h⟩ := memPowersMod_exists_left_inv par ha
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)

lemma not_memPowersMod_zero₂ (par : IsDworkParameterAnyRank N n u) : ¬ MemPowersMod N n u (0 : ZMod N) := fun h => by
  haveI : Fact (1 < N) := ⟨by have := par.three; omega⟩
  exact not_isUnit_zero (isUnit_of_memPowersMod₄ par h)

lemma inv_of (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : MemPowersMod N n u a⁻¹ ∧ a * a⁻¹ = 1 := by
  obtain ⟨b, hb, e⟩ := memPowersMod_exists_left_inv par ha
  have h1 : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a (isUnit_of_memPowersMod₄ par ha)
  have : a⁻¹ = b := by
    calc a⁻¹ = (b * a) * a⁻¹ := by rw [e, one_mul]
      _ = b := by rw [mul_assoc, h1, mul_one]
  exact ⟨this ▸ hb, h1⟩

lemma card_As (par : IsDworkParameterAnyRank N n u) : (PowersModFinset N n u).card = n := by
  rw [PowersModFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' : i < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hi
  have hj' : j < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hj
  exact pow_injOn_Iio_orderOf hi' hj' h

section
variable {L : Type} [Field L] (Gs : ZMod N → L) [NeZero N]

lemma prod_fin (f : ZMod N → L) : ∏ k : Fin N, f ((k.val : ℕ) : ZMod N) = ∏ x : ZMod N, f x := by
  have hb : Function.Bijective (fun k : Fin N => ((k.val : ℕ) : ZMod N)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact hb.prod_comp f

lemma prod_c (par : IsDworkParameterAnyRank N n u) (hG : ∀ x, Gs x ≠ 0) (c : ZMod N) :
    (∏ x : ZMod N, Gs (lab N n u x + c)) * ∏ a ∈ PowersModFinset N n u, Gs (a + c) = (∏ x : ZMod N, Gs x) * Gs c ^ n := by
  have h0 : (0 : ZMod N) ∉ PowersModFinset N n u := fun h => not_memPowersMod_zero₂ par (mem_As.1 h)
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
end

section grp
variable {C : Type} [CommGroup C] [NeZero N]

lemma grp_T (par : IsDworkParameterAnyRank N n u) (g : ZMod N → C) (h0 : g 0 = 1) (hp : ∀ x, x ≠ 0 → g x * g (-x) = 1) :
    ∏ x, g x = 1 := by
  have h2 : IsUnit ((2 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 par.odd)
  refine Finset.prod_involution (fun x _ => -x) (fun x _ => ?_) (fun x _ h => ?_)
    (fun _ _ => Finset.mem_univ _) (fun x _ => neg_neg x)
  · by_cases hx : x = 0
    · simp [hx, h0]
    · exact hp x hx
  · intro e
    apply h
    have : x = 0 := (h2.mul_right_eq_zero).1 (by push_cast; linear_combination -e)
    rw [this, h0]

lemma grp_W (par : IsDworkParameterAnyRank N n u) (g : ZMod N → C) (h0 : g 0 = 1) (hp : ∀ x, x ≠ 0 → g x * g (-x) = 1)
    (horb : ∀ x, g ((u : ZMod N) * x) = g x)
    (hfix : ∀ a, MemPowersMod N n u a → a ≠ 1 → a * a = 1 → g (a - 1) = 1) {b : ZMod N} (hb : MemPowersMod N n u (-b)) :
    ∏ a ∈ PowersModFinset N n u, g (a + b) = 1 := by
  have hA : ∀ t, MemPowersMod N n u t → ∀ x, g (t * x) = g x := by
    rintro t ⟨j, -, rfl⟩ x
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, horb, ih]
  obtain ⟨hd, e⟩ := inv_of par hb
  have step1 : ∏ a ∈ PowersModFinset N n u, g (a + b) = ∏ a ∈ PowersModFinset N n u, g (a - 1) := by
    refine Finset.prod_nbij' (fun a => (-b)⁻¹ * a) (fun a => (-b) * a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_As.2 (memPowersMod_mul_of_parX par hd (mem_As.1 ha))
    · intro a ha
      exact mem_As.2 (memPowersMod_mul_of_parX par hb (mem_As.1 ha))
    · intro a _
      show (-b) * ((-b)⁻¹ * a) = a
      rw [← mul_assoc, e, one_mul]
    · intro a _
      show (-b)⁻¹ * ((-b) * a) = a
      rw [← mul_assoc, mul_comm (-b)⁻¹, e, one_mul]
    · intro a _
      have : (-b)⁻¹ * a - 1 = (-b)⁻¹ * (a + b) := by linear_combination e
      show g (a + b) = g ((-b)⁻¹ * a - 1)
      rw [this, hA _ hd]
  rw [step1]
  have hinv : ∀ a, MemPowersMod N n u a → (a⁻¹)⁻¹ = a := fun a ha => by
    obtain ⟨h1, h2⟩ := inv_of par ha
    obtain ⟨-, h3⟩ := inv_of par h1
    calc (a⁻¹)⁻¹ = (a * a⁻¹) * (a⁻¹)⁻¹ := by rw [h2, one_mul]
      _ = a := by rw [mul_assoc, h3, mul_one]
  refine Finset.prod_involution (fun a _ => a⁻¹) (fun a ha => ?_) (fun a ha h => ?_)
    (fun a ha => mem_As.2 (inv_of par (mem_As.1 ha)).1) (fun a ha => hinv a (mem_As.1 ha))
  · have ha' := mem_As.1 ha
    obtain ⟨h1, h2⟩ := inv_of par ha'
    by_cases h : a = 1
    · have : a⁻¹ = 1 := by
        have h3 := h2
        rw [h, one_mul] at h3
        rw [h]
        exact h3
      show g (a - 1) * g (a⁻¹ - 1) = 1
      rw [this, h, sub_self, h0, one_mul]
    · have hw : a - 1 ≠ 0 := sub_ne_zero.2 h
      have : a⁻¹ - 1 = a⁻¹ * (-(a - 1)) := by linear_combination h2
      show g (a - 1) * g (a⁻¹ - 1) = 1
      rw [this, hA _ h1]
      exact hp _ hw
  · intro e2
    have ha' := mem_As.1 ha
    obtain ⟨h1, h2⟩ := inv_of par ha'
    rw [e2] at h2
    by_cases h3 : a = 1
    · apply h
      rw [h3, sub_self, h0]
    · exact h (hfix a ha' h3 h2)
end grp

section
variable {L : Type} [Field L]

def Sg (q : L) (hq : q ≠ 0) (M : ℕ) : Subgroup Lˣ where
  carrier := {x | ∃ (ζ : L) (a c : ℕ), ζ ^ M = 1 ∧ (x : L) * q ^ c = ζ * q ^ a}
  one_mem' := ⟨1, 0, 0, one_pow _, by simp⟩
  mul_mem' := by
    rintro x y ⟨ζ, a, c, h, e⟩ ⟨ζ', a', c', h', e'⟩
    refine ⟨ζ * ζ', a + a', c + c', by rw [mul_pow, h, h', one_mul], ?_⟩
    simp only [Units.val_mul, pow_add]
    linear_combination ((y : L) * q ^ c') * e + (ζ * q ^ a) * e'
  inv_mem' := by
    rintro x ⟨ζ, a, c, h, e⟩
    have hx : (x : L) ≠ 0 := x.ne_zero
    have hz : ζ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e
      exact mul_ne_zero hx (pow_ne_zero _ hq) e
    refine ⟨ζ⁻¹, c, a, by rw [inv_pow, h, inv_one], ?_⟩
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination -e

variable [NeZero N]

lemma orbA (G : ZMod N → L) (horb : ∀ x, ∃ ω : L, ω ^ N = 1 ∧ G ((u : ZMod N) * x) = ω * G x) {t : ZMod N}
    (ht : MemPowersMod N n u t) (x : ZMod N) : ∃ ω : L, ω ^ N = 1 ∧ G (t * x) = ω * G x := by
  obtain ⟨j, -, rfl⟩ := ht
  induction j with
  | zero => exact ⟨1, one_pow _, by simp⟩
  | succ j ih =>
    obtain ⟨ω, h1, e⟩ := ih
    obtain ⟨ω', h2, e'⟩ := horb ((u : ZMod N) ^ j * x)
    refine ⟨ω' * ω, by rw [mul_pow, h1, h2, one_mul], ?_⟩
    rw [pow_succ', mul_assoc, e', e, mul_assoc]

lemma fix_G (par : IsDworkParameterAnyRank N n u) (G : ZMod N → L) (q : L) (hq : q ≠ 0) (hG : ∀ x, G x ≠ 0)
    (hpair : ∀ x, x ≠ 0 → G x * G (-x) = q ^ n ∨ G x * G (-x) = -q ^ n)
    (horb : ∀ x, ∃ ω : L, ω ^ N = 1 ∧ G ((u : ZMod N) * x) = ω * G x) {a : ZMod N}
    (ha : MemPowersMod N n u a) (h1 : a ≠ 1) (h2 : a * a = 1) : ∃ (ζ : L) (m : ℕ), ζ ^ (4 * N) = 1 ∧ G (a - 1) = ζ * q ^ m := by
  have hev : Even n := by
    obtain ⟨j, hj, rfl⟩ := ha
    by_contra ho
    have ho' : Odd n := Nat.not_even_iff_odd.1 ho
    have hd : n ∣ 2 * j := by
      rw [← par.ord]
      apply orderOf_dvd_of_pow_eq_one
      rw [two_mul, pow_add, h2]
    have hd2 : n ∣ j := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 ho') hd)
    have : j = 0 := Nat.eq_zero_of_dvd_of_lt hd2 hj
    exact h1 (by rw [this, pow_zero])
  obtain ⟨m, hm⟩ := hev
  obtain ⟨k, hk⟩ := par.odd
  have hw : a - 1 ≠ 0 := sub_ne_zero.2 h1
  obtain ⟨ω, hω, e⟩ := orbA G horb ha (a - 1)
  have e1 : a * (a - 1) = -(a - 1) := by linear_combination h2
  rw [e1] at e
  set w := a - 1
  set τ := ω ^ (k + 1) with hτ
  have hτ2 : τ * τ = ω := by
    rw [hτ, ← pow_add]
    have : k + 1 + (k + 1) = N + 1 := by omega
    rw [this, pow_succ, hω, one_mul]
  have hτN : τ ^ N = 1 := by rw [hτ, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hτ0 : τ ≠ 0 := fun h => by
    rw [h, zero_pow (by have := par.three; omega)] at hτN
    exact zero_ne_one hτN
  have hqm : q ^ m ≠ 0 := pow_ne_zero _ hq
  set v := G w * τ / q ^ m with hv
  have hv4 : v ^ 4 = 1 := by
    have hsq : v * v = 1 ∨ v * v = -1 := by
      have : v * v = (G w * G (-w)) / (q ^ m * q ^ m) := by
        rw [e, hv, ← hτ2]
        field_simp
      rw [this]
      rcases hpair w hw with h | h <;> rw [h, hm, pow_add]
      · left
        field_simp
      · right
        field_simp
    rcases hsq with h | h
    · calc v ^ 4 = (v * v) * (v * v) := by ring
        _ = 1 := by rw [h]; ring
    · calc v ^ 4 = (v * v) * (v * v) := by ring
        _ = 1 := by rw [h]; ring
  refine ⟨v / τ, m, ?_, ?_⟩
  · rw [div_pow, pow_mul, hv4, one_pow, mul_comm, pow_mul, hτN, one_pow, div_one]
  · rw [hv]
    field_simp

theorem abs_main (par : IsDworkParameterAnyRank N n u) (G : ZMod N → L) (q : L) (hq : q ≠ 0) (h0 : G 0 = -1)
    (hpair : ∀ x, x ≠ 0 → G x * G (-x) = q ^ n ∨ G x * G (-x) = -q ^ n)
    (horb : ∀ x, ∃ ω : L, ω ^ N = 1 ∧ G ((u : ZMod N) * x) = ω * G x) {b : ZMod N} (hb : MemPowersMod N n u (-b)) :
    (∀ x, G x ≠ 0) ∧ ∃ (ζ : L) (a c : ℕ), ζ ^ (4 * N) = 1 ∧
      (∏ x, G x) * q ^ c = ζ * q ^ a * ∏ a ∈ PowersModFinset N n u, G (a + b) := by
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have hG : ∀ x, G x ≠ 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx, h0]
      simp
    · intro h
      rcases hpair x hx with e | e <;> rw [h, zero_mul] at e
      · exact hqn e.symm
      · exact hqn (neg_eq_zero.1 e.symm)
  refine ⟨hG, ?_⟩
  let U : ZMod N → Lˣ := fun x => Units.mk0 (G x) (hG x)
  have hU : ∀ x, (U x : L) = G x := fun x => rfl
  let S := Sg q hq (4 * N)
  let π : Lˣ →* Lˣ ⧸ S := QuotientGroup.mk' S
  have hπ : ∀ x, π x = 1 ↔ x ∈ S := fun x => QuotientGroup.eq_one_iff x
  have hS4 : ∀ ζ : L, ζ ^ 4 = 1 → ζ ^ (4 * N) = 1 := fun ζ h => by rw [pow_mul, h, one_pow]
  have g0 : π (U 0) = 1 := (hπ _).2 ⟨-1, 0, 0, hS4 _ (by norm_num), by simp [hU, h0]⟩
  have gp : ∀ x, x ≠ 0 → π (U x) * π (U (-x)) = 1 := fun x hx => by
    rw [← map_mul, hπ]
    rcases hpair x hx with e | e
    · exact ⟨1, n, 0, one_pow _, by simp [hU, e]⟩
    · exact ⟨-1, n, 0, hS4 _ (by norm_num), by simp [hU, e]⟩
  have go : ∀ x, π (U ((u : ZMod N) * x)) = π (U x) := fun x => by
    obtain ⟨ω, h1, e⟩ := horb x
    have hω : ω ≠ 0 := fun h => by
      rw [h, zero_mul] at e
      exact hG _ e
    have : π (U ((u : ZMod N) * x) * (U x)⁻¹) = 1 := (hπ _).2 ⟨ω, 0, 0, by
        rw [mul_comm, pow_mul, h1, one_pow], by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, hU, e, pow_zero, mul_one]
        have := hG x
        field_simp⟩
    rw [map_mul, map_inv] at this
    exact mul_inv_eq_one.1 this
  have gf : ∀ a, MemPowersMod N n u a → a ≠ 1 → a * a = 1 → π (U (a - 1)) = 1 := fun a ha h1 h2 => by
    obtain ⟨ζ, m, hζ, e⟩ := fix_G par G q hq hG hpair horb ha h1 h2
    exact (hπ _).2 ⟨ζ, m, 0, hζ, by simp [hU, e]⟩
  have hT := grp_T par (fun x => π (U x)) g0 gp
  have hW := grp_W par (fun x => π (U x)) g0 gp go gf hb
  rw [← map_prod, hπ] at hT hW
  obtain ⟨ζ, a, c, h, e⟩ := hT
  obtain ⟨ζ', a', c', h', e'⟩ := hW
  simp only [Units.coe_prod, hU] at e e'
  have hz : ζ' ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at e'
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => hG _) (pow_ne_zero _ hq) e'
  refine ⟨ζ * ζ'⁻¹, a + c', c + a', by rw [mul_pow, inv_pow, h, h', inv_one, one_mul], ?_⟩
  rw [pow_add, pow_add]
  field_simp
  linear_combination (ζ' * q ^ a' * q^0) * e - (ζ * q ^ a) * e'
end
end DworkFamily.DeterminantClassAllRanks.GaussSumRationality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GaussSumRationality
open DworkFamily DworkFamily.Q.FermatFibreDeterminant DworkFamily.G.TeichmullerCharacterLift

variable {F : Type} [Field F] [Fintype F]

lemma surj_shift (ψ : AddChar F Qb) (hψ : ψ.IsPrimitive) (φ : AddChar F Qb) : ∃ c : F, φ = ψ.mulShift c := by
  have inj := AddChar.to_mulShift_inj_of_isPrimitive hψ
  have li : LinearIndependent Qb ((fun f : Multiplicative F →* Qb => (f : Multiplicative F → Qb)) ∘
      (AddChar.toMonoidHomEquiv : AddChar F Qb → (Multiplicative F →* Qb))) :=
    (linearIndependent_monoidHom (Multiplicative F) Qb).comp _ AddChar.toMonoidHomEquiv.injective
  have : Finite (AddChar F Qb) := li.finite
  have : Fintype (AddChar F Qb) := Fintype.ofFinite _
  have hle : Fintype.card (AddChar F Qb) ≤ Fintype.card F := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_multiplicative] using li.fintype_card_le_finrank
  have hb : Function.Bijective (AddChar.mulShift ψ) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, le_antisymm (Fintype.card_le_of_injective _ inj) hle⟩
  obtain ⟨c, hc⟩ := hb.2 φ
  exact ⟨c, hc.symm⟩

section
variable {p' r : ℕ} [Fact p'.Prime] [CharP F p']

def Fr (F : Type) [Field F] [Fintype F] (p' r : ℕ) [Fact p'.Prime] [CharP F p'] : F ≃+* F :=
  RingEquiv.ofBijective (iterateFrobenius F p' r)
    (Finite.injective_iff_bijective.1 (iterateFrobenius F p' r).injective)

lemma Fr_apply (y : F) : Fr F p' r y = y ^ (p' ^ r) := iterateFrobenius_def p' r y

def addCharCompFrobeniusSymm (ψ : AddChar F Qb) (p' r : ℕ) [Fact p'.Prime] [CharP F p'] : AddChar F Qb where
  toFun z := ψ ((Fr F p' r).symm z)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [map_add, AddChar.map_add_eq_mul]

lemma gaussSum_pow_char_pow (χ : MulChar F Qb) (ψ : AddChar F Qb) :
    gaussSum (χ ^ (p' ^ r)) ψ = gaussSum χ (addCharCompFrobeniusSymm ψ p' r) := by
  have hQ : p' ^ r ≠ 0 := pow_ne_zero _ (Fact.out : p'.Prime).ne_zero
  rw [gaussSum, gaussSum]
  refine Fintype.sum_equiv (Fr F p' r).toEquiv _ _ fun y => ?_
  show (χ ^ (p' ^ r)) y * ψ y = χ (Fr F p' r y) * ψ ((Fr F p' r).symm (Fr F p' r y))
  rw [RingEquiv.symm_apply_apply, Fr_apply, MulChar.pow_apply' χ hQ, map_pow]

lemma Gs_mul_eq_rootOfUnity_mul {N u : ℕ} [NeZero N] (θ : MulChar F Qb) (ψ : AddChar F Qb) (hψ : ψ.IsPrimitive)
    (hN : ∀ c : ℕ, θ ^ c = 1 ↔ N ∣ c) (hθ : ∀ y : F, y ≠ 0 → θ y ^ N = 1) (hQ : p' ^ r ≡ u [MOD N]) (x : ZMod N) :
    ∃ ω : Qb, ω ^ N = 1 ∧ GaussSumOfPower θ ψ ((u : ZMod N) * x) = ω * GaussSumOfPower θ ψ x := by
  obtain ⟨c, hc⟩ := surj_shift ψ hψ (addCharCompFrobeniusSymm ψ p' r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hψ (one_ne_zero (α := F))
    ext y
    have := DFunLike.congr_fun hc (Fr F p' r y)
    simpa [addCharCompFrobeniusSymm, AddChar.mulShift_apply] using this
  have hθN : θ ^ N = 1 := (hN N).2 dvd_rfl
  have hcast : ((p' ^ r : ℕ) : ZMod N) = u := (ZMod.natCast_eq_natCast_iff _ _ _).2 hQ
  have hm : ((u : ZMod N) * x).val ≡ p' ^ r * x.val [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    push_cast at hcast ⊢
    simp [hcast]
  have e1 : θ ^ ((u : ZMod N) * x).val = (θ ^ x.val) ^ (p' ^ r) := by
    have hm' : ((u : ZMod N) * x).val % N = (p' ^ r * x.val) % N := hm
    rw [← pow_mul, mul_comm x.val]
    calc θ ^ ((u : ZMod N) * x).val = θ ^ (((u : ZMod N) * x).val % N) := pow_eq_pow_mod _ hθN
      _ = θ ^ ((p' ^ r * x.val) % N) := by rw [hm']
      _ = _ := (pow_eq_pow_mod _ hθN).symm
  set χ := θ ^ x.val with hχ
  have hχc : χ c ^ N = 1 := by
    rw [hχ, pow_val θ hc0, ← pow_mul, mul_comm, pow_mul, hθ c hc0, one_pow]
  have hχ0 : χ c ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne N)] at hχc
    exact zero_ne_one hχc
  refine ⟨(χ c)⁻¹, by rw [inv_pow, hχc, inv_one], ?_⟩
  have e2 := gaussSum_mulShift χ ψ (Units.mk0 c hc0)
  rw [Units.val_mk0, ← hc, ← gaussSum_pow_char_pow] at e2
  rw [GaussSumOfPower, GaussSumOfPower, e1, ← hχ, ← e2]
  field_simp

lemma theta_one {N : ℕ} (θ : MulChar F Qb) (hθ : ∀ y : F, y ≠ 0 → θ y ^ N = 1)
    (hc : Nat.Coprime (p' ^ r - 1) N) {y : F} (hy : y ≠ 0) (hyQ : y ^ (p' ^ r) = y) : θ y = 1 := by
  have hQ : 1 ≤ p' ^ r := Nat.one_le_pow _ _ (Fact.out : p'.Prime).pos
  have h1 : y ^ (p' ^ r - 1) = 1 := by
    apply mul_right_cancel₀ hy
    rw [← pow_succ, Nat.sub_add_cancel hQ, hyQ, one_mul]
  have h2 : θ y ^ (p' ^ r - 1) = 1 := by rw [← map_pow, h1, map_one]
  have h3 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one (hθ y hy))
  rw [hc] at h3
  exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
end

section
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

lemma exists_integral_Gs_frobenius_fixed {N : ℕ} [NeZero N] (hN1 : 1 < N) (θ : MulChar F Qb) (ψ : AddChar F Qb) (hθ : ∀ y : F, y ≠ 0 → θ y ^ N = 1)
    (ρ : Zb →+* k) (f : ℕ) (hq : p ^ f ≡ 1 [MOD N]) (ht : ((p ^ f : ℕ) : F) ≠ 0) (h1 : θ ((p ^ f : ℕ) : F) = 1)
    (x : ZMod N) : ∃ g : Zb, algebraMap Zb Qb g = GaussSumOfPower θ ψ x ∧ ρ g ^ (p ^ f) = ρ g := by
  have hint : ∀ (c : ℕ) (y : F), IsIntegral ℤ ((θ ^ c) y) := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero]
      exact isIntegral_zero
    · refine int_root (NeZero.pos N) ?_
      rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow]
  have hqq : ∀ (c : ℕ) (y : F), (θ ^ c) y ^ (p ^ f) = (θ ^ c) y := fun c y => by
    by_cases hy : y = 0
    · rw [hy, MulChar.map_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · exact root_q hN1 hq (by rw [pow_val θ hy, ← pow_mul, mul_comm, pow_mul, hθ y hy, one_pow])
  have gint : IsIntegral ℤ (GaussSumOfPower θ ψ x) := IsIntegral.sum _ fun y _ => (hint _ y).mul (psi_int ψ y)
  obtain ⟨g, hg⟩ := int_z gint
  refine ⟨g, hg, ?_⟩
  have := gaussSum_frobenius_congruence (p := p) ρ f (θ ^ x.val) ψ (hint _) (hqq _) ht (g := g) (w := 1) hg
    (by rw [map_one, pow_val θ ht, h1, one_pow])
  rwa [map_one, one_mul] at this
end
end DworkFamily.DeterminantClassAllRanks.GaussSumRationality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open DworkFamily DworkFamily.Q.FermatFibreDeterminant DworkFamily.G.TeichmullerCharacterLift DworkFamily.DeterminantClassAllRanks.GaussSumRationality

theorem gaussSumFrobeniusFormula_holds : GaussSumFrobeniusFormula := by
  intro N n u p f p' r _ F _ _ θ ψ k _ _ ρ b par _ hp' hchar hr hcard hQu hψ hN hθ hq ht hρ hk hb
  have : Fact p'.Prime := ⟨hp'⟩
  have hN1 : 1 < N := by have := par.three; omega
  have : NeZero N := ⟨by omega⟩
  have hQ1 : 1 ≤ p' ^ r := Nat.one_le_pow _ _ hp'.pos
  have hcop : Nat.Coprime (p' ^ r - 1) N := by
    apply (ZMod.isUnit_iff_coprime _ _).1
    have hcast : ((p' ^ r : ℕ) : ZMod N) = u := (ZMod.natCast_eq_natCast_iff _ _ _).2 hQu
    have : ((p' ^ r - 1 : ℕ) : ZMod N) = -((1 : ZMod N) - (u : ZMod N)) := by
      rw [Nat.cast_sub hQ1, hcast]
      push_cast
      ring
    rw [this]
    exact par.unit1.neg
  have h1 : θ ((p ^ f : ℕ) : F) = 1 := theta_one (p' := p') (r := r) θ hθ hcop ht (nat_frob r _)
  set Q : Qb := ((p' ^ r : ℕ) : Qb) with hQ
  have hQ0 : Q ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp'.ne_zero)
  have hcQ : (Fintype.card F : Qb) = Q ^ n := by rw [hcard, hQ]; push_cast; rfl
  obtain ⟨hG, ζ, a, c, hζ, E⟩ := abs_main par (fun x : ZMod N => GaussSumOfPower θ ψ x) Q hQ0 (Gs_zero_eq_neg_one θ ψ hψ)
    (fun x hx => by rw [← hcQ]; exact Gs_mul_Gs_neg_eq_card_or_neg_card θ ψ hψ hN hx)
    (fun x => Gs_mul_eq_rootOfUnity_mul (p' := p') (r := r) θ ψ hψ hN hθ hQu x) hb
  have hP := prod_c (fun x : ZMod N => GaussSumOfPower θ ψ x) par hG b
  obtain ⟨g, hg, hgr⟩ := exists_integral_Gs_frobenius_fixed (p := p) hN1 θ ψ hθ ρ f hq ht h1 b
  obtain ⟨ζz, hζz⟩ := int_z (int_root (by omega : 0 < 4 * N) hζ)
  have ζ1 : ζz ^ (4 * N) = 1 := inj_z (by rw [map_pow, hζz, hζ, map_one])
  set Qz : Zb := ((p' ^ r : ℕ) : Zb) with hQz
  have hQzQ : algebraMap Zb Qb Qz = Q := by rw [hQz, map_natCast]
  have hρQ : ρ Qz = ((p' ^ r : ℕ) : k) := by rw [hQz, map_natCast]
  have hρ0 : ρ Qz ≠ 0 := fun h => hρ (by rw [hcard, Nat.cast_pow, ← hρQ, h, zero_pow par.np.ne_zero])
  have hQf : ρ Qz ^ (p ^ f) = ρ Qz := by rw [hρQ]; exact nat_frob f _
  set w : Zb := -ζz with hw
  have hwN : ρ w ^ (4 * n * N) = 1 := by
    have e1 : w ^ (4 * N) = 1 := by
      rw [hw, Even.neg_pow ⟨2 * N, by ring⟩, ζ1]
    rw [← map_pow, show 4 * n * N = 4 * N * n by ring, pow_mul, e1, one_pow, map_one]
  have hw0 : ρ w ≠ 0 := fun h => by
    have hne : 4 * n * N ≠ 0 := by
      have := par.np.pos
      positivity
    rw [h, zero_pow hne] at hwN
    exact zero_ne_one hwN
  obtain ⟨y1, y1f, y1n⟩ := hk (ρ w) hw0 (Or.inr hwN)
  obtain ⟨y2, y2f, y2n⟩ := hk (ρ Qz) hρ0 (Or.inl (by
    rw [hρQ]
    simpa using nat_frob (k := k) (p := p) 1 (p' ^ r)))
  set e := a + c * (n - 1) with he
  refine ⟨g, Qz ^ (c + 1), w * Qz ^ e, ?_, ?_, hgr, ⟨y1 * y2 ^ e, ?_, ?_⟩, ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ hρ0
  · rw [map_pow, ← pow_mul, mul_comm, pow_mul, hQf]
  · rw [mul_pow, ← pow_mul, mul_comm e, pow_mul, y2f, y1f]
  · rw [mul_pow, ← pow_mul, mul_comm e, pow_mul, y1n, y2n, map_mul, map_pow]
  · have hW : ∏ a ∈ PowersModFinset N n u, GaussSumOfPower θ ψ (a + b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hG _
    have hfin := prod_fin (fun x : ZMod N => GaussSumOfPower θ ψ (lab N n u x + b))
    have key : (∏ x : ZMod N, GaussSumOfPower θ ψ (lab N n u x + b)) * Q ^ c = ζ * Q ^ a * GaussSumOfPower θ ψ b ^ n := by
      apply mul_right_cancel₀ hW
      linear_combination (Q ^ c) * hP + (GaussSumOfPower θ ψ b ^ n) * E
    have hDen : (Q ^ (c + 1)) ^ n = Q ^ n * Q ^ c * Q ^ (c * (n - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
      subst hd
      simp only [Nat.add_sub_cancel]
      ring
    have hi := inv_mul_cancel₀ (pow_ne_zero n hQ0)
    rw [hfin, hcQ, par.odd.neg_one_pow, map_pow, map_mul, map_pow, hQzQ, hg, hw, map_neg, hζz, hDen, he, pow_add]
    linear_combination (-(∏ x : ZMod N, GaussSumOfPower θ ψ (lab N n u x + b)) * Q ^ c * Q ^ (c * (n - 1))) * hi +
      (-Q ^ (c * (n - 1))) * key
end DworkFamily.DeterminantClassAllRanks

end
end

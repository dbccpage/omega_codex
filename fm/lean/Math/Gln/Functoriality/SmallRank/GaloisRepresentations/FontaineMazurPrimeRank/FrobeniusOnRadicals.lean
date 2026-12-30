import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LucasSequences
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.PadicRootsOfUnity
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace DworkFamily.F.FrobeniusOnRadicals
open DworkFamily.F.FrobeniusOrderModulo

lemma pow_eq_one_iff_rootOfUnity_pow_eq_one_of_frobenius {M n p e : ℕ} {a ω : Qb} {σ φ : G} {N : Fld} {P : Ideal Zb} (hM : 0 < M) (hn : 0 < n)
    (ha : a ^ n = p) (hs2 : σ a = ω * a) (hω : ω ^ M = 1) (haN : a ∈ N)
    (he : e.Prime) (hP : P.IsMaximal) (heP : (e : Zb) ∈ P) (hF : IsFrob ⊥ P φ) (hφ : φ⁻¹ * σ ∈ Gal N)
    (heM : ¬ e ∣ M) (hpe : e ≠ p) (hp : p.Prime) :
    ∀ k, e - 1 = n * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1 := by
  have : Fact e.Prime := ⟨he⟩
  have fix : ∀ x ∈ N, σ x = φ x := fun x hx => by
    have e1 : φ⁻¹ (σ x) = x := mem_Gal.1 hφ x hx
    have : φ (φ⁻¹ (σ x)) = σ x := φ.apply_symm_apply _
    rw [← this, e1]
  have ia : IsIntegral ℤ a := by
    refine IsIntegral.of_pow (n := n) hn ?_
    rw [ha]
    exact isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (p : ℤ)) |> fun h => by simpa using h
  have iω : IsIntegral ℤ ω := by
    refine IsIntegral.of_pow (n := M) hM ?_
    rw [hω]
    exact isIntegral_one
  let A : Zb := ⟨a, ia⟩
  let Ω : Zb := ⟨ω, iω⟩
  have cardl := card_bot he hP heP
  have f2 := hF.2 A
  rw [cardl] at f2
  have eA : φ • A = Ω * A := NumberField.RingOfIntegers.ext (by
    change φ a = ω * a
    rw [← fix a haN, hs2])
  have a1 : A ^ n = p := NumberField.RingOfIntegers.ext (by
    change a ^ n = p
    rw [ha])
  have Ω1 : Ω ^ M = 1 := NumberField.RingOfIntegers.ext (by
    change ω ^ M = 1
    exact hω)
  rw [eA] at f2
  intro k hk r
  have : P.IsPrime := hP.isPrime
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  let π : Zb →+* Zb ⧸ P := Ideal.Quotient.mk P
  have y1 : π A ^ n = (p : Zb ⧸ P) := by rw [← map_pow, a1]; simp
  have y2 : π A ^ e = π Ω * π A := by
    have := (Ideal.Quotient.eq_zero_iff_mem).2 f2
    rw [map_sub, map_pow, map_mul] at this
    exact (sub_eq_zero.1 this).symm
  have pn : (p : Zb ⧸ P) ≠ 0 := fun h => by
    have : ((p : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using h
    have d := (int_mem he hP heP p).1 this
    exact hpe ((Nat.prime_dvd_prime_iff_eq he hp).1 (by exact_mod_cast d))
  have y0 : π A ≠ 0 := fun h => by
    rw [h, zero_pow hn.ne'] at y1
    exact pn y1.symm
  have y3 : π A ^ (e - 1) = π Ω := by
    have : π A ^ (e - 1) * π A = π Ω * π A := by
      rw [← pow_succ, Nat.sub_add_cancel he.pos, y2]
    exact mul_right_cancel₀ y0 this
  have q1 : (p : Zb ⧸ P) ^ k = π Ω := by rw [← y1, ← pow_mul, ← hk, y3]
  have br : ∀ j, (p : ZMod e) ^ j = 1 ↔ (p : Zb ⧸ P) ^ j = 1 := fun j => by
    have e' : (Ideal.Quotient.mk P) (((p : ℤ) ^ j - 1 : ℤ) : Zb) = (p : Zb ⧸ P) ^ j - 1 := by simp
    have e1 : (p : Zb ⧸ P) ^ j = 1 ↔ (((p : ℤ) ^ j - 1 : ℤ) : Zb) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, e', sub_eq_zero]
    rw [e1, int_mem he hP heP, ← CharP.intCast_eq_zero_iff (ZMod e) e _]
    push_cast
    rw [sub_eq_zero]
  rw [br, pow_mul, q1, ← map_pow]
  constructor
  · intro h1
    have h2 : Ω ^ r - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      exact sub_eq_zero.2 h1
    have h3 : Ω ^ r = 1 := DworkFamily.StickelbergerRootsOfUnity.root_inj hP heP hM heM
      (by rw [← pow_mul, mul_comm, pow_mul, Ω1, one_pow]) (one_pow _) h2
    exact congrArg (fun x : Zb => (x : Qb)) h3
  · intro h1
    have h3 : Ω ^ r = 1 := NumberField.RingOfIntegers.ext (by
      change ω ^ r = 1
      exact h1)
    rw [h3, map_one]

lemma chebotarev_kummer_cyclotomic_element (hC : CharactersWithLocalConditions.Chebotarev) {M m v p t : ℕ} (W : ℕ) {ζ b b₂ ω : Qb} {σ : G} (hM : 0 < M) (m0 : 0 < m)
    (v0 : 0 < v) (hz : IsPrimitiveRoot ζ M) (hb : b ^ m = p) (hb₂ : b₂ ^ v = p) (hω : ω ^ M = 1)
    (s1 : σ ζ = ζ ^ t) (s2 : σ b₂ = b₂) (s3 : σ b = ω * b) (hp : p.Prime) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) ∧
      (∀ k, e - 1 = v * k → (p : ZMod e) ^ k = 1) := by
  have fz : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have fa : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  have fb : IsIntegral ℚ b₂ := Algebra.IsIntegral.isIntegral b₂
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) := IntermediateField.adjoin.finiteDimensional fz
  have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {b}) := IntermediateField.adjoin.finiteDimensional fa
  have f3 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {b₂}) := IntermediateField.adjoin.finiteDimensional fb
  obtain ⟨N, fN, hle, hnn⟩ := exists_normal
    (IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {b} ⊔ IntermediateField.adjoin ℚ {b₂})
  have hzN : ζ ∈ N := hle (le_sup_of_le_left (le_sup_left (b := IntermediateField.adjoin ℚ {b}))
    (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  have hbN : b ∈ N := hle (le_sup_of_le_left (le_sup_right (a := IntermediateField.adjoin ℚ {ζ}))
    (IntermediateField.mem_adjoin_simple_self ℚ b))
  have hb₂N : b₂ ∈ N := hle (le_sup_right (a := IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {b})
    (IntermediateField.mem_adjoin_simple_self ℚ b₂))
  let W' := W + M + p + t + 2
  obtain ⟨P, hP, hoff, -, φ, hF, hφ⟩ := hC ⊥ N fN ⟨bot_le, fun g _ => hnn g⟩ σ (AutomorphicTensorProduct.mem_Gal_bot σ)
    ((Finset.range W').filter Nat.Prime) (fun q hq => (Finset.mem_filter.1 hq).2)
  obtain ⟨e, he, heP⟩ := exists_prime_under P
  have eW : W' ≤ e := by
    by_contra h
    exact hoff e (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩) heP
  have heM : ¬ e ∣ M := fun h => by
    have := Nat.le_of_dvd hM h
    omega
  have hpe : e ≠ p := by omega
  have pN : (p : Qb) ∈ N := natCast_mem N p
  refine ⟨e, he, by omega, ?_, ?_, ?_⟩
  · exact (frob_data hM one_pos hz (a := (p : Qb)) (by simp) s1 (map_natCast σ p) hzN pN he hP heP hF hφ heM
      (by omega) hpe hp).1
  · exact pow_eq_one_iff_rootOfUnity_pow_eq_one_of_frobenius hM m0 hb s3 hω hbN he hP heP hF hφ heM hpe hp
  · exact (frob_data hM v0 hz hb₂ s1 s2 hzN hb₂N he hP heP hF hφ heM (by omega) hpe hp).2

lemma t_fix (hC : CharactersWithLocalConditions.Chebotarev) {M p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M) (h4 : 4 * p ∣ M)
    (ht : t ≡ 1 [MOD 4 * p]) {ζ w : Qb} {τ : G} (hz : IsPrimitiveRoot ζ M) (hw : w ^ 2 = p) (h1 : τ ζ = ζ ^ t) :
    τ w = w := by
  by_contra hne
  have hm := (pm hw τ).resolve_left hne
  have hev : Even M := (even_iff_two_dvd.2 ((Dvd.intro _ rfl : 4 ∣ 4 * p).trans h4 |> (by norm_num : 2 ∣ 4).trans))
  obtain ⟨e, he, eW, c1, c2, -⟩ := chebotarev_kummer_cyclotomic_element hC (p + 3) (m := 2) (v := 1) (b := w) (b₂ := (p : Qb)) (ω := -1) (σ := τ)
    hM two_pos one_pos hz hw (by simp) hev.neg_one_pow h1 (map_natCast τ p) (by rw [hm]; simp) hp
  have : Fact e.Prime := ⟨he⟩
  have : Fact p.Prime := ⟨hp⟩
  have m1 : e ≡ 1 [MOD 4 * p] := (c1.of_dvd h4).trans ht
  have m2 : e % 4 = 1 := by
    have := m1.of_dvd (Dvd.intro _ rfl : 4 ∣ 4 * p)
    simpa [Nat.ModEq] using this
  have m3 : (e : ZMod p) = 1 := by
    have := m1.of_dvd (Dvd.intro_left _ rfl : p ∣ 4 * p)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 this
  have sq : IsSquare (p : ZMod e) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one m2 hp2).2 (by rw [m3]; exact ⟨1, by simp⟩)
  have p0 : (p : ZMod e) ≠ 0 := fun h => by
    have d := (ZMod.natCast_eq_zero_iff _ _).1 h
    have := (Nat.prime_dvd_prime_iff_eq he hp).1 d
    omega
  have eu := (ZMod.euler_criterion e p0).1 sq
  have k2 : e - 1 = 2 * (e / 2) := by omega
  have := (c2 _ k2 1).1 (by rw [mul_one]; exact eu)
  have h2 : (2 : Qb) = 0 := by
    have e2 : (-1 : Qb) = 1 := by simpa using this
    linear_combination -e2
  exact two_ne_zero h2

lemma exists_galois_primitiveRoot_eq_pow {M t : ℕ} (hM : 0 < M) (ht : t.Coprime M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M) : ∃ τ : G, τ ζ = ζ ^ t := by
  have m1 := (cyclotomic_eq_minpoly_rat hz hM).symm
  have m2 := (cyclotomic_eq_minpoly_rat (hz.pow_of_coprime t ht) hM).symm
  have cj : IsConjRoot ℚ (ζ ^ t) ζ := m2.trans m1.symm
  obtain ⟨τ, hτ⟩ := isConjRoot_iff_exists_algEquiv.1 cj
  exact ⟨τ, hτ⟩

theorem e_odd (hC : CharactersWithLocalConditions.Chebotarev) {M m p t : ℕ} (W : ℕ) {ω : Qb} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 0 < M)
    (hm : Odd m) (hm1 : 1 < m) (hmM : m ∣ M) (h4 : 4 * p ∣ M) (ht : t ≡ 1 [MOD 4 * p]) (hct : t.Coprime M)
    (hω : ω ^ m = 1) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) ∧
      (∀ k, e - 1 = 4 * k → (p : ZMod e) ^ k = 1) := by
  obtain ⟨ζ, hz⟩ := prim_ex hM
  obtain ⟨ι, c, hc⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨b₂, r, r0, hbr, hr, hb₂⟩ := real_root ι (by norm_num : 0 < 4) hp.pos (n := 4)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) (by omega : 0 < m)
  obtain ⟨τ, h1⟩ := exists_galois_primitiveRoot_eq_pow hM hct hz
  have hw : (b₂ ^ 2) ^ 2 = (p : Qb) := by rw [← pow_mul, hb₂]
  obtain ⟨σ₂, g1, g2⟩ := exists_galois_fix_of_fix_sq hp hM hz hc r0 hbr hr hb₂ h1 (t_fix hC hp hp2 hM h4 ht hz hw h1)
  have c4 : Nat.Coprime 4 m := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hm) |> fun h => by simpa using h
  obtain ⟨σ, s1, s2, s3⟩ := comb hm hm1 c4 hp hM hmM ((Dvd.intro _ rfl : 4 ∣ 4 * p).trans h4) hz hb hb₂ hω g1 g2
  obtain ⟨d, rfl⟩ := hmM
  exact chebotarev_kummer_cyclotomic_element hC W hM (by omega) (by norm_num) hz hb hb₂ (by rw [pow_mul, hω, one_pow]) s1 s2 s3 hp

theorem e_any (hC : CharactersWithLocalConditions.Chebotarev) {M m p t : ℕ} (W : ℕ) {ω : Qb} (hp : p.Prime) (hM : 0 < M)
    (hm : Odd m) (hm1 : 1 < m) (hmM : m ∣ M) (hct : t.Coprime M) (hω : ω ^ m = 1) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) := by
  obtain ⟨ζ, hz⟩ := prim_ex hM
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) (by omega : 0 < m)
  obtain ⟨τ, h1⟩ := exists_galois_primitiveRoot_eq_pow hM hct hz
  obtain ⟨σ, s1, s2, s3⟩ := comb (v := 1) (b₂ := (p : Qb)) hm hm1 (by simp) hp hM hmM (one_dvd _) hz hb (by simp) hω h1
    (map_natCast τ p)
  obtain ⟨d, rfl⟩ := hmM
  obtain ⟨e, h1, h2, h3, h4, -⟩ := chebotarev_kummer_cyclotomic_element hC W (v := 1) hM (by omega) one_pos hz hb (by simp)
    (by rw [pow_mul, hω, one_pow]) s1 s2 s3 hp
  exact ⟨e, h1, h2, h3, h4⟩

end DworkFamily.F.FrobeniusOnRadicals
end
end
section
open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
noncomputable section
namespace DworkFamily.Q.KummerCyclotomicElements
open DworkFamily.F.FrobeniusOrderModulo DworkFamily.F.FrobeniusOnRadicals

lemma exists_galois_pow_and_neg_fourth_root {M p t : ℕ} (hp : p.Prime) (hM : 0 < M) {ζ : Qb} (hz : IsPrimitiveRoot ζ M) {ι : Qb →+* ℂ} {c : G}
    (hc : ∀ x, ι (c x) = conj (ι x)) {b : Qb} {r : ℝ} (r0 : 0 < r) (hbr : ι b = r) (hr : r ^ 4 = p) (hb : b ^ 4 = p)
    {τ : G} (h1 : τ ζ = ζ ^ t) (h2 : τ (b ^ 2) = b ^ 2) : ∃ σ : G, σ ζ = ζ ^ t ∧ σ b = -b := by
  obtain ⟨σ₀, g1, g2⟩ := exists_galois_fix_of_fix_sq hp hM hz hc r0 hbr hr hb h1 h2
  set C : Fld := IntermediateField.adjoin ℚ ({ζ, b ^ 2} : Set Qb) with hCdef
  have hN := b_notin hp hM hz hc r0 hbr hr hb
  have wC : b ^ 2 ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have zC : ζ ∈ C := IntermediateField.subset_adjoin ℚ _ (by simp)
  have irr : Irreducible (X ^ 2 - Polynomial.C (⟨b ^ 2, wC⟩ : C)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y hy => hN ?_
    have hy' : (y : Qb) ^ 2 = b ^ 2 := by
      have := congrArg (fun x : C => (x : Qb)) hy
      simpa using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy' with e | e
    · have hy2 := y.2
      rw [e] at hy2
      exact hy2
    · have hy2 := neg_mem y.2
      have e' : -(y : Qb) = b := by rw [e]; simp
      rw [e'] at hy2
      exact hy2
  obtain ⟨h, f1, f2⟩ := fix_of_irr C two_ne_zero irr (x := b) (y := -b) rfl (by simp)
  refine ⟨σ₀ * h, ?_, ?_⟩
  · change σ₀ (h ζ) = ζ ^ t
    rw [f1 _ zC, g1]
  · change σ₀ (h b) = -b
    rw [f2, map_neg, g2]

lemma exists_galois_combining_radical_actions {M m v p t : ℕ} (ε : ℤ) (hm : Odd m) (hm1 : 1 < m) (hvm : v.Coprime m) (hp : p.Prime) (hM : 0 < M)
    (hmM : m ∣ M) (hvM : v ∣ M) {ζ b b₂ ω : Qb} (hz : IsPrimitiveRoot ζ M) (hb : b ^ m = p) (hb₂ : b₂ ^ v = p)
    (hω : ω ^ m = 1) {σ₂ : G} (s1 : σ₂ ζ = ζ ^ t) (s2 : σ₂ b₂ = (ε : Qb) * b₂) :
    ∃ σ : G, σ ζ = ζ ^ t ∧ σ b₂ = (ε : Qb) * b₂ ∧ σ b = ω * b := by
  have pc : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have m0 : m ≠ 0 := by omega
  have v0 : v ≠ 0 := by
    rintro rfl
    simp at hvm
    omega
  have b0 : b ≠ 0 := fun e => by
    rw [e, zero_pow m0] at hb
    exact pc hb.symm
  have b20 : b₂ ≠ 0 := fun e => by
    rw [e, zero_pow v0] at hb₂
    exact pc hb₂.symm
  set ρ := σ₂ b / b with hρ
  have ρm : ρ ^ m = 1 := by rw [hρ, div_pow, ← map_pow, hb, map_natCast, div_self pc]
  have ρ0 : ρ ≠ 0 := fun e => by
    rw [e, zero_pow m0] at ρm
    exact zero_ne_one ρm
  set μ := ω / ρ with hμ
  have μm : μ ^ m = 1 := by rw [hμ, div_pow, hω, ρm, div_one]
  obtain ⟨j, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hvm hm1
  have μv : (μ ^ j) ^ v = μ := by
    rw [← pow_mul, mul_comm j v, ← Nat.div_add_mod (v * j) m, hj.2, pow_add, pow_mul, μm, one_pow, one_mul, pow_one]
  set ξ := μ ^ j with hξ
  have ξm : ξ ^ m = 1 := by rw [hξ, ← pow_mul, mul_comm, pow_mul, μm, one_pow]
  obtain ⟨h, f1, f2⟩ := odd_fix hm hp hM hmM hz hb (b' := ξ * b) (by rw [mul_pow, ξm, one_mul, hb])
  have ξK := mem_K hM hmM hz ξm
  have ρK := mem_K hM hmM hz ρm
  set ξ₂ := h b₂ / b₂ with hξ₂
  have ξ₂v : ξ₂ ^ v = 1 := by rw [hξ₂, div_pow, ← map_pow, hb₂, map_natCast, div_self pc]
  have e1 : (h ^ v) b = μ * b := by rw [pw (f1 _ ξK) f2, μv]
  have e2 : (h ^ v) b₂ = b₂ := by
    rw [pw (f1 _ (mem_K hM hvM hz ξ₂v)) (by rw [hξ₂]; field_simp), ξ₂v, one_mul]
  have e3 : ∀ x ∈ IntermediateField.adjoin ℚ {ζ}, (h ^ v) x = x := fun x hx => by
    have := pw (h := h) (x := x) (ξ := 1) (map_one h) (by rw [f1 _ hx, one_mul]) v
    simpa using this
  have zK : ζ ∈ IntermediateField.adjoin ℚ {ζ} := IntermediateField.mem_adjoin_simple_self ℚ ζ
  refine ⟨h ^ v * σ₂, ?_, ?_, ?_⟩
  · change (h ^ v) (σ₂ ζ) = ζ ^ t
    rw [s1, map_pow, e3 _ zK]
  · change (h ^ v) (σ₂ b₂) = (ε : Qb) * b₂
    rw [s2, map_mul, map_intCast, e2]
  · change (h ^ v) (σ₂ b) = ω * b
    have : σ₂ b = ρ * b := by rw [hρ]; field_simp
    rw [this, map_mul, e3 _ ρK, e1, hμ]
    field_simp

lemma core2 (hC : CharactersWithLocalConditions.Chebotarev) {M m v p t : ℕ} (W : ℕ) {ζ b b₂ ω ω₂ : Qb} {σ : G} (hM : 0 < M) (m0 : 0 < m)
    (v0 : 0 < v) (hz : IsPrimitiveRoot ζ M) (hb : b ^ m = p) (hb₂ : b₂ ^ v = p) (hω : ω ^ M = 1) (hω₂ : ω₂ ^ M = 1)
    (s1 : σ ζ = ζ ^ t) (s2 : σ b₂ = ω₂ * b₂) (s3 : σ b = ω * b) (hp : p.Prime) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) ∧
      (∀ k, e - 1 = v * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω₂ ^ r = 1) := by
  have fz : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have fa : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  have fb : IsIntegral ℚ b₂ := Algebra.IsIntegral.isIntegral b₂
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) := IntermediateField.adjoin.finiteDimensional fz
  have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {b}) := IntermediateField.adjoin.finiteDimensional fa
  have f3 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {b₂}) := IntermediateField.adjoin.finiteDimensional fb
  obtain ⟨N, fN, hle, hnn⟩ := exists_normal
    (IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {b} ⊔ IntermediateField.adjoin ℚ {b₂})
  have hzN : ζ ∈ N := hle (le_sup_of_le_left (le_sup_left (b := IntermediateField.adjoin ℚ {b}))
    (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  have hbN : b ∈ N := hle (le_sup_of_le_left (le_sup_right (a := IntermediateField.adjoin ℚ {ζ}))
    (IntermediateField.mem_adjoin_simple_self ℚ b))
  have hb₂N : b₂ ∈ N := hle (le_sup_right (a := IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ {b})
    (IntermediateField.mem_adjoin_simple_self ℚ b₂))
  let W' := W + M + p + t + 2
  obtain ⟨P, hP, hoff, -, φ, hF, hφ⟩ := hC ⊥ N fN ⟨bot_le, fun g _ => hnn g⟩ σ (AutomorphicTensorProduct.mem_Gal_bot σ)
    ((Finset.range W').filter Nat.Prime) (fun q hq => (Finset.mem_filter.1 hq).2)
  obtain ⟨e, he, heP⟩ := exists_prime_under P
  have eW : W' ≤ e := by
    by_contra h
    exact hoff e (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩) heP
  have heM : ¬ e ∣ M := fun h => by
    have := Nat.le_of_dvd hM h
    omega
  have hpe : e ≠ p := by omega
  have pN : (p : Qb) ∈ N := natCast_mem N p
  refine ⟨e, he, by omega, ?_, ?_, ?_⟩
  · exact (frob_data hM one_pos hz (a := (p : Qb)) (by simp) s1 (map_natCast σ p) hzN pN he hP heP hF hφ heM
      (by omega) hpe hp).1
  · exact pow_eq_one_iff_rootOfUnity_pow_eq_one_of_frobenius hM m0 hb s3 hω hbN he hP heP hF hφ heM hpe hp
  · exact pow_eq_one_iff_rootOfUnity_pow_eq_one_of_frobenius hM v0 hb₂ s2 hω₂ hb₂N he hP heP hF hφ heM hpe hp

theorem e_two (hC : CharactersWithLocalConditions.Chebotarev) {M m p t : ℕ} (W : ℕ) {ω : Qb} (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hp : p.Prime)
    (hp2 : p ≠ 2) (hM : 0 < M) (hm : Odd m) (hm1 : 1 < m) (hmM : m ∣ M) (h4 : 4 * p ∣ M) (ht : t ≡ 1 [MOD 4 * p])
    (hct : t.Coprime M) (hω : ω ^ m = 1) :
    ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ e ≡ t [MOD M] ∧
      (∀ k, e - 1 = m * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ ω ^ r = 1) ∧
      (∀ k, e - 1 = 4 * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ (ε : Qb) ^ r = 1) := by
  obtain ⟨ζ, hz⟩ := prim_ex hM
  obtain ⟨ι, c, hc⟩ := TotallyRealModularity.TwoPowerRootsOfUnity.conj_ex
  obtain ⟨b₂, r, r0, hbr, hr, hb₂⟩ := real_root ι (by norm_num : 0 < 4) hp.pos (n := 4)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) (by omega : 0 < m)
  obtain ⟨τ, h1⟩ := exists_galois_primitiveRoot_eq_pow hM hct hz
  have hw : (b₂ ^ 2) ^ 2 = (p : Qb) := by rw [← pow_mul, hb₂]
  have fx := t_fix hC hp hp2 hM h4 ht hz hw h1
  obtain ⟨σ₂, g1, g2⟩ : ∃ σ₂ : G, σ₂ ζ = ζ ^ t ∧ σ₂ b₂ = (ε : Qb) * b₂ := by
    rcases hε with rfl | rfl
    · obtain ⟨σ₂, g1, g2⟩ := exists_galois_fix_of_fix_sq hp hM hz hc r0 hbr hr hb₂ h1 fx
      exact ⟨σ₂, g1, by rw [g2]; simp⟩
    · obtain ⟨σ₂, g1, g2⟩ := exists_galois_pow_and_neg_fourth_root hp hM hz hc r0 hbr hr hb₂ h1 fx
      exact ⟨σ₂, g1, by rw [g2]; simp⟩
  have c4 : Nat.Coprime 4 m := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 hm) |> fun h => by simpa using h
  obtain ⟨σ, s1, s2, s3⟩ := exists_galois_combining_radical_actions ε hm hm1 c4 hp hM hmM ((Dvd.intro _ rfl : 4 ∣ 4 * p).trans h4) hz hb hb₂ hω g1 g2
  have hev : Even M := even_iff_two_dvd.2 (((by norm_num : 2 ∣ 4).trans (Dvd.intro _ rfl : 4 ∣ 4 * p)).trans h4)
  have εM : (ε : Qb) ^ M = 1 := by
    rcases hε with rfl | rfl
    · simp
    · simpa using hev.neg_one_pow
  obtain ⟨d, rfl⟩ := hmM
  exact core2 hC W hM (by omega) (by norm_num) hz hb hb₂ (by rw [pow_mul, hω, one_pow]) εM s1 s2 s3 hp

end DworkFamily.Q.KummerCyclotomicElements
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.Q.KummerCyclotomicElements
open DworkFamily.F.FrobeniusOrderModulo DworkFamily.F.FrobeniusOnRadicals

lemma exists_coprime_three_congruences {m R w : ℕ} (hw : 1 ≤ w) (hm : Odd m) (R0 : 0 < R) (hR : R.Coprime (2 * m)) :
    ∃ t : ℕ, t.Coprime (2 ^ (w + 1) * m ^ 2 * R) ∧ t ≡ 1 + 2 ^ w [MOD 2 ^ (w + 1)] ∧ t ≡ 1 + m [MOD m ^ 2] ∧
      t ≡ R - 1 [MOD R] := by
  have c8 : Nat.Coprime (2 ^ (w + 1)) (m ^ 2) := Nat.Coprime.pow _ 2 (Nat.coprime_two_left.2 hm)
  have c2 : Nat.Coprime (2 ^ (w + 1) * m ^ 2) R := by
    have h2 : R.Coprime 2 := Nat.Coprime.coprime_mul_right_right hR
    have h3 : R.Coprime m := Nat.Coprime.coprime_mul_left_right hR
    exact Nat.Coprime.symm (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2) (Nat.Coprime.pow_right 2 h3))
  obtain ⟨t₁, a1, a2⟩ := Nat.chineseRemainder c8 (1 + 2 ^ w) (1 + m)
  obtain ⟨t, b1, b2⟩ := Nat.chineseRemainder c2 t₁ (R - 1)
  have e1 : t ≡ 1 + 2 ^ w [MOD 2 ^ (w + 1)] := (b1.of_mul_right _).trans a1
  have e2 : t ≡ 1 + m [MOD m ^ 2] := (b1.of_mul_left _).trans a2
  refine ⟨t, ?_, e1, e2, b2⟩
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · rw [Nat.Coprime, e1.gcd_eq]
    refine Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ?_)
    exact Even.one_add ((Nat.even_pow.2 ⟨even_two, by omega⟩))
  · rw [Nat.Coprime, e2.gcd_eq]
    refine Nat.Coprime.pow_right 2 ?_
    simp
  · rw [Nat.Coprime, b2.gcd_eq]
    have : Nat.Coprime R (R - 1) := (Nat.coprime_self_sub_right (by omega)).2 (by simp)
    exact this.symm

lemma k_of {e c d : ℕ} (c0 : 0 < c) (e1 : 1 ≤ e) (h : e ≡ 1 + c [MOD c * d]) :
    ∃ k, e - 1 = c * k ∧ k ≡ 1 [MOD d] := by
  have h1 : e - 1 ≡ c [MOD c * d] := Nat.ModEq.add_left_cancel' 1 (by rwa [Nat.add_sub_cancel' e1])
  obtain ⟨k, hk⟩ : c ∣ e - 1 := (h1.dvd_iff (Dvd.intro _ rfl)).2 dvd_rfl
  refine ⟨k, hk, ?_⟩
  rw [hk] at h1
  exact Nat.ModEq.mul_left_cancel' c0.ne' (by simpa using h1)

lemma two_part {f u x : ℕ} (hx : Odd x) (h1 : f ∣ 2 ^ (u + 1) * x) (h2 : ¬ f ∣ 2 ^ u * x) :
    2 ^ (u + 1) ∣ f ∧ ¬ 2 ^ (u + 2) ∣ f := by
  constructor
  · have c : Nat.Coprime (2 ^ (u + 1)) x := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hx)
    have g := Nat.Coprime.gcd_mul f c
    rw [Nat.gcd_eq_left h1] at g
    obtain ⟨s, hs, hs2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right f (2 ^ (u + 1)))
    rcases Nat.lt_or_ge s (u + 1) with l | l
    · exfalso
      apply h2
      rw [g, hs2]
      exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) (Nat.gcd_dvd_right _ _)
    · have e : s = u + 1 := by omega
      rw [e] at hs2
      rw [← hs2]
      exact Nat.gcd_dvd_left _ _
  · intro h
    have h3 := h.trans h1
    rw [pow_succ 2 (u + 1), Nat.mul_dvd_mul_iff_left (by positivity)] at h3
    exact (Nat.not_even_iff_odd.2 hx) (even_iff_two_dvd.2 h3)

lemma fin_nat {f a' v d k m n A R e : ℕ} (hf : f = a' * d) (hdk : d ∣ k) (ck : k.Coprime m) (ha' : Odd a')
    (h1 : 2 ^ v ∣ f) (h2 : ¬ 2 ^ (v + 1) ∣ f) (hAR : n - 1 = A * R) (hA : ∀ l, l.Prime → l ∣ A → l ∣ 2 * m)
    (hRe : R ∣ e + 1) (hk : e - 1 = m * k) (e1 : 1 ≤ e) :
    2 ^ v * a' ∣ f ∧ ∀ o, o ∣ f → o ∣ n - 1 → o ∣ 2 ^ v * a' := by
  have c2 : Nat.Coprime (2 ^ v) a' := Nat.Coprime.pow_left v (Nat.coprime_two_left.2 ha')
  have d1 : 2 ^ v * a' ∣ f := c2.mul_dvd_of_dvd_of_dvd h1 (hf ▸ Dvd.intro _ rfl)
  refine ⟨d1, ?_⟩
  obtain ⟨c, hc⟩ := d1
  have a0 : 0 < a' := ha'.pos
  have hd : d = 2 ^ v * c := Nat.eq_of_mul_eq_mul_left a0 (by rw [← hf, hc]; ring)
  have codd : ¬ 2 ∣ c := fun ⟨c', hc'⟩ => h2 ⟨a' * c', by rw [hc, hc']; ring⟩
  have dck : c ∣ k := (Dvd.intro_left _ hd.symm).trans hdk
  have cop : Nat.Coprime c (n - 1) := by
    by_contra h
    obtain ⟨q, hq, q1, q2⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
    have hqNeTwo : q ≠ 2 := by
      rintro rfl
      exact codd q1
    have qk := q1.trans dck
    rw [hAR] at q2
    rcases hq.dvd_mul.1 q2 with h | h
    · rcases hq.dvd_mul.1 (hA q hq h) with h' | h'
      · exact hqNeTwo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h')
      · have := Nat.dvd_gcd qk h'
        rw [ck] at this
        exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    · have x1 : q ∣ e + 1 := h.trans hRe
      have x2 : q ∣ e - 1 := hk ▸ qk.mul_left m
      have x3 : q ∣ 2 := (Nat.dvd_add_right x2).1 (by rwa [show e - 1 + 2 = e + 1 by omega])
      exact hqNeTwo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 x3)
  intro o o1 o2
  have co : Nat.Coprime o c := Nat.Coprime.coprime_dvd_left o2 cop.symm
  rw [hc] at o1
  exact co.dvd_of_dvd_mul_right o1

lemma ord_of {K : Type*} [Monoid K] {x : K} {k a' : ℕ} (k0 : k ≠ 0) (h : ∀ r, x ^ (k * r) = 1 ↔ a' ∣ r) :
    ∃ d, orderOf x = a' * d ∧ d ∣ k := by
  have o : orderOf (x ^ k) = a' := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul]; exact (h a').2 dvd_rfl))
    ((h _).1 (by rw [pow_mul]; exact pow_orderOf_eq_one _))
  rw [orderOf_pow' x k0] at o
  refine ⟨Nat.gcd (orderOf x) k, ?_, Nat.gcd_dvd_right _ _⟩
  rw [← o]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm

theorem e3_pre (hC : CharactersWithLocalConditions.Chebotarev) {n p a' w : ℕ} (W : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hn : n.Prime) (hn2 : n ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (ha' : Odd a') (hw : 2 ≤ w) :
    ∃ e m A R k x : ℕ, e.Prime ∧ W ≤ e ∧ n ∣ e - 1 ∧ n - 1 = A * R ∧ (∀ l, l.Prime → l ∣ A → l ∣ 2 * m) ∧ R ∣ e + 1 ∧
      e - 1 = m * k ∧ k.Coprime m ∧ (∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ a' ∣ r) ∧ Odd x ∧ e - 1 = 2 ^ w * x ∧
      (∀ k, e - 1 = 4 * k → ∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ (ε : Qb) ^ r = 1) := by
  have nodd : Odd n := hn.odd_of_ne_two hn2
  have pod : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨m, hmd⟩ : ∃ m, m = n * a' * p := ⟨_, rfl⟩
  have hm : Odd m := hmd ▸ (nodd.mul ha').mul pod
  have m0 : 0 < m := hm.pos
  have dnm : n ∣ m := hmd ▸ Dvd.dvd.mul_right (Dvd.intro _ rfl) p
  have dam : a' ∣ m := hmd ▸ Dvd.dvd.mul_right (Dvd.intro_left _ rfl) p
  have dpm : p ∣ m := hmd ▸ Dvd.intro_left _ rfl
  have hm1 : 1 < m := lt_of_lt_of_le hn.one_lt (Nat.le_of_dvd m0 dnm)
  have n1 : 0 < n - 1 := by
    have := hn.two_le
    omega
  obtain ⟨A, R, hAR, hR, hA⟩ := DworkFamily.F.FrobeniusOnRadicals.split (2 * m) (n - 1) n1
  have R0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with e | e
    · rw [e] at hAR
      simp at hAR
      omega
    · exact e
  obtain ⟨t, ct, t2, tm, tR⟩ := exists_coprime_three_congruences (w := w) (by omega) hm R0 hR
  have M0 : 0 < 2 ^ (w + 1) * m ^ 2 * R := by positivity
  obtain ⟨ω, hω⟩ := prim_ex ha'.pos
  have hωm : ω ^ m = 1 := by
    obtain ⟨d, hd⟩ := dam
    rw [hd, pow_mul, hω.pow_eq_one, one_pow]
  have dmM : m ∣ 2 ^ (w + 1) * m ^ 2 * R := ((dvd_pow_self m two_ne_zero).mul_left _).mul_right R
  have dpm2 : p ∣ m ^ 2 := dpm.trans (dvd_pow_self m two_ne_zero)
  have d4 : 4 ∣ 2 ^ (w + 1) := pow_dvd_pow 2 (by omega : 2 ≤ w + 1)
  have d4' : 4 ∣ 2 ^ w := pow_dvd_pow 2 hw
  have h4 : 4 * p ∣ 2 ^ (w + 1) * m ^ 2 * R := (mul_dvd_mul d4 dpm2).mul_right R
  have c4p : Nat.Coprime 4 p := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 pod)
    simpa using this
  have ht : t ≡ 1 [MOD 4 * p] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul c4p).1 ⟨?_, ?_⟩
    · exact (t2.of_dvd d4).trans ((Nat.modEq_zero_iff_dvd.2 d4').add_left 1)
    · exact (tm.of_dvd dpm2).trans ((Nat.modEq_zero_iff_dvd.2 dpm).add_left 1)
  obtain ⟨e, he, eW, c1, c2, c3⟩ := e_two hC (W + m + 5) ε hε hp hp2 M0 hm hm1 dmM h4 ht ct hωm
  have e2 : e ≡ 1 + 2 ^ w [MOD 2 ^ w * 2] := by
    rw [← pow_succ]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro _ rfl) R)).trans t2
  have em : e ≡ 1 + m [MOD m * m] := by
    rw [← sq]
    exact (c1.of_dvd (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) R)).trans tm
  have eR : R ∣ e + 1 := by
    have := ((c1.of_dvd (Dvd.intro_left _ rfl)).trans tR).add_right 1
    rw [Nat.sub_add_cancel R0] at this
    exact (Nat.modEq_zero_iff_dvd).1 (this.trans (by simp [Nat.ModEq]))
  obtain ⟨k, hk, k1⟩ := k_of m0 (by omega) em
  obtain ⟨x, hx, x1⟩ := k_of (by positivity : 0 < 2 ^ w) (by omega) e2
  refine ⟨e, m, A, R, k, x, he, by omega, ?_, hAR, hA, eR, hk, ?_, ?_, ?_, hx, c3⟩
  · rw [hk]
    exact dnm.mul_right k
  · rw [Nat.Coprime, k1.gcd_eq]
    simp
  · exact fun r => (c2 k hk r).trans (hω.pow_eq_one_iff_dvd r)
  · exact Nat.odd_iff.2 (by simpa [Nat.ModEq] using x1)

theorem e3_ex (hC : CharactersWithLocalConditions.Chebotarev) {n p a : ℕ} (W : ℕ) (hn : n.Prime) (hn2 : n ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (a0 : 0 < a) : ∃ e : ℕ, e.Prime ∧ W ≤ e ∧ n ∣ e - 1 ∧ a ∣ orderOf (p : ZMod e) ∧
      ∀ o, o ∣ orderOf (p : ZMod e) → o ∣ n - 1 → o ∣ a := by
  obtain ⟨v, a', ha', rfl⟩ := Nat.exists_eq_two_pow_mul_odd a0.ne'
  have key : ∃ e m A R k : ℕ, e.Prime ∧ W ≤ e ∧ n ∣ e - 1 ∧ n - 1 = A * R ∧ (∀ l, l.Prime → l ∣ A → l ∣ 2 * m) ∧
      R ∣ e + 1 ∧ e - 1 = m * k ∧ k.Coprime m ∧ (∀ r, (p : ZMod e) ^ (k * r) = 1 ↔ a' ∣ r) ∧
      2 ^ v ∣ orderOf (p : ZMod e) ∧ ¬ 2 ^ (v + 1) ∣ orderOf (p : ZMod e) := by
    rcases Nat.eq_zero_or_pos v with rfl | v0
    · obtain ⟨e, m, A, R, k, x, he, eW, dn, hAR, hA, hRe, hk, ck, hr, hx, hex, h3⟩ :=
        e3_pre hC W 1 (Or.inl rfl) hn hn2 hp hp2 ha' (le_refl 2)
      refine ⟨e, m, A, R, k, he, eW, dn, hAR, hA, hRe, hk, ck, hr, by simp, ?_⟩
      have h1 : (p : ZMod e) ^ (x * 1) = 1 := (h3 x (by rw [hex]; norm_num) 1).2 (by simp)
      have d : orderOf (p : ZMod e) ∣ x := orderOf_dvd_of_pow_eq_one (by simpa using h1)
      intro h
      have h2 : 2 ∣ x := (by simpa using h : 2 ∣ orderOf (p : ZMod e)).trans d
      exact (Nat.not_even_iff_odd.2 hx) (even_iff_two_dvd.2 h2)
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
      obtain ⟨e, m, A, R, k, x, he, eW, dn, hAR, hA, hRe, hk, ck, hr, hx, hex, h3⟩ :=
        e3_pre (w := u + 2) hC W (-1) (Or.inr rfl) hn hn2 hp hp2 ha' (by omega)
      have h4 : e - 1 = 4 * (2 ^ u * x) := by
        rw [hex]
        ring
      have r2 := (h3 _ h4 2).2 (by simp)
      have r1 : ¬ (p : ZMod e) ^ (2 ^ u * x * 1) = 1 := fun h => by
        have := (h3 _ h4 1).1 h
        norm_num at this
      have d1 : orderOf (p : ZMod e) ∣ 2 ^ (u + 1) * x :=
        orderOf_dvd_of_pow_eq_one (by rw [show 2 ^ (u + 1) * x = 2 ^ u * x * 2 by ring]; exact r2)
      have d2 : ¬ orderOf (p : ZMod e) ∣ 2 ^ u * x := fun h =>
        r1 (by rw [mul_one]; exact orderOf_dvd_iff_pow_eq_one.1 h)
      obtain ⟨g1, g2⟩ := two_part hx d1 d2
      exact ⟨e, m, A, R, k, he, eW, dn, hAR, hA, hRe, hk, ck, hr, g1, g2⟩
  obtain ⟨e, m, A, R, k, he, eW, dn, hAR, hA, hRe, hk, ck, hr, g1, g2⟩ := key
  have k0 : k ≠ 0 := by
    rintro rfl
    have := he.two_le
    simp at hk
    omega
  obtain ⟨d, hd, hdk⟩ := ord_of k0 hr
  obtain ⟨f1, f2⟩ := fin_nat hd hdk ck ha' g1 g2 hAR hA hRe hk he.one_lt.le
  exact ⟨e, he, eW, dn, f1, f2⟩

end DworkFamily.Q.KummerCyclotomicElements
end
end

import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ProjectiveLinePoints.Statements
import Gln.AnabelianGeometry.Foundations.GroupTheory.ExponentDivisibility.Lemmas

noncomputable section

namespace PadicSections
namespace G

private theorem powMonoidHom_div_eq_one_key {F E : Type} [Field F] [Fintype F] [Field E] (ι : F →+* E) (l v e : ℕ)
    (hN : l ^ v * e = Fintype.card F - 1) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : HE.COneLPart l (ι x) (ι y)) :
    (powMonoidHom e : Fˣ →* Fˣ) (Units.mk0 x hx / Units.mk0 y hy) = 1 := by
  classical
  obtain ⟨k, hk, hpow⟩ := h
  set u : Fˣ := Units.mk0 x hx / Units.mk0 y hy with hu
  have huk : u ^ k = 1 := by
    apply Units.ext
    apply ι.injective
    rw [Units.val_pow_eq_pow_val, hu, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0,
      map_pow, map_div₀, Units.val_one, map_one]
    exact hpow
  have h1 : orderOf u ∣ k := orderOf_dvd_of_pow_eq_one huk
  have h2 : orderOf u ∣ l ^ v * e := by
    rw [hN, ← Fintype.card_units]; exact orderOf_dvd_card
  have hc : Nat.Coprime (orderOf u) (l ^ v) := (Nat.Coprime.coprime_dvd_left h1 hk).pow_right v
  have h3 : orderOf u ∣ e := hc.dvd_of_dvd_mul_left h2
  show u ^ e = 1
  exact orderOf_dvd_iff_pow_eq_one.mp h3

private theorem pow_pow_eq_self_of_pow_eq_self₈ {R : Type} [Monoid R] {x : R} {q : ℕ} (h : x ^ q = x) :
    ∀ k : ℕ, x ^ (q ^ k) = x
  | 0 => by rw [pow_zero, pow_one]
  | k + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self_of_pow_eq_self₈ h k, h]

private theorem pow_prime_pow_eq_self_of_dvd (p : ℕ) {E : Type} [Field E] {x : E} {n M : ℕ} (hn : x ^ (p ^ n) = x)
    (hd : n ∣ M) : x ^ (p ^ M) = x := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]; exact pow_pow_eq_self_of_pow_eq_self₈ hn k

private theorem mem_range_of_pow_card_eq_self {F E : Type} [Field F] [Fintype F] [Field E] (ι : F →+* E)
    (hq : 1 < Fintype.card F) (c : E) (hc : c ^ Fintype.card F = c) : ∃ x, ι x = c := by
  classical
  by_contra hno
  push Not at hno
  set P : Polynomial E := Polynomial.X ^ Fintype.card F - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E hq
  have hdeg : P.natDegree = Fintype.card F := FiniteField.X_pow_card_sub_X_natDegree_eq E hq
  let Z : Finset E := insert c (Finset.univ.image ι)
  have hZ : Z.val ⊆ P.roots := by
    intro y hy
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, hP, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hc
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard : Z.card = Fintype.card F + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
    intro hm
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hm
    exact hno x hx
  have := Polynomial.card_le_degree_of_subset_roots hZ
  omega

theorem finite_field_prime_part_count : FiniteFieldPrimePartCount := by
  classical
  intro p l _ hl hpl c0 c1 hc0 hc1 h00 h10 hne
  have hp : p.Prime := Fact.out
  obtain ⟨n0, hn0, hc0e⟩ := hc0
  obtain ⟨n1, hn1, hc1e⟩ := hc1
  set t := Nat.totient (l ^ 2) with ht
  have ht0 : 0 < t := Nat.totient_pos.mpr (pow_pos hl.pos 2)
  set M := 3 * n0 * n1 * t with hM
  have hM0 : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hn0) hn1) ht0
  have hcopl : Nat.Coprime p (l ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp hl).mpr hpl)
  have hmod : p ^ M ≡ 1 [MOD l ^ 2] := by
    have h1 := Nat.ModEq.pow_totient hcopl
    have : p ^ M = (p ^ t) ^ (3 * n0 * n1) := by rw [← pow_mul, hM]; ring_nf
    rw [this]
    simpa using h1.pow (3 * n0 * n1)
  have hpM : 8 ≤ p ^ M := by
    have h2 : 2 ≤ p := hp.two_le
    have h3 : 3 ≤ M := by
      have : 1 ≤ n0 * n1 * t := Nat.mul_pos (Nat.mul_pos hn0 hn1) ht0
      rw [hM]; nlinarith
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left h2 3
      _ ≤ p ^ M := Nat.pow_le_pow_right hp.pos h3
  have hldvd : l ^ 2 ∣ p ^ M - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  let F := GaloisField p M
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ M := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p M hM0.ne'
  let ι : F →+* HE.Cl (RatFunc (ZMod p)) :=
    (IsAlgClosed.lift : F →ₐ[ZMod p] HE.Cl (RatFunc (ZMod p))).toRingHom
  set N := p ^ M - 1 with hN
  have hN0 : N ≠ 0 := by omega
  set v := N.factorization l with hv
  set e := ordCompl[l] N with he
  have hNe : l ^ v * e = Fintype.card F - 1 := by
    rw [hcard]; exact Nat.ordProj_mul_ordCompl_eq_self N l
  have hv2 : 2 ≤ v := (hl.pow_dvd_iff_le_factorization hN0).mp hldvd
  have he0 : 0 < e := Nat.ordCompl_pos l hN0
  have hl4 : 4 ≤ l ^ v := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ l ^ 2 := Nat.pow_le_pow_left hl.two_le 2
      _ ≤ l ^ v := Nat.pow_le_pow_right hl.pos hv2
  set φ : Fˣ →* Fˣ := powMonoidHom e with hφ
  have hker : Nat.card φ.ker ≤ e := by
    have hk : φ.ker = rootsOfUnity e F := by
      ext u; simp [hφ, mem_rootsOfUnity]
    have : NeZero e := ⟨he0.ne'⟩
    rw [hk]
    exact card_rootsOfUnity F e
  have hidx : 4 ≤ φ.ker.index := by
    have h := Subgroup.index_mul_card φ.ker
    rw [Nat.card_units, Nat.card_eq_fintype_card (α := F), ← hNe] at h
    by_contra hlt
    push Not at hlt
    have : φ.ker.index * Nat.card φ.ker ≤ 3 * e := by
      calc φ.ker.index * Nat.card φ.ker ≤ 3 * Nat.card φ.ker := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 3 * e := Nat.mul_le_mul_left _ hker
    nlinarith
  have hq1 : 1 < Fintype.card F := by omega
  have hd0 : n0 ∣ M := ⟨3 * n1 * t, by rw [hM]; ring⟩
  have hd1 : n1 ∣ M := ⟨3 * n0 * t, by rw [hM]; ring⟩
  obtain ⟨x0, hx0⟩ := mem_range_of_pow_card_eq_self ι hq1 c0 (by rw [hcard]; exact pow_prime_pow_eq_self_of_dvd p hc0e hd0)
  obtain ⟨x1, hx1⟩ := mem_range_of_pow_card_eq_self ι hq1 c1 (by rw [hcard]; exact pow_prime_pow_eq_self_of_dvd p hc1e hd1)
  have hx00 : x0 ≠ 0 := by rintro rfl; exact h00 (by rw [← hx0, map_zero])
  have hx01 : x0 ≠ x1 := by rintro rfl; exact hne (hx0.symm.trans hx1)
  obtain ⟨a, ha, h0, h1, hφa, hφr⟩ := freeL2_holds F φ φ.ker.index x0 x1 (φ (Units.mk0 x0 hx00))
    (by omega) hidx rfl hx01
  refine ⟨ι a, ⟨M, hM0, ?_⟩, ?_, ?_⟩
  · rw [← map_pow, ← hcard, FiniteField.pow_card]
  · intro hc
    rw [← hx0] at hc
    have := powMonoidHom_div_eq_one_key ι l v e hNe a x0 ha hx00 hc
    rw [map_div, div_eq_one] at this
    exact hφa this
  · intro hc
    rw [← hx0, ← hx1, ← map_sub, ← map_sub] at hc
    exact hφr (powMonoidHom_div_eq_one_key ι l v e hNe _ _ h0 h1 hc)

end G
end PadicSections

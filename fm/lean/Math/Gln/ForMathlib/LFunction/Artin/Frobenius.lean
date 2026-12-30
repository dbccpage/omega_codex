import Gln.ForMathlib.Compatibility02.Zeta
import Gln.ForMathlib.LFunction.Dedekind.Zeros
import Gln.ForMathlib.LFunction.PrimeError
import Gln.ForMathlib.NumberField.Galois.Inertia
later_mathlib

open ArithmeticFunction IsDedekindDomain Module
open scoped BigOperators

namespace NumberField

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

section ActsAsPow

variable {L} {φ σ τ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)}

def ActsAsPow (σ : G) (n : ℕ) (Q : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ n ∈ Q.asIdeal

omit [NumberField L] in
@[simp] theorem actsAsPow_one_iff : ActsAsPow σ 1 Q ↔ σ ∈ Q.asIdeal.inertia G := by
  simp [ActsAsPow]

variable (K G Q) in
theorem exists_actsAsPow [Finite G] [IsGaloisGroup G K L] :
    ∃ φ : G, ActsAsPow φ (Ideal.absNorm (Q.under (𝓞 K)).asIdeal) Q := by
  rw [Ideal.absNorm_eq_natCard]
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) G Q.asIdeal

omit [NumberField L] in
theorem ActsAsPow.pow (hφ : ActsAsPow φ n Q) (j : ℕ) : ActsAsPow (φ ^ j) (n ^ j) Q :=
  Ideal.pow_smul_sub_pow_mem hφ j

omit [NumberField L] in
theorem ActsAsPow.mul_iff_mem_inertia (hφ : ActsAsPow φ n Q) :
    ActsAsPow (τ * φ) n Q ↔ τ ∈ Q.asIdeal.inertia G := by
  rw [GeneralLemmas.mem_inertia, (MulAction.surjective φ).forall]
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at hφ ⊢
  simp only [mul_smul, hφ]

theorem actsAsPow_conj_iff : ActsAsPow (τ * σ * τ⁻¹) n (τ • Q) ↔ ActsAsPow σ n Q := by
  rw [ActsAsPow, (MulAction.surjective τ).forall]
  simp [ActsAsPow, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]

theorem ActsAsPow.smul_eq_of_not_dvd_discr (hσ : ActsAsPow σ n Q) (hτ : ActsAsPow τ n Q)
    (not_dvd : ¬(Q.residueChar : ℤ) ∣ discr K) (x : K) :
    σ • algebraMap K L x = τ • algebraMap K L x := by
  let ι (σ : G) := (MulSemiringAction.toRingHom G L σ).comp (algebraMap K L)
  have same : ι σ = ι τ :=
    ringHom_eq_of_not_dvd_discr (Ideal.Quotient.mk Q.asIdeal) (p := ringChar _) not_dvd fun a =>
      (Ideal.Quotient.eq.2 (hσ (algebraMap _ _ a))).trans (Ideal.Quotient.eq.2 (hτ _)).symm
  exact congr($same x)

theorem ActsAsPow.dvd_of_pow_eq_absNorm [IsGaloisGroup G K L] {q f j : ℕ}
    (hσ : ActsAsPow σ (q ^ j) Q) (hq : 1 < q)
    (norm_eq : q ^ f = Ideal.absNorm (Q.under (𝓞 K)).asIdeal) : f ∣ j := by
  set P := (Q.under (𝓞 K)).asIdeal
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have pow_eq (x : 𝓞 K ⧸ P) : x ^ q ^ j = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    simpa [P, smul_algebraMap] using hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ P) (q ^ j - 1)).1 fun x => by
    rw [pow_sub x (Nat.one_le_pow _ _ hq.pos), pow_one, mul_inv_eq_one]
    exact Units.ext (pow_eq x)
  rwa [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ← norm_eq,
    GeneralLemmas.pow_sub_one_dvd_pow_sub_one_iff hq] at dvd

theorem ActsAsPow.exists_residueChar_pow_eq_iff [IsGaloisGroup G K L] (hσ : ActsAsPow σ n Q) :
    (∃ i > 0, Q.residueChar ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n := by
  set v := Q.under (𝓞 K)
  refine ⟨?_, fun ⟨j, eq⟩ => by simpa [v, ← eq] using exists_residueChar_pow_eq v j.pos⟩
  rintro ⟨i, pos, rfl⟩
  have norm_eq : Q.residueChar ^ v.asIdeal.inertiaDeg ℤ = Ideal.absNorm v.asIdeal := by
    simpa [v] using Ideal.pow_inertiaDeg v.residueChar v.asIdeal
  obtain ⟨j, rfl⟩ : v.asIdeal.inertiaDeg ℤ ∣ i :=
    hσ.dvd_of_pow_eq_absNorm Q.residueChar_prime.one_lt norm_eq
  exact ⟨⟨j, Nat.pos_of_mul_pos_left pos⟩, by rw [pow_mul, norm_eq, PNat.mk_coe]⟩

end ActsAsPow

noncomputable def frobeniusVonMangoldt (σ : G) (n : ℕ) : ℝ :=
  ∑ᶠ Q ∈ {Q : HeightOneSpectrum (𝓞 L) | (∃ i > 0, Q.residueChar ^ i = n) ∧ ActsAsPow σ n Q},
    Q.logNorm

theorem frobeniusVonMangoldt_nonneg (σ : G) (n : ℕ) : 0 ≤ frobeniusVonMangoldt L σ n :=
  finsum_nonneg fun Q => finsum_nonneg fun _ => Q.logNorm_pos.le

theorem frobeniusVonMangoldt_le (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n ≤ finrank ℚ L * Λ n :=
  finsum_logNorm_le fun _ => And.left

theorem frobeniusVonMangoldt_conj (σ τ : G) (n : ℕ) :
    frobeniusVonMangoldt L (τ * σ * τ⁻¹) n = frobeniusVonMangoldt L σ n := by
  rw [frobeniusVonMangoldt, frobeniusVonMangoldt, ← finsum_comp_equiv (MulAction.toPerm τ)]
  simp [actsAsPow_conj_iff]

variable (K) [IsGaloisGroup G K L]

open Classical in
theorem frobeniusVonMangoldt_eq_sum (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n =
    ∑ x ∈ primePowersOfNorm K n,
      ∑ Q ∈ (x.1.finite_setOf_under_eq L).toFinset with ActsAsPow σ n Q, Q.logNorm := by
  rw [frobeniusVonMangoldt, ← Finset.sum_biUnion ?disjoint]
  case disjoint =>
    refine fun x hx y hy ne => Finset.disjoint_left.2 fun Q hQx hQy => ?_
    have same_prime : x.1 = y.1 := by grind [Set.Finite.mem_toFinset]
    exact ne (injOn_fst_primePowersOfNorm n hx hy same_prime)
  refine finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ => ?_
  simpa using ActsAsPow.exists_residueChar_pow_eq_iff (K := K) (σ := σ) (n := n) (Q := Q)

variable [Finite G]

variable {K L} in
open Classical in
theorem expect_mul_frobeniusVonMangoldt [Fintype G] {χ : G → ℂ} (hχ : ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ)
    {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ} {n : ℕ}
    (mean : ∀ v, ∃ (P : HeightOneSpectrum (𝓞 L)) (φ : G), P.under (𝓞 K) = v ∧
      ActsAsPow φ (Ideal.absNorm v.asIdeal) P ∧ ∀ j > 0, Ideal.absNorm v.asIdeal ^ j = n →
        𝔼 τ : P.asIdeal.inertia G, χ (τ * φ ^ j) = t v j) :
    𝔼 σ, χ σ * frobeniusVonMangoldt L σ n = weightedVonMangoldt t n := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by simp), mul_comm, Fintype.card_eq_nat_card]
  simp only [frobeniusVonMangoldt_eq_sum K L, weightedVonMangoldt, Complex.ofReal_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨v, j, hj⟩ hx => ?_
  have hn : Ideal.absNorm v.asIdeal ^ j = n := (mem_primePowersOfNorm (x := (v, ⟨j, hj⟩))).1 hx
  set T := (v.finite_setOf_under_eq L).toFinset
  have over_group (Q) (hQ : Q ∈ T) :
      ∑ σ with ActsAsPow σ n Q, χ σ = Q.asIdeal.ramificationIdx (𝓞 K) * t v j := by
    obtain ⟨P, φ, rfl, hφ, mean⟩ := mean v
    obtain ⟨g, rfl⟩ : ∃ g : G, g • P = Q :=
      exists_smul_eq_of_under_eq (K := K) (.symm (by simpa [T] using hQ))
    have card_eq : Nat.card (P.asIdeal.inertia G) = (g • P).asIdeal.ramificationIdx (𝓞 K) := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) (P.asIdeal.under (𝓞 K)) P.asIdeal,
        Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal G, asIdeal_smul,
        Ideal.ramificationIdx_smul]
    let e : G ≃ G := (Equiv.mulRight (φ ^ j)).trans (MulAut.conj g).toEquiv
    have acts_iff (τ : G) : ActsAsPow (e τ) n (g • P) ↔ τ ∈ P.asIdeal.inertia G :=
      actsAsPow_conj_iff.trans (hn ▸ (hφ.pow j).mul_iff_mem_inertia)
    calc ∑ σ with ActsAsPow σ n (g • P), χ σ
      _ = ∑ τ with τ ∈ P.asIdeal.inertia G, χ (τ * φ ^ j) :=
          (Finset.sum_equiv e (by simp [acts_iff]) fun τ _ => (hχ _ g).symm).symm
      _ = ∑ τ : P.asIdeal.inertia G, χ (τ * φ ^ j) := Finset.sum_subtype _ (by simp) _
      _ = _ := by rw [← Fintype.card_mul_expect, mean j hj hn, Fintype.card_eq_nat_card, card_eq]
  calc ∑ σ, ∑ Q ∈ T with ActsAsPow σ n Q, χ σ * Q.logNorm
    _ = ∑ Q ∈ T, (∑ σ with ActsAsPow σ n Q, χ σ) * Q.logNorm := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm' (by simp [and_comm])
    _ = t v j * (∑ Q ∈ T, Q.asIdeal.ramificationIdx (𝓞 K) * Q.logNorm : ℝ) := by
      push_cast [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ => by rw [over_group Q hQ, mul_assoc, mul_left_comm]
    _ = Nat.card G * (t v j * v.logNorm) := by
      push_cast [T, sum_ramificationIdx_mul_logNorm, IsGaloisGroup.card_eq_finrank G K L]
      ring

theorem sum_frobeniusVonMangoldt [Fintype G] (n : ℕ) :
    ∑ σ : G, frobeniusVonMangoldt L σ n = Nat.card G * vonMangoldt K n := by
  have mean := expect_mul_frobeniusVonMangoldt (χ := fun _ : G => 1) (t := fun _ _ => 1)
    (fun _ _ => rfl) (n := n) <| (under_surjective (K := K) L).forall.2 fun P =>
      have ⟨φ, hφ⟩ := exists_actsAsPow K G P
      ⟨P, φ, rfl, hφ, by simp⟩
  exact Complex.ofReal_injective (by simp [← weightedVonMangoldt_one, ← mean])

section Restriction

variable (E : Type*) [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
  (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ E] [IsGaloisGroup Γ K E]

variable (G) in
theorem RingOfIntegers.algebraMap_restrictHom_smul (σ : G) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) (IsGaloisGroup.restrictHom G Γ K E L σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 L) x :=
  RingOfIntegers.ext (IsGaloisGroup.algebraMap_restrictHom_smul G Γ K E L σ x)

variable (G) in
theorem fixingSubgroup_le_ker_restrictHom :
    fixingSubgroup G (Set.range (algebraMap E L)) ≤ (IsGaloisGroup.restrictHom G Γ K E L).ker :=
  fun σ hσ => (IsGaloisGroup.faithful (G := Γ) (B := E) K).eq_of_smul_eq_smul fun x =>
    (algebraMap E L).injective (by simpa using hσ ⟨_, x, rfl⟩)

variable (G) in
theorem map_restrictHom_inertia (Q : HeightOneSpectrum (𝓞 L)) :
    (Q.asIdeal.inertia G).map (IsGaloisGroup.restrictHom G Γ K E L) =
      (Q.under (𝓞 E)).asIdeal.inertia Γ := by
  set H := fixingSubgroup G (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := IsGaloisGroup.of_isScalarTower G K L E
  have : Algebra.IsInvariant (𝓞 E) (𝓞 L) H :=
    (IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L).isInvariant
  exact GeneralLemmas.map_inertia_of_surjective _ H (Q.asIdeal.under (𝓞 E)) Q.asIdeal
    (IsGaloisGroup.restrictHom_surjective G Γ K E L) (fixingSubgroup_le_ker_restrictHom K L G E Γ)
    (RingOfIntegers.algebraMap_restrictHom_smul K L G E Γ)

variable {L} in
theorem ActsAsPow.restrictHom {σ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)} (hσ : ActsAsPow σ n Q) :
    ActsAsPow (IsGaloisGroup.restrictHom G Γ K E L σ) n (Q.under (𝓞 E)) := by
  intro x
  simpa [RingOfIntegers.algebraMap_restrictHom_smul] using hσ (algebraMap (𝓞 E) (𝓞 L) x)

end Restriction

end NumberField

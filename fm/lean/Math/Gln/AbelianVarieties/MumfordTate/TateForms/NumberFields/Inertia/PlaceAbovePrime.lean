import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.EmbeddingRange
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.ResidueAutomorphismLift

open scoped NumberField Pointwise

namespace MumfordTateTateForms

noncomputable section

instance lmC5_galois : IsGalois ℚ Qb := inferInstance

theorem lmC5_exists_prime {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    ∀ N : ℕ, (N : R) ∈ P → N ≠ 0 → ∃ q : ℕ, q.Prime ∧ (q : R) ∈ P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hN0
    have hN1 : N ≠ 1 := by
      rintro rfl
      exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (by simpa using hN))
    have hp := Nat.minFac_prime hN1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd N
    have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hN0 hm
    rw [hm, Nat.cast_mul] at hN
    rcases hP.mem_or_mem hN with h | h
    · exact ⟨_, hp, h⟩
    · have h2 := hp.two_le
      have hm1 : 0 < m := Nat.pos_of_ne_zero hm0
      have hlt : m < N := by rw [hm]; nlinarith
      exact ih m hlt h hm0

theorem lmC5_int_mem {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {q : ℕ} (hq : q.Prime)
    (hqI : (q : R) ∈ I) (n : ℤ) : (n : R) ∈ I ↔ (q : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hd
    obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd).2 hd
    apply hI
    rw [Ideal.eq_top_iff_one]
    have e : (1 : R) = (u : R) * (q : R) + (v : R) * (n : R) := by
      have := congrArg (Int.cast : ℤ → R) huv
      push_cast at this
      exact this.symm
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hqI) (I.mul_mem_left _ hn)
  · rintro ⟨k, rfl⟩
    push_cast
    exact I.mul_mem_right _ hqI

theorem lmC5_fixed_int (b : integralClosure ℤ Qb) (hb : ∀ g : Gal(Qb/ℚ), g • b = b) :
    ∃ n : ℤ, b = n := by
  obtain ⟨r, hr⟩ := lmC5_fixed (K := ℚ) (E := Qb) (b : Qb) (fun g => by
    have := congrArg Subtype.val (hb g)
    simpa using this)
  have hint : IsIntegral ℤ r := by
    have h1 : IsIntegral ℤ (algebraMap ℚ Qb r) := by rw [hr]; exact (lmC5_int_iff _).1 b.2
    exact (isIntegral_algHom_iff (algebraMap ℚ Qb).toIntAlgHom (algebraMap ℚ Qb).injective).1 h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  refine ⟨n, Subtype.ext ?_⟩
  rw [← hr, ← hn]
  simp

theorem lmC5_place {L : IntermediateField ℚ ℂ} [NumberField L] (P : Ideal (𝓞 L)) [P.IsMaximal] :
    ∃ (q : ℕ) (_ : Fact q.Prime) (ι : Qb →+* PadicAlgCl q), (q : 𝓞 L) ∈ P ∧
      ∀ (x : 𝓞 L) (y : Qb), (y : ℂ) = (x : L) → (x ∈ P ↔ ‖ι y‖ < 1) := by
  have hP0 : P ≠ ⊥ := (Ideal.bot_lt_of_maximal P (NumberField.RingOfIntegers.not_isField L)).ne'
  obtain ⟨q, hq, hqP⟩ := lmC5_exists_prime P (Ideal.absNorm P) (Ideal.absNorm_mem P)
    (fun h => hP0 (Ideal.absNorm_eq_zero_iff.1 h))
  haveI : Fact q.Prime := ⟨hq⟩
  let ι₀ : Qb →+* PadicAlgCl q := (IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl q).toRingHom
  have hLQ : ∀ y : L, (y : ℂ) ∈ Qb := fun y => by
    rw [mem_algebraicClosure_iff]
    have h : IsAlgebraic ℚ y := Algebra.IsAlgebraic.isAlgebraic y
    first
      | exact (IntermediateField.isAlgebraic_iff).1 h
      | exact (IntermediateField.isAlgebraic_iff).2 h
  let eL : L →+* Qb := (L.val : L →+* ℂ).codRestrict Qb hLQ
  have hint : ∀ x : 𝓞 L, eL (x : L) ∈ integralClosure ℤ Qb := fun x =>
    (lmC5_int_iff _).2 ((NumberField.RingOfIntegers.isIntegral_coe x).map eL.toIntAlgHom)
  let jL : 𝓞 L →+* integralClosure ℤ Qb := (eL.comp (algebraMap (𝓞 L) L)).codRestrict _ hint
  letI : Algebra (𝓞 L) (integralClosure ℤ Qb) := jL.toAlgebra
  haveI : IsScalarTower ℤ (𝓞 L) (integralClosure ℤ Qb) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp)
  haveI : Algebra.IsIntegral (𝓞 L) (integralClosure ℤ Qb) :=
    ⟨fun b => (Algebra.IsIntegral.isIntegral (R := ℤ) b).tower_top⟩
  have hbot : (⊥ : Ideal (integralClosure ℤ Qb)).under (𝓞 L) ≤ P := by
    intro a ha
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at ha
    have h2 : a = 0 := by
      have := congrArg (fun z : integralClosure ℤ Qb => ((z : Qb) : ℂ)) ha
      change ((a : L) : ℂ) = 0 at this
      have h3 : (a : L) = 0 := Subtype.ext this
      exact NumberField.RingOfIntegers.coe_eq_zero_iff.1 h3
    rw [h2]
    exact P.zero_mem
  obtain ⟨QP, -, hQPp, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P ⊥ hbot
  have hmemP : ∀ x : 𝓞 L, x ∈ P ↔ jL x ∈ QP := fun x => by
    rw [← hQP]
    rfl
  haveI := hQPp
  have hqQP : (q : integralClosure ℤ Qb) ∈ QP := by
    have := (hmemP q).1 hqP
    rwa [map_natCast] at this
  obtain ⟨g, hg⟩ := lmC5_trans (K := ℚ) (E := Qb) (placePrimeIdeal ι₀) QP (fun b hb => by
    obtain ⟨n, rfl⟩ := lmC5_fixed_int b hb
    rw [lmC5_int_mem _ (Ideal.IsPrime.ne_top inferInstance) hq (natCast_mem_placePrimeIdeal ι₀),
      lmC5_int_mem _ hQPp.ne_top hq hqQP])
  refine ⟨q, ⟨hq⟩, ι₀.comp (g⁻¹ : Gal(Qb/ℚ)).toRingEquiv.toRingHom, hqP, fun x y hxy => ?_⟩
  have hy : ((jL x : integralClosure ℤ Qb) : Qb) = y := Subtype.ext hxy.symm
  rw [hmemP, hg, mem_placePrimeIdeal_iff, integralClosure.coe_smul, hy, AlgEquiv.smul_def]
  rfl

end

end MumfordTateTateForms

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerSumStatements
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.FrobeniusReciprocity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.IntegralPolynomial
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.DiscreteLogarithm
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.KummerGenerator
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.ClearingDenominators
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.ExponentUnique
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.Conjugation
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.FiniteQuotient

noncomputable section

namespace PadicSections
namespace G

theorem inducedCharactersKummerRealization_holds : PadicSections.G.InducedCharactersKummerRealization := by
  intro F A R _ _ _ _ _ _ _ _ _ _ _ _ n hn ζ hζ M hMn hM x ψ hψ
  set π : (A ≃ₐ[F] A) →* (A ≃ₐ[F] A) ⧸ M := QuotientGroup.mk' M with hπ
  let Hs : Subgroup ((A ≃ₐ[F] A) ⧸ M) :=
    Subgroup.zpowers (QuotientGroup.mk x : (A ≃ₐ[F] A) ⧸ M)
  set U : Subgroup (A ≃ₐ[F] A) := Hs.comap π with hUd
  have hMU : M ≤ U := by
    intro m hm
    show π m ∈ Hs
    rw [hπ, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).2 hm]
    exact Hs.one_mem
  have hUo : IsOpen (U : Set (A ≃ₐ[F] A)) := Subgroup.isOpen_mono hMU hM
  obtain ⟨β, hβs, hβ⟩ := exists_separable_stabilizer_eq U hUo
  obtain ⟨Q, β', hQm, hQs, hQβ', hst, horb⟩ := exists_integral_polynomial_same_stabilizer (R := R) β hβs
  have hU' : ∀ σ, σ ∈ U ↔ σ β' = β' := fun σ => by rw [hst, hβ]
  obtain ⟨γ, -, hγ⟩ := exists_separable_stabilizer_eq M hM
  obtain ⟨ν, χ0, hνχ⟩ := exists_dlog_factorization_of_character n hn ψ hψ
  let ρ : U →* Hs := (π.comp U.subtype).codRestrict Hs (fun u => u.2)
  let χ : U →* Multiplicative (ZMod n) := χ0.comp ρ
  have hχ : ∀ σ : U, (σ : A ≃ₐ[F] A) γ = γ → χ σ = 1 := by
    intro σ hσ
    have h1 : ρ σ = 1 := by
      apply Subtype.ext
      show π σ = 1
      rw [hπ, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff _).2 ((hγ _).1 hσ)
    show χ0 (ρ σ) = 1
    rw [h1, map_one]
  obtain ⟨w0, hw00, q, hw0n, hw0σ⟩ := exists_kummer_generator₂ n hn ζ hζ β' γ U hU' χ hχ
  obtain ⟨Bq, d, hd0, hBq⟩ := exists_clear_denominators_aeval (R := R) n hn q β'
  set w1 := algebraMap F A d * w0 with hw1
  have hw1n : w1 ^ n = (Bq.map (algebraMap R A)).eval β' := by rw [hBq, hw1, mul_pow, hw0n]
  have hw10 : w1 ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hd0) hw00
  have hw1σ : ∀ σ : U, (σ : A ≃ₐ[F] A) w1 =
      algebraMap F A ζ ^ (Multiplicative.toAdd (χ σ)).val * w1 := by
    intro σ
    rw [hw1, map_mul, AlgEquiv.commutes, hw0σ σ]; ring
  clear_value w1
  have hroot : ∀ α, (Q.map (algebraMap R A)).eval α = 0 ↔ ∃ τ : A ≃ₐ[F] A, τ β' = α := by
    intro α; constructor
    · exact horb α
    · rintro ⟨τ, rfl⟩; rw [eval_map_algEquiv_apply, hQβ', map_zero]
  refine ⟨Q, Bq, hQm, hQs, ?_, ?_, ν, (Nat.card Hs : ℂ), ?_⟩
  · intro α hα
    obtain ⟨τ, rfl⟩ := (hroot α).1 hα
    rw [eval_map_algEquiv_apply, ← hw1n, map_pow]
    exact pow_ne_zero _ ((map_ne_zero _).2 hw10)
  · intro y hy α hα
    obtain ⟨τ, rfl⟩ := (hroot α).1 hα
    rw [apply_algEquiv_fixed_iff_conj_fixed]
    apply (hU' _).1
    apply hMU
    have := hMn.conj_mem y hy τ⁻¹
    rwa [inv_inv] at this
  · intro y w hw k hk
    have := finite_quotient_of_isOpen_algEquiv M hM
    rw [frobeniusReciprocityCount_holds _ (QuotientGroup.mk x) ψ (QuotientGroup.mk y)]
    congr 1
    have hℓ : ∀ g : (A ≃ₐ[F] A) ⧸ M, π (Quotient.out g) = g := fun g => QuotientGroup.out_eq' g
    have hUiff : ∀ σ, σ ∈ U ↔ π σ ∈ Hs := fun σ => Iff.rfl
    have hc : ∀ g : (A ≃ₐ[F] A) ⧸ M, (Quotient.out g)⁻¹ * y * Quotient.out g ∈ U ↔
        g⁻¹ * (QuotientGroup.mk y) * g ∈ Hs := by
      intro g; rw [hUiff, map_mul, map_mul, map_inv, hℓ]; rfl
    apply finsum_mem_eq_of_bijOn
      (fun q : ((A ≃ₐ[F] A) ⧸ M) ⧸ Hs => (Quotient.out (Quotient.out q) : A ≃ₐ[F] A) β')
    · refine ⟨?_, ?_, ?_⟩
      · intro q hq
        refine ⟨(hroot _).2 ⟨_, rfl⟩, ?_⟩
        show y _ = _
        rw [apply_algEquiv_fixed_iff_conj_fixed, ← hU', hc, ← smul_coset_eq_self_iff_conj_mem]
        exact hq
      · intro q1 _ q2 _ h
        have h' : (Quotient.out (Quotient.out q1) : A ≃ₐ[F] A) β' =
            (Quotient.out (Quotient.out q2) : A ≃ₐ[F] A) β' := h
        have h2 : (Quotient.out (Quotient.out q1) : A ≃ₐ[F] A)⁻¹ *
            Quotient.out (Quotient.out q2) ∈ U := by
          rw [hU', AlgEquiv.mul_apply, ← h', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
        rw [hUiff, map_mul, map_inv, hℓ, hℓ] at h2
        rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
        exact QuotientGroup.eq.mpr h2
      · rintro α ⟨hα, hyα⟩
        obtain ⟨τ, rfl⟩ := (hroot α).1 hα
        let q : ((A ≃ₐ[F] A) ⧸ M) ⧸ Hs := QuotientGroup.mk (π τ)
        have hq1 : (π τ)⁻¹ * Quotient.out q ∈ Hs := QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
        have he : (Quotient.out (Quotient.out q) : A ≃ₐ[F] A) β' = τ β' := by
          have h3 : τ⁻¹ * Quotient.out (Quotient.out q) ∈ U := by
            rw [hUiff, map_mul, map_inv, hℓ]; exact hq1
          rw [hU', AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h3
          rw [← AlgEquiv.apply_symm_apply τ (Quotient.out (Quotient.out q) β'), h3]
        refine ⟨q, ?_, he⟩
        show (QuotientGroup.mk y : (A ≃ₐ[F] A) ⧸ M) • q = q
        rw [smul_coset_eq_self_iff_conj_mem, ← hc, hU', ← apply_algEquiv_fixed_iff_conj_fixed, he]
        exact hyα
    · intro q hq
      have hq' := (smul_coset_eq_self_iff_conj_mem _ _ q).1 hq
      rw [dif_pos hq']
      have hτU := (hc (Quotient.out q)).2 hq'
      set τ : A ≃ₐ[F] A := Quotient.out (Quotient.out q) with hτ
      have hfix : y (τ β') = τ β' := (apply_algEquiv_fixed_iff_conj_fixed _ _ _).2 ((hU' _).1 hτU)
      have hrt := (hroot (τ β')).2 ⟨τ, rfl⟩
      have hv := apply_conj_eq_of_conj_apply τ y w1 _ (hw1σ ⟨_, hτU⟩)
      rw [map_mul, map_pow, AlgEquiv.commutes] at hv
      have huv : w (τ β') ^ n = (τ w1) ^ n := by
        rw [hw _ hrt, eval_map_algEquiv_apply, ← hw1n, map_pow]
      have hkk := kummer_exponent_unique n hn ζ hζ y _ _ ((map_ne_zero _).2 hw10) huv _ _ hv (hk _ hrt hfix)
      have hk2 : k (τ β') = χ ⟨_, hτU⟩ := hkk
      show _ = ((ν (k (τ β')) : ℂˣ) : ℂ)
      rw [hk2]
      show _ = ((ν (χ0 (ρ ⟨_, hτU⟩)) : ℂˣ) : ℂ)
      rw [hνχ]
      congr 2
      apply Subtype.ext
      show _ = π (τ⁻¹ * y * τ)
      rw [map_mul, map_mul, map_inv, hτ, hℓ]
      rfl

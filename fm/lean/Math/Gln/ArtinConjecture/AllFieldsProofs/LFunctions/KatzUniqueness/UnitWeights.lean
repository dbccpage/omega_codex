import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain
open NumberField.ComplexEmbedding (conjugate)
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzCriticalCharacter

theorem exists_extend {A B : Type} [CommGroup A] [CommGroup B] (φ : A →* B) (g : A →* ℂˣ) (h : φ.ker ≤ g.ker) :
    ∃ e : B →* ℂˣ, ∀ a, e (φ a) = g a := by
  letI : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj ℂˣ ℕ fun {n} hn z => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.pos_of_ne_zero hn)
    have a0 : a ≠ 0 := by rintro rfl; exact z.ne_zero (by rw [← ha, zero_pow hn])
    exact ⟨Units.mk0 a a0, Units.ext (by simpa using ha)⟩
  letI : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
  letI : DivisibleBy (Additive ℂˣ) ℤ :=
    { div := fun a n => Additive.ofMul (RootableBy.root (Additive.toMul a) n)
      div_zero := fun a => congrArg Additive.ofMul (RootableBy.root_zero _)
      div_cancel := fun a hn => congrArg Additive.ofMul (RootableBy.root_cancel (Additive.toMul a) hn) }
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift φ)) (QuotientGroup.kerLift_injective φ)
    (MonoidHom.toAdditive (QuotientGroup.lift φ.ker g h))
  refine ⟨MonoidHom.toAdditive.symm e, fun a => ?_⟩
  have := DFunLike.congr_fun he (Additive.ofMul (QuotientGroup.mk a))
  exact congrArg Additive.toMul this

theorem pow_twelve {z : ℂ} {q : ℚ} (hi : IsIntegral ℤ z) (hn : z * (starRingEnd ℂ) z = 1)
    (hq : z + (starRingEnd ℂ) z = q) : z ^ 12 = 1 := by
  have hi' : IsIntegral ℤ ((starRingEnd ℂ) z) := hi.map_of_comp_eq (RingHom.id ℤ) (starRingEnd ℂ) (RingHom.ext_int _ _)
  have hiq : IsIntegral ℤ q := by
    refine (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 ?_
    rw [eq_ratCast, ← hq]; exact hi.add hi'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hiq
  have hz : z + (starRingEnd ℂ) z = m := by rw [hq, ← hm]; simp
  have quad : z ^ 2 = m * z - 1 := by linear_combination z * hz - hn
  have hb : |(m : ℝ)| ≤ 2 := by
    have h1 : ‖z‖ = 1 := by
      have := congrArg (‖·‖) hn
      rw [norm_mul, Complex.norm_conj, norm_one] at this
      nlinarith [norm_nonneg z]
    have := norm_add_le z ((starRingEnd ℂ) z)
    rw [hz, Complex.norm_conj, Complex.norm_intCast, h1] at this
    linarith
  obtain ⟨l, r⟩ := abs_le.1 hb
  have l' : -2 ≤ m := by exact_mod_cast l
  have r' : m ≤ 2 := by exact_mod_cast r
  interval_cases m <;> push_cast at quad <;> grind

section
variable {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ) {K : Type} [Field K] [NumberField K] [Algebra E K]

theorem conj_ne (hc : IsTotallyComplex E) : conjugate ιE ≠ ιE := fun h =>
  InfinitePlace.not_isReal_iff_isComplex.2 (hc.isComplex (InfinitePlace.mk ιE)) ⟨_, ComplexEmbedding.isReal_iff.2 h, rfl⟩

theorem emb_univ (hd : Module.finrank ℚ E = 2) (hc : IsTotallyComplex E) :
    (Finset.univ : Finset (E →+* ℂ)) = {ιE, conjugate ιE} :=
  (Finset.eq_univ_of_card _ (by rw [Finset.card_pair (conj_ne ιE hc).symm, Embeddings.card, hd])).symm

theorem off_phi (hd : Module.finrank ℚ E = 2) (hc : IsTotallyComplex E) (σ : K →+* ℂ) :
    σ ∉ ArtinAllFieldsProofs.Z.Φ E ιE K ↔ conjugate σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K := by
  have hm : σ.comp (algebraMap E K) ∈ ({ιE, conjugate ιE} : Finset (E →+* ℂ)) := emb_univ ιE hd hc ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and]
  have e : (conjugate σ).comp (algebraMap E K) = conjugate (σ.comp (algebraMap E K)) := rfl
  rw [e]
  rcases hm with h | h
  · simp [h, conj_ne ιE hc]
  · simp [h, conj_ne ιE hc, star_star]

theorem unit_weight (hd : Module.finrank ℚ E = 2) (hc : IsTotallyComplex E) (u : (𝓞 K)ˣ) :
    ∏ σ : K →+* ℂ, σ ((u : 𝓞 K) : K) ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ = 1 := by
  set x : K := ((u : 𝓞 K) : K) with hx
  set z : ℂ := ∏ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, σ x with hz
  have hoff : (∏ σ ∈ (ArtinAllFieldsProofs.Z.Φ E ιE K)ᶜ, σ x) = (starRingEnd ℂ) z := by
    rw [hz, map_prod]
    refine Finset.prod_nbij' conjugate conjugate ?_ ?_ (fun σ _ => star_star σ) (fun σ _ => star_star σ) ?_
    · intro σ hσ; exact (off_phi ιE hd hc σ).1 (Finset.mem_compl.1 hσ)
    · intro σ hσ; refine Finset.mem_compl.2 ((off_phi ιE hd hc _).2 ?_)
      rwa [show conjugate (conjugate σ) = σ from star_star σ]
    · intro σ _; simp
  have hN : z ^ 12 = 1 ∨ z * (starRingEnd ℂ) z = 1 := by
    refine Or.inr ?_
    have h1 : z * (starRingEnd ℂ) z = ∏ σ : K →+* ℂ, σ x := by
      rw [← hoff, hz]; exact Finset.prod_mul_prod_compl _ _
    have h2 : (∏ σ : K →+* ℂ, σ x) = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
      rw [Algebra.norm_eq_prod_embeddings]
      exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl
    have h3 : |Algebra.norm ℚ x| = 1 := NumberField.Units.norm K u
    have h4 : 0 ≤ (Algebra.norm ℚ x : ℝ) := by
      have := congrArg Complex.re (h1.trans h2)
      rw [Complex.mul_conj, Complex.ofReal_re, eq_ratCast, Complex.ratCast_re] at this
      rw [← this]; exact Complex.normSq_nonneg z
    rw [h1, h2, ← abs_of_nonneg (Rat.cast_nonneg.1 h4), h3, map_one]
  have hint : IsIntegral ℤ z := IsIntegral.prod _ fun σ _ =>
    (u : 𝓞 K).isIntegral_coe.map_of_comp_eq (RingHom.id ℤ) σ (RingHom.ext_int _ _)
  have hq : ∃ q : ℚ, z + (starRingEnd ℂ) z = q := by
    letI : Algebra E ℂ := ιE.toAlgebra
    set a : E := Algebra.norm E x with ha
    have hza : z = ιE a := by
      rw [hz, show ιE a = algebraMap E ℂ a from rfl, ha, Algebra.norm_eq_prod_embeddings]
      refine Finset.prod_bij' (fun σ hσ => ({ σ with commutes' := fun e => ?_ } : K →ₐ[E] ℂ))
        (fun τ _ => τ.toRingHom) ?_ ?_ ?_ ?_ ?_
      · simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter] at hσ; exact DFunLike.congr_fun hσ.2 e
      · intro σ _; exact Finset.mem_univ _
      · intro τ _; simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and]; exact RingHom.ext τ.commutes
      · intro σ _; rfl
      · intro τ _; rfl
      · intro σ _; rfl
    refine ⟨Algebra.trace ℚ E a, ?_⟩
    have h : algebraMap ℚ ℂ (Algebra.trace ℚ E a) = ∑ σ : E →+* ℂ, σ a := by
      rw [trace_eq_sum_embeddings (E := ℂ)]
      exact (Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) _ _ fun _ => rfl).symm
    rw [← eq_ratCast (algebraMap ℚ ℂ), h, emb_univ ιE hd hc, Finset.sum_pair (conj_ne ιE hc).symm, hza]
    rfl
  have h12 : z ^ 12 = 1 := hN.elim id fun hn => hq.elim fun q hq => pow_twelve hint hn hq
  rw [← Finset.prod_mul_prod_compl (ArtinAllFieldsProofs.Z.Φ E ιE K)]
  have l : ∀ σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K, σ x ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ = σ x ^ (12 : ℤ) := fun σ h => by
    rw [ArtinAllFieldsProofs.Z.U.k12, if_pos h]
  have r : ∀ σ ∈ (ArtinAllFieldsProofs.Z.Φ E ιE K)ᶜ, σ x ^ ArtinAllFieldsProofs.Z.U.k12 E ιE K σ = σ x ^ (-12 : ℤ) := fun σ h => by
    rw [ArtinAllFieldsProofs.Z.U.k12, if_neg (Finset.mem_compl.1 h)]
  rw [Finset.prod_congr rfl l, Finset.prod_congr rfl r, Finset.prod_zpow, Finset.prod_zpow, hoff, ← hz, zpow_neg,
    show ((12 : ℤ)) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, ← map_pow, h12]
  simp

end
end ArtinAllFieldsLemmas.KatzCriticalCharacter

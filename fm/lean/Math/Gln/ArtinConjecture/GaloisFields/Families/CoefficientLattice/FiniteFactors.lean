import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LatticeIntegralStability
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam

variable {B : Base}

lemma mem_Zbp {x : Ql B.p} : x ∈ Zbp B ↔ ‖x‖ ≤ 1 := by
  show Valued.v x ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe, PadicAlgCl.valuation_coe, NNReal.coe_one]

lemma norm_gal {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (x : Ql B.p) : ‖s x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (s.restrictScalars ℚ_[B.p]) x).symm

lemma cont_gal {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) : Continuous s :=
  (AddMonoidHomClass.isometry_of_norm s (norm_gal s)).continuous

lemma int_Zbp {x : Ql B.p} (hx : IsIntegral ℤ x) : x ∈ Zbp B := by
  let V := (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring
  have h : IsIntegral V x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact y.2

lemma galois_fixes_embedding_algebraMap {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (e : B.E) :
    s (B.jp (algebraMap B.E Qb e)) = B.jp (algebraMap B.E Qb e) := by
  haveI : Algebra.IsQuadraticExtension ℚ B.E := { finrank_eq_two' := B.dE }
  haveI : IsGalois ℚ B.E := inferInstance
  let φ : B.E →ₐ[ℚ] Ql B.p := (B.jp.comp (algebraMap B.E Qb)).toRatAlgHom
  let ψ : B.E →ₐ[ℚ] Ql B.p := ((s : Ql B.p →+* Ql B.p).comp φ.toRingHom).toRatAlgHom
  let Φ : (B.E ≃ₐ[ℚ] B.E) → (B.E →ₐ[ℚ] Ql B.p) := fun t => φ.comp t.toAlgHom
  have hinj : Function.Injective Φ := fun t u h => AlgEquiv.ext fun x =>
    φ.toRingHom.injective (by exact DFunLike.congr_fun h x)
  have hcard : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := (IsGalois.card_aut_eq_finrank ℚ B.E).trans B.dE
  have hcard' : Nat.card (B.E →ₐ[ℚ] Ql B.p) = 2 := by
    rw [Nat.card_eq_fintype_card, AlgHom.card]; exact B.dE
  obtain ⟨τ, hτ⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, by rw [hcard, hcard']⟩).2 ψ
  have hτ' : ∀ x, φ (τ x) = s (φ x) := fun x => DFunLike.congr_fun hτ x
  by_cases h1 : τ = 1
  · have := hτ' e
    rw [h1] at this
    exact this.symm
  exfalso
  let φZ : 𝓞 B.E →+* Zbp B := (φ.toRingHom.comp (algebraMap (𝓞 B.E) B.E)).codRestrict (Zbp B)
    fun x => int_Zbp ((RingOfIntegers.isIntegral_coe x).map (φ.toRingHom.toIntAlgHom))
  let P : Ideal (𝓞 B.E) := Ideal.comap φZ (IsLocalRing.maximalIdeal (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring)
  haveI hP : P.IsPrime := Ideal.IsPrime.comap _
  have hmem : ∀ x : 𝓞 B.E, x ∈ P ↔ ‖φ (x : B.E)‖ < 1 := by
    intro x
    show φZ x ∈ IsLocalRing.maximalIdeal (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring ↔ _
    rw [← PadicAlgCl.valuation_coe, ← NNReal.coe_one, NNReal.coe_lt_coe]
    exact (Valued.v : Valuation (Ql B.p) NNReal).mem_maximalIdeal_iff
  have hp : (B.p : 𝓞 B.E) ∈ P := by
    rw [hmem]
    show ‖φ (algebraMap (𝓞 B.E) B.E (B.p : 𝓞 B.E))‖ < 1
    rw [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hfix : τ • P = P := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hmem, hmem]
    have : s (φ ((τ⁻¹ • x : 𝓞 B.E) : B.E)) = φ (x : B.E) := by
      rw [← hτ']
      show φ (τ (τ⁻¹ (x : B.E))) = _
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [← this, norm_gal]
  have hunder : ∀ I : Ideal (𝓞 B.E), I.IsPrime → (B.p : 𝓞 B.E) ∈ I → I.under ℤ = Ideal.span {(B.p : ℤ)} := by
    intro I hI hpI
    refine ((Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime (by exact_mod_cast B.fp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp B.fp.out)) (by simp [B.fp.out.ne_zero])).eq_of_le
      (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ I)) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact hpI
  have horb : ∀ Q : Ideal (𝓞 B.E), Q.IsPrime → (B.p : 𝓞 B.E) ∈ Q → Q = P := by
    intro Q hQ hpQ
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 B.E) (B.E ≃ₐ[ℚ] B.E) P Q
      ((hunder P hP hp).trans (hunder Q hQ hpQ).symm)
    rw [hg]
    by_cases hg1 : g = 1
    · rw [hg1, one_smul]
    have : g = τ := by
      obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.mp hcard
      have h := fun z : B.E ≃ₐ[ℚ] B.E => (huniv.symm ▸ Set.mem_univ z : z ∈ ({a, b} : Set _))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h g with rfl | rfl <;> rcases h τ with rfl | rfl <;> rcases h 1 with h | h <;>
        simp_all
    rw [this, hfix]
  obtain ⟨v, v', hne, hv, hv'⟩ := B.spl
  exact hne (HeightOneSpectrum.ext ((horb _ v.isPrime hv).trans (horb _ v'.isPrime hv').symm))

variable {D : Datum B}

lemma up_gal {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (i j : Fac D)
    (h : i.res = (s : Ql B.p →+* Ql B.p).comp j.res) : i.Up ↔ j.Up := by
  have e1 : rs D.hEK i.res = (s : Ql B.p →+* Ql B.p).comp (rs D.hEK j.res) := by rw [h]; rfl
  show (rs D.hFK i.res = rs D.hFK i.res ∧ rs D.hEK i.res = _) ↔ (rs D.hFK j.res = rs D.hFK j.res ∧ rs D.hEK j.res = _)
  simp only [true_and, e1]
  constructor
  · intro hh
    ext x
    apply s.injective
    rw [show s (rs D.hEK j.res x) = _ from DFunLike.congr_fun hh x]
    exact (galois_fixes_embedding_algebraMap s x).symm
  · intro hh
    ext x
    rw [hh]
    exact galois_fixes_embedding_algebraMap s x

lemma norm_emb {w : RamanujanSelberg.Pl D.K} (σ : w.adicCompletion D.K →+* Ql B.p) (hσ : Continuous σ)
    {x : w.adicCompletion D.K} (hx : Valued.v x ≤ 1) : ‖σ x‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : (fun y => ‖σ y‖) ⁻¹' Set.Iio 1 ∈ nhds (0 : w.adicCompletion D.K) :=
    (continuous_norm.comp hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp h1
  have h2 : {y : w.adicCompletion D.K | Valued.v.restrict y < γ.1} ∈ nhds (0 : w.adicCompletion D.K) :=
    Valued.mem_nhds_zero.mpr ⟨γ, subset_rfl⟩
  obtain ⟨c, hc, hc0⟩ := Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h2)
    (self_mem_nhdsWithin (a := (0 : w.adicCompletion D.K)) (s := {0}ᶜ)))
  have hall : ∀ n : ℕ, ‖σ c‖ * ‖σ x‖ ^ n < 1 := by
    intro n
    rw [← norm_pow, ← norm_mul, ← map_pow, ← map_mul]
    refine hγ (show Valued.v.restrict (c * x ^ n) < γ.1 from lt_of_le_of_lt ?_ hc)
    rw [Valuation.restrict_le_iff, map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hx n)
  have hpos : 0 < ‖σ c‖ := norm_pos_iff.mpr (σ.injective.ne_iff' (map_zero σ) |>.mpr hc0)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖σ c‖) hlt
  have := hall n
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma finite_placesAboveP₂ : Finite (PlP D) := by
  have h0 : Ideal.span {(B.p : 𝓞 D.K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast B.fp.out.ne_zero
  refine ((Ideal.finite_factors h0).subset ?_).to_subtype
  intro w hw
  exact Ideal.dvd_span_singleton.mpr hw

lemma finite_Fac : Finite (Fac D) := by
  haveI := finite_placesAboveP₂ (D := D)
  haveI : ∀ w : PlP D, Finite {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} := by
    intro w
    refine Finite.of_injective (fun σ => (σ.1.comp (algebraMap D.K (w.1.adicCompletion D.K)))) ?_
    intro a b h
    exact Subtype.ext (RingHom.ext fun x => congrFun ((HeightOneSpectrum.denseRange_algebraMap D.K w.1).equalizer
      a.2 b.2 (funext fun k => DFunLike.congr_fun h k)) x)
  infer_instance

end ArtinGaloisProofs.LatticeIntegralStability

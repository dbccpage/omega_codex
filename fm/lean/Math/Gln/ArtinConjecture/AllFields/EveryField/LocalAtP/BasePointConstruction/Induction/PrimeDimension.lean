import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical Matrix

theorem ringKrullDim_quotient_add_one_le_of_lt {A : Type} [CommRing A] {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    ringKrullDim (A ⧸ Q) + 1 ≤ ringKrullDim (A ⧸ P) := by
  obtain ⟨r, hrQ, hrP⟩ := Set.exists_of_ssubset h
  have hr : Ideal.Quotient.mk P r ∈ nonZeroDivisors (A ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  have hf : ∀ a ∈ Ideal.span {Ideal.Quotient.mk P r}, Ideal.Quotient.factor h.le a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 hrQ, mul_zero]
  have h2 : ringKrullDim (A ⧸ Q) ≤ ringKrullDim ((A ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ (Ideal.Quotient.factor h.le) hf)
      (Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective h.le))
  exact (add_le_add h2 le_rfl).trans h1

theorem exists_prime_covBy_span_le {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (q J : Ideal A) [q.IsPrime] [J.IsPrime] (g : Finset A) (d : ℕ)
    (hIq : Ideal.span (g : Set A) ≤ q) (hq : (g.card + 1 : ℕ∞) ≤ q.height)
    (hdq : ringKrullDim (A ⧸ q) = d) (hdI : ringKrullDim (A ⧸ Ideal.span (g : Set A)) ≤ d + 1)
    (m0 : Finset A) (hm0 : m0.card ≤ d) (hm0J : (m0 : Set A) ⊆ J)
    (hJrad : J ≤ (Ideal.span (g : Set A) ⊔ Ideal.span (m0 : Set A)).radical)
    (hJ1 : ∀ Q : Ideal A, Q.IsPrime → J ≤ Q → Q = J ∨ Q = maximalIdeal A) :
    ∃ P : Ideal A, P.IsPrime ∧ Ideal.span (g : Set A) ≤ P ∧ P < q ∧ P ≤ J ∧
      ∀ Q : Ideal A, Q.IsPrime → P ≤ Q → Q ≤ q → Q = P ∨ Q = q := by
  obtain ⟨P, hPmin, hPq⟩ := Ideal.exists_minimalPrimes_le hIq
  have hPp : P.IsPrime := hPmin.1.1
  have hIP : Ideal.span (g : Set A) ≤ P := hPmin.1.2
  have hht : P.height ≤ g.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin
  have hlt : P < q := by
    refine lt_of_le_of_ne hPq fun h => ?_
    rw [h] at hht
    have h' := hq.trans hht
    have : ((g.card + 1 : ℕ) : ℕ∞) ≤ (g.card : ℕ∞) := by exact_mod_cast h'
    exact absurd (ENat.natCast_le_natCast.1 this) (by omega)
  have hdP : ringKrullDim (A ⧸ P) ≤ d + 1 :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIP) (Ideal.Quotient.factor_surjective hIP)).trans hdI
  have hdP' : (d : WithBot ℕ∞) + 1 ≤ ringKrullDim (A ⧸ P) := hdq ▸ ringKrullDim_quotient_add_one_le_of_lt hlt
  refine ⟨P, hPp, hIP, hlt, ?_, ?_⟩
  · have hs := Ideal.Quotient.mk_surjective (I := P)
    have : IsLocalRing (A ⧸ P) := IsLocalRing.of_surjective' _ hs
    have hsj : ((m0.image (Ideal.Quotient.mk P) : Finset (A ⧸ P)) : Set (A ⧸ P)) ⊆ Ring.jacobson (A ⧸ P) := by
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨m, hm, rfl⟩ := hz
      have hmJ : m ∈ maximalIdeal A := le_maximalIdeal (Ideal.IsPrime.ne_top ‹J.IsPrime›) (hm0J hm)
      have hz : Ideal.Quotient.mk P m ∈ maximalIdeal (A ⧸ P) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨y, hy⟩ := hu.exists_right_inv
        obtain ⟨y', rfl⟩ := hs y
        have h1 : m * y' - 1 ∈ P := by rw [← Ideal.Quotient.eq, map_mul, hy, map_one]
        have h2 : m * y' - 1 ∈ maximalIdeal A := le_maximalIdeal hPp.ne_top h1
        have h3 : m * y' ∈ maximalIdeal A := Ideal.mul_mem_right _ _ hmJ
        have h4 : (1 : A) ∈ maximalIdeal A := by simpa using Ideal.sub_mem _ h3 h2
        exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h4)
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact hz
    have hdim := ringKrullDim_le_ringKrullDim_quotient_add_card _ hsj
    have hspan : (Ideal.span (m0 : Set A)).map (Ideal.Quotient.mk P) =
        Ideal.span ((m0.image (Ideal.Quotient.mk P) : Finset (A ⧸ P)) : Set (A ⧸ P)) := by
      rw [Ideal.map_span, Finset.coe_image]
    have hiso := (DoubleQuot.quotQuotEquivQuotSup P (Ideal.span (m0 : Set A)))
    rw [hspan] at hiso
    have hK : ringKrullDim (A ⧸ P) ≤ ringKrullDim (A ⧸ (P ⊔ Ideal.span (m0 : Set A))) + d := by
      rw [← hiso.ringKrullDim]
      refine hdim.trans (add_le_add le_rfl ?_)
      exact_mod_cast (Finset.card_image_le.trans hm0)
    have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ (P ⊔ Ideal.span (m0 : Set A))) := by
      have h2 := hdP'.trans hK
      generalize ringKrullDim (A ⧸ (P ⊔ Ideal.span (m0 : Set A))) = x at h2 ⊢
      induction x using WithBot.recBotCoe with
      | bot => simp at h2
      | coe x =>
        induction x using ENat.recTopCoe with
        | top => exact WithBot.coe_le_coe.2 le_top
        | coe x =>
          have h3 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((x + d : ℕ) : WithBot ℕ∞) := by exact_mod_cast h2
          have h4 := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h3)
          exact_mod_cast (show 1 ≤ x by omega)
    have hex : ∃ Q : Ideal A, Q.IsPrime ∧ P ⊔ Ideal.span (m0 : Set A) ≤ Q ∧ ¬ Q.IsMaximal := by
      by_contra hcon
      push Not at hcon
      have hle : Ring.KrullDimLE 0 (A ⧸ (P ⊔ Ideal.span (m0 : Set A))) := Ring.KrullDimLE.mk₀ fun I hI => by
        have hms := Ideal.Quotient.mk_surjective (I := P ⊔ Ideal.span (m0 : Set A))
        have hc := hcon (I.comap (Ideal.Quotient.mk (P ⊔ Ideal.span (m0 : Set A)))) (Ideal.comap_isPrime _ _) (by
          intro x hx
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
          exact I.zero_mem)
        rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ hms hc with h | h
        · rw [Ideal.map_comap_of_surjective _ hms] at h
          exact absurd h hI.ne_top
        · rwa [Ideal.map_comap_of_surjective _ hms] at h
      have h5 := Ring.krullDimLE_iff.1 hle
      have h6 := h1.trans h5
      exact absurd h6 (by decide)
    obtain ⟨Q, hQ, hKQ, hQm⟩ := hex
    have hJQ : J ≤ Q :=
      hJrad.trans ((Ideal.radical_mono (sup_le_sup_right hIP _)).trans (hQ.radical_le_iff.2 hKQ))
    rcases hJ1 Q hQ hJQ with h | h
    · exact (le_sup_left.trans hKQ).trans h.le
    · exact absurd (h ▸ maximalIdeal.isMaximal A) hQm
  · intro Q hQ hPQ hQq
    by_contra hne
    push Not at hne
    have h1 : P < Q := lt_of_le_of_ne hPQ (Ne.symm hne.1)
    have h2 : Q < q := lt_of_le_of_ne hQq hne.2
    have h3 : (d : WithBot ℕ∞) + 1 + 1 ≤ d + 1 :=
      ((add_le_add (hdq ▸ ringKrullDim_quotient_add_one_le_of_lt h2) le_rfl).trans (ringKrullDim_quotient_add_one_le_of_lt h1)).trans hdP
    have h4 : ((d + 2 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      simpa [add_assoc, one_add_one_eq_two] using h3
    have h5 := WithBot.coe_le_coe.1 h4
    exact absurd (ENat.natCast_le_natCast.1 h5) (by omega)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical Matrix

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_domain_surjective_isLocalHom_extension (p : ℕ) [Fact p.Prime] {B V : Type} [CommRing B] [IsDomain B] [IsCNL B] [CharP (ResidueField B) p]
    [PerfectField (ResidueField B)] [CommRing V] [IsDomain V] [IsLocalRing V] [IsIntegrallyClosed V]
    (q J : Ideal B) [q.IsPrime] [J.IsPrime] (hq0 : q ≠ ⊥) (hq1 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ q → Q = ⊥ ∨ Q = q)
    (hqJ : ¬ q ≤ J) (ψ : B →+* V) (hψ : Function.Surjective ψ) (hψk : RingHom.ker ψ = J) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra B R) (𝔮 : Ideal R) (_ : 𝔮.IsPrime) (σ : R →+* V),
      IsCNL R ∧ Function.Injective (algebraMap B R) ∧ 𝔮.comap (algebraMap B R) = q ∧
      IsDiscreteValuationRing (Localization.AtPrime 𝔮) ∧ IsLocalHom σ ∧ Function.Surjective σ ∧
      σ.comp (algebraMap B R) = ψ ∧ IsLocalHom (algebraMap B R) := by
  classical
  let K := FractionRing B
  have hJle : J.primeCompl ≤ nonZeroDivisors B := J.primeCompl_le_nonZeroDivisors
  let Ls : Subalgebra B K := Localization.subalgebra.ofField K J.primeCompl hJle
  let N : Subalgebra B K := integralClosure B K
  let Rs : Subalgebra B K := N ⊓ Ls
  have hNfin : Module.Finite B N := finite_integralClosure p B K K
  have hRfin : Module.Finite B Rs := by
    have : IsNoetherian B N := isNoetherian_of_isNoetherianRing_of_finite B N
    have hle : Rs ≤ N := inf_le_left
    exact Module.Finite.of_injective (Subalgebra.inclusion hle).toLinearMap (Subalgebra.inclusion_injective hle)
  have hinjK : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
  have hinj : Function.Injective (algebraMap B Rs) := by
    intro a b h
    apply hinjK
    have := congrArg (Subtype.val : Rs → K) h
    simpa using this
  have hRcnl : IsCNL Rs := isCNL_of_finite_of_isDomain (algebraMap B Rs) (RingHom.finite_algebraMap.2 hRfin)
  have hint : Algebra.IsIntegral B Rs := Algebra.IsIntegral.of_finite B Rs
  have : FaithfulSMul B Rs := (faithfulSMul_iff_algebraMap_injective B Rs).2 hinj
  have hlocB : IsLocalHom (algebraMap B Rs) := Algebra.IsIntegral.isLocalHom B Rs
  have hinvLs : ∀ t : B, t ∉ J → (algebraMap B K t)⁻¹ ∈ Ls := by
    intro t ht
    exact ⟨1, t, ht, by rw [map_one, one_mul]⟩
  have hsat : ∀ (x : K) (b t : B), t ∉ J → algebraMap B K (t * b) * x ∈ Ls → algebraMap B K b * x ∈ Ls := by
    intro x b t ht h
    have htK : algebraMap B K t ≠ 0 := fun h0 => ht (by
      have := hinjK (h0.trans (map_zero _).symm); rw [this]; exact J.zero_mem)
    have := Ls.mul_mem (hinvLs t ht) h
    rwa [map_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ htK, one_mul] at this
  have hA1 : ∀ x : K, ∃ s : B, s ∉ q ∧ algebraMap B K s * x ∈ Ls := by
    intro x
    let f : B →ₗ[B] K := LinearMap.toSpanSingleton B K x
    let I : Ideal B := Submodule.comap f (Subalgebra.toSubmodule Ls)
    have hI : ∀ b, b ∈ I ↔ algebraMap B K b * x ∈ Ls := fun b => by
      simp [I, f, Algebra.smul_def]
    by_contra hcon
    push Not at hcon
    have hIq : I ≤ q := fun b hb => by
      by_contra h
      exact hcon b h ((hI b).1 hb)
    obtain ⟨Q, hQmin, hQq⟩ := Ideal.exists_minimalPrimes_le hIq
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hcI : c ∈ I := by
      rw [hI]
      have hc0 : algebraMap B K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
      rw [mul_div_cancel₀ _ hc0]
      exact Ls.algebraMap_mem a
    have hQ0 : Q ≠ ⊥ := fun h0 => by
      have hcQ : c ∈ Q := hQmin.1.2 hcI
      rw [h0, Ideal.mem_bot] at hcQ
      exact nonZeroDivisors.ne_zero hc hcQ
    have hQp : Q.IsPrime := hQmin.1.1
    rcases hq1 Q hQp hQq with h | h
    · exact hQ0 h
    obtain ⟨t, htq, htJ⟩ := Set.not_subset.1 hqJ
    obtain ⟨y, hyI, hty⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes (h ▸ hQmin) htq
    exact hyI ((hI y).2 (hsat _ y t htJ ((hI _).1 hty)))
  have hA : ∃ s : B, s ∉ q ∧ ∀ x ∈ N, algebraMap B K s * x ∈ Ls := by
    obtain ⟨S, hS⟩ := hNfin.fg_top
    choose sx hsxq hsxL using fun g : N => hA1 (g : K)
    refine ⟨∏ g ∈ S, sx g, ?_, ?_⟩
    · intro hmem
      obtain ⟨g, _, hg⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
      exact hsxq g hg
    · intro x hx
      have hxs : (⟨x, hx⟩ : N) ∈ Submodule.span B (S : Set N) := hS ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun (y : N) _ => algebraMap B K (∏ g ∈ S, sx g) * (y : K) ∈ Ls)
        ?_ ?_ ?_ ?_ hxs
      · intro g hg
        rw [← Finset.mul_prod_erase S sx hg, map_mul, mul_comm (algebraMap B K (sx g)), mul_assoc]
        exact Ls.mul_mem (Ls.algebraMap_mem _) (hsxL g)
      · simp
      · intro y z _ _ hy hz
        simpa [mul_add] using Ls.add_mem hy hz
      · intro b y _ hy
        have h1 : ((b • y : N) : K) = algebraMap B K b * (y : K) := by
          rw [SetLike.val_smul, Algebra.smul_def]
        rw [h1, mul_left_comm]
        exact Ls.mul_mem (Ls.algebraMap_mem b) hy
  obtain ⟨s, hsq, hsN⟩ := hA
  obtain ⟨𝔮, -, h𝔮p, h𝔮c⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal Rs) (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]
    exact bot_le)
  have hLsLoc : IsLocalization J.primeCompl Ls := Localization.subalgebra.isLocalization_ofField K J.primeCompl hJle
  have hunit : ∀ y : J.primeCompl, IsUnit (((algebraMap V (FractionRing V)).comp ψ) y) := by
    intro y
    refine IsUnit.mk0 _ ?_
    rw [RingHom.comp_apply]
    intro h0
    have h1 : ψ y = 0 := IsFractionRing.injective V (FractionRing V) (h0.trans (map_zero _).symm)
    have h2 : (y : B) ∈ RingHom.ker ψ := RingHom.mem_ker.2 h1
    rw [hψk] at h2
    exact y.2 h2
  let ρ : Ls →+* FractionRing V := IsLocalization.lift hunit
  have hle : Rs ≤ Ls := inf_le_right
  let ι : Rs →+* Ls := (Subalgebra.inclusion hle).toRingHom
  let σ' : Rs →+* FractionRing V := ρ.comp ι
  have hσ'B : σ'.comp (algebraMap B Rs) = (algebraMap V (FractionRing V)).comp ψ := by
    ext b
    have : ι (algebraMap B Rs b) = algebraMap B Ls b := rfl
    simp only [σ', RingHom.comp_apply, this]
    exact IsLocalization.lift_eq hunit b
  have hint' : ∀ r : Rs, IsIntegral V (σ' r) := fun r =>
    IsIntegral.map_of_comp_eq ψ σ' hσ'B.symm (Algebra.IsIntegral.isIntegral r)
  have hmem : ∀ r : Rs, σ' r ∈ (algebraMap V (FractionRing V)).range := fun r => by
    obtain ⟨v, hv⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hint' r)
    exact ⟨v, hv⟩
  let e := RingEquiv.ofBijective (algebraMap V (FractionRing V)).rangeRestrict
    ⟨fun a b h => IsFractionRing.injective V (FractionRing V) (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let σ : Rs →+* V := (e.symm : _ →+* V).comp (σ'.codRestrict _ hmem)
  have hσv : ∀ r, algebraMap V (FractionRing V) (σ r) = σ' r := by
    intro r
    have h1 : e (σ r) = σ'.codRestrict _ hmem r := e.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hσψ : σ.comp (algebraMap B Rs) = ψ := by
    ext b
    apply IsFractionRing.injective V (FractionRing V)
    rw [RingHom.comp_apply, hσv, ← RingHom.comp_apply, hσ'B, RingHom.comp_apply]
  have hσs : Function.Surjective σ := by
    intro v
    obtain ⟨b, rfl⟩ := hψ v
    exact ⟨algebraMap B Rs b, by rw [← RingHom.comp_apply, hσψ]⟩
  have hσl : IsLocalHom σ := IsLocalHom.of_surjective σ hσs
  have hRsK : IsFractionRing Rs K :=
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ (by
        intro h
        apply mem_nonZeroDivisors_iff_ne_zero.mp hy
        exact Subtype.val_injective h)
      surj := fun z => by
        obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) z
        have hc0 : algebraMap B K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
        refine ⟨⟨algebraMap B Rs a, ⟨algebraMap B Rs c, mem_nonZeroDivisors_of_ne_zero ?_⟩⟩, ?_⟩
        · intro h
          apply hc0
          exact congrArg Subtype.val h
        · show (algebraMap B K a / algebraMap B K c) * algebraMap B K c = algebraMap B K a
          exact div_mul_cancel₀ _ hc0
      exists_of_eq := fun {x y} h => ⟨1, by simpa using Subtype.val_injective h⟩ }
  have hunit2 : ∀ m : 𝔮.primeCompl, IsUnit (algebraMap Rs K m) := fun m => IsUnit.mk0 _ (fun h => m.2 (by
    have : (m : Rs) = 0 := Subtype.val_injective h
    rw [this]
    exact 𝔮.zero_mem))
  letI : Algebra (Localization.AtPrime 𝔮) K := (IsLocalization.lift hunit2 : Localization.AtPrime 𝔮 →+* K).toAlgebra
  have : IsScalarTower Rs (Localization.AtPrime 𝔮) K :=
    IsScalarTower.of_algebraMap_eq (R := Rs) (S := Localization.AtPrime 𝔮) (A := K) fun x => (IsLocalization.lift_eq hunit2 x).symm
  have : IsFractionRing (Localization.AtPrime 𝔮) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization 𝔮.primeCompl (Localization.AtPrime 𝔮) K
  have hnorm : IsIntegrallyClosed (Localization.AtPrime 𝔮) := by
    refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization 𝔮.primeCompl x hx
    have hB : IsIntegral B (m • x) := isIntegral_trans (m • x) hm
    have hN : (m • x) ∈ N := hB
    have hR : algebraMap B K s * (m • x) ∈ Rs := ⟨N.mul_mem (N.algebraMap_mem s) hN, hsN _ hN⟩
    have hsm : algebraMap B Rs s * (m : Rs) ∈ 𝔮.primeCompl := by
      intro h
      rcases h𝔮p.mem_or_mem h with h | h
      · exact hsq (by rw [← h𝔮c]; exact h)
      · exact m.2 h
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔮) (⟨_, hR⟩ : Rs) ⟨_, hsm⟩, ?_⟩
    show IsLocalization.lift hunit2 (IsLocalization.mk' (Localization.AtPrime 𝔮) (⟨_, hR⟩ : Rs) ⟨_, hsm⟩) = x
    rw [IsLocalization.lift_mk'_spec]
    show algebraMap B K s * (m • x) = (algebraMap B K s * (m : K)) * x
    rw [Submonoid.smul_def, Algebra.smul_def, mul_assoc]
    rfl
  have hq_le : Order.height (⟨q, inferInstance⟩ : PrimeSpectrum B) ≤ 1 := by
    show _ ≤ ((1 : ℕ) : ℕ∞)
    refine (Order.height_le_coe_iff (n := 1)).2 fun Q hQ => ?_
    have h0 : Q.asIdeal = ⊥ := (hq1 Q.asIdeal Q.isPrime hQ.le).resolve_right fun h => hQ.ne (PrimeSpectrum.ext h)
    have hmin : IsMin Q := fun c _ => by
      show Q.asIdeal ≤ c.asIdeal
      rw [h0]
      exact bot_le
    rw [Order.height_eq_zero.2 hmin]
    norm_num
  have h𝔮le : Order.height (⟨𝔮, h𝔮p⟩ : PrimeSpectrum Rs) ≤ 1 := by
    have hmono := strictMono_comap (algebraMap B Rs) (fun x => Algebra.IsIntegral.isIntegral x)
    refine (Order.height_le_height_apply_of_strictMono _ hmono _).trans ?_
    have h1 : PrimeSpectrum.comap (algebraMap B Rs) ⟨𝔮, h𝔮p⟩ = ⟨q, inferInstance⟩ := PrimeSpectrum.ext h𝔮c
    rw [h1]
    exact hq_le
  have h𝔮0 : 𝔮 ≠ ⊥ := fun h => hq0 (by
    rw [← h𝔮c, h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj])
  have h𝔮ge : 1 ≤ Order.height (⟨𝔮, h𝔮p⟩ : PrimeSpectrum Rs) := by
    rw [Order.one_le_iff_ne_zero, Ne, Order.height_eq_zero]
    intro hmin
    have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Rs) ≤ ⟨𝔮, h𝔮p⟩ := fun x hx => by
      rw [Ideal.mem_bot.1 hx]
      exact 𝔮.zero_mem
    have h2 := hmin h1
    exact h𝔮0 (le_bot_iff.1 h2)
  have hht : 𝔮.height = 1 := by
    rw [PrimeSpectrum.height_eq_orderHeight (⟨𝔮, h𝔮p⟩ : PrimeSpectrum Rs)]
    exact le_antisymm h𝔮le h𝔮ge
  have hdim : ringKrullDim (Localization.AtPrime 𝔮) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮 (Localization.AtPrime 𝔮), hht]
    rfl
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime 𝔮) := by
    have : Ring.KrullDimLE 1 (Localization.AtPrime 𝔮) := Ring.krullDimLE_iff.2 hdim.le
    have : Ring.DimensionLEOne (Localization.AtPrime 𝔮) :=
      ⟨fun h1 h2 => Ring.krullDimLE_one_iff_of_noZeroDivisors.1 this _ h1 h2⟩
    have : IsDedekindDomain (Localization.AtPrime 𝔮) := {}
    exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime 𝔮) fun hf => by
      simp [ringKrullDim_eq_zero_of_isField hf] at hdim).out 1 3).2 this
  exact ⟨Rs, inferInstance, inferInstance, inferInstance, 𝔮, h𝔮p, σ, hRcnl, hinj, h𝔮c, hdvr, hσl, hσs, hσψ, hlocB⟩

end ArtinAllFieldsProofs.GrowthAtP
end
end

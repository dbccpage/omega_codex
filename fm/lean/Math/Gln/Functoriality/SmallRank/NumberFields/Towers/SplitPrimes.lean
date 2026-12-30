import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.LagrangeResolvents
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement

open NumberField IsDedekindDomain DworkFamily.St DworkFamily.M.KummerLagrangeResolvent
open scoped Pointwise
noncomputable section
namespace AutomorphyLifting.SplitPrimesAndLiftingRestatement

theorem smul_coe (g : AbsGaloisRat) (b : Zb) : ((g • b : Zb) : Qb) = g (b : Qb) := rfl

theorem trans_G (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime] (h : P.under ℤ = Q.under ℤ) :
    ∃ g : AbsGaloisRat, Q = g • P := by
  have : Algebra.IsInvariant ℤ Zb AbsGaloisRat := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := isInvariant_aux (F := ℚ) (Ω := Qb) ℤ (b : Qb) b.2 (fun g => by
      rw [← smul_coe, hb])
    exact ⟨a, RingOfIntegers.ext ha⟩⟩
  let _ : TopologicalSpace Zb := ⊥
  have : DiscreteTopology Zb := ⟨rfl⟩
  have : ContinuousSMul AbsGaloisRat Zb := ⟨by
    refine continuous_prod_of_discrete_right.2 (fun b => ?_)
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro g₀
    refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (MulAction.stabilizer AbsGaloisRat (b : Qb)),
      (stabilizer_isOpen_of_isIntegral (b : Qb)).preimage (continuous_const.mul continuous_id), by simp, ?_⟩
    intro g hg
    apply RingOfIntegers.ext
    have h1 : (g₀⁻¹ * g) (b : Qb) = b := hg
    show g (b : Qb) = g₀ (b : Qb)
    have := congrArg g₀ h1
    simpa using this⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := ℤ) (G := AbsGaloisRat) P Q h

theorem span_under {R : Type*} [CommRing R] {l : ℕ} (hl : l.Prime) {Q : Ideal R} (h : Q ≠ ⊤) (m : (l : R) ∈ Q) :
    Ideal.span {(l : ℤ)} = Q.under ℤ := by
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
  refine hm.eq_of_le (fun e => h ?_) ?_
  · exact Ideal.comap_eq_top_iff.1 e
  · rw [Ideal.span_singleton_le_iff_mem]
    simpa [Ideal.under, Ideal.mem_comap] using m

abbrev om {F : Fld} [NumberField F] (τ : F →+* Qb) : 𝓞 F →+* Zb := RingOfIntegers.mapRingHom τ
abbrev cj (g : AbsGaloisRat) : Qb →+* Qb := RingHomClass.toRingHom g

theorem om_cj_comp {F : Fld} [NumberField F] (g : AbsGaloisRat) (τ : F →+* Qb) (x : 𝓞 F) :
    om ((cj g).comp τ) x = g • om τ x := rfl

theorem om_algebraMap {F : Fld} [NumberField F] (x : 𝓞 F) : om (algebraMap F Qb) x = algebraMap (𝓞 F) Zb x := rfl

theorem dec_le (F : Fld) [NumberField F] {l : ℕ} (hl : l.Prime)
    (hc : ((Ideal.span {(l : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F)
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) : DecompositionGroupAt P ≤ Gal F := by
  classical
  have hS : ∀ τ : F →+* Qb, P.comap (om τ) ∈ (Ideal.span {(l : ℤ)}).primesOver (𝓞 F) := fun τ => by
    have hp : (P.comap (om τ)).IsPrime := Ideal.comap_isPrime _ _
    refine ⟨hp, ⟨span_under hl hp.ne_top ?_⟩⟩
    rw [Ideal.mem_comap, map_natCast]
    exact hlP
  let Φ : (F →+* Qb) → (Ideal.span {(l : ℤ)}).primesOver (𝓞 F) := fun τ => ⟨_, hS τ⟩
  have sur : Function.Surjective Φ := by
    rintro ⟨q, hq, ⟨ho⟩⟩
    obtain ⟨P', -, h1, h2⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (S := Zb) q ⊥ (by
      rw [show Ideal.comap (algebraMap (𝓞 F) Zb) ⊥ = ⊥ from
        (RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 F) Zb)).1 (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
    have hl' : (l : 𝓞 F) ∈ q := by
      have : (l : ℤ) ∈ q.under ℤ := ho ▸ Ideal.mem_span_singleton_self _
      simpa [Ideal.under, Ideal.mem_comap] using this
    have hl2 : (l : Zb) ∈ P' := by
      rw [← h2, Ideal.mem_comap, map_natCast] at hl'
      exact hl'
    obtain ⟨g, hg⟩ := trans_G P' P (by
      rw [← span_under hl hP.ne_top hlP, ← span_under hl h1.ne_top hl2])
    refine ⟨(cj g).comp (algebraMap F Qb), Subtype.ext ?_⟩
    ext x
    show om _ x ∈ P ↔ x ∈ q
    rw [om_cj_comp, om_algebraMap, hg, Ideal.smul_mem_pointwise_smul_iff, ← h2, Ideal.mem_comap]
  have hcard : Nat.card (F →+* Qb) = Nat.card ((Ideal.span {(l : ℤ)}).primesOver (𝓞 F)) := by
    rw [Nat.card_coe_set_eq, hc, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  have inj := ((Nat.bijective_iff_surjective_and_card Φ).2 ⟨sur, hcard⟩).1
  intro σ hσ
  have e : (cj σ).comp (algebraMap F Qb) = algebraMap F Qb := inj (Subtype.ext (by
    ext x
    show om _ x ∈ P ↔ om _ x ∈ P
    have h3 : σ • P = P := hσ
    rw [om_cj_comp]
    conv_lhs => rw [← h3]
    rw [Ideal.smul_mem_pointwise_smul_iff]))
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  exact DFunLike.congr_fun e ⟨x, hx⟩

end AutomorphyLifting.SplitPrimesAndLiftingRestatement

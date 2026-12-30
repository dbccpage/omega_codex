import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.NonvanishingLocus
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.RationalPointBijection
open HE LocalSystemEquidistribution TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints FrobeniusPower CoordinateFunction CoordinateRing₂ NonvanishingLocus SpecializationOpenStabilizer GeometricEquivalenceCharacter
variable {ka kb ka' K A : Type} [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb] [IsAlgClosure ka kb]
  [CommRing A] [IsDomain A] [Algebra ka' A] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} {j : kb →ₐ[ka] Cl K} {c : ℕ} {t : Fin C.m → A} {E : FractionFieldClosure A ≃+* Cl K} (H : CoordinateRingData ka' C S j c t E)
include H
theorem frb {S' v} (hS : S ⊆ S') (hv : Cut C S' v) (z : A →ₐ[ka'] kb) (hz : z (v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t) ≠ 0) {g : FractionFieldGaloisGroup A} {γ : GK K}
    (e : ∀ x, γ (E x) = E (g x)) (n : ℕ) : Frb z n g ↔ ∃ b s, ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ (∀ a, γ a ∈ s ↔ a ∈ s) ∧ ∀ a ∈ s, s.valuation (γ a - a ^ Nat.card ka' ^ n) < 1 := by
  have := H.fin
  constructor
  · rintro ⟨ph, h1, h2⟩
    obtain ⟨b, s, ho, h3⟩ := back H z ph h1
    have hb : below s ∉ S := fun e => (off H hv ho h3).1 (h1 _ ▸ hz) (hS e)
    let G : Ab A ≃+* Ab A := ((g.restrictScalars A).mapIntegralClosure).toRingEquiv
    have e1 : ∀ x : Ab A, γ (E x) = E (G x) := fun x => e x
    have e2 : ∀ x, ph (G x) = ph x ^ Nat.card ka' ^ n := fun x => h2 _ _ rfl
    have le := fun x => (s.valuation_le_one_iff _).2 (mem H ho x)
    have h4 : ∀ x, s.valuation (E (G x)) = 1 ↔ s.valuation (E x) = 1 := fun x => by
      rw [← (le _).not_lt_iff_eq, ← (le _).not_lt_iff_eq, ← h3, ← h3, e2, pow_eq_zero_iff (pow_pos Nat.card_pos _).ne']
    have h5 : ∀ (u w : Ab A) a, s.valuation (E w) = 1 → E w * a = E u → a ∈ s := fun u w a e e' => by
      rw [← s.valuation_le_one_iff, ← one_mul (s.valuation a), ← e, ← map_mul, e', e]; exact le u
    refine ⟨b, s, ho, fun a => ⟨fun h => ?_, fun h => ?_⟩, fun a h => ?_⟩ <;> obtain ⟨u, w, a1, a2⟩ := lo H ho hb h
    · obtain ⟨u, rfl⟩ := G.surjective u
      obtain ⟨w, rfl⟩ := G.surjective w
      exact h5 u w _ ((h4 _).1 a1) (γ.injective (by rw [map_mul, e1, e1, a2]))
    · exact h5 (G u) (G w) _ ((h4 _).2 a1) (by rw [← e1, ← e1, ← a2, map_mul])
    · have := (h3 (G u * w ^ Nat.card ka' ^ n - u ^ Nat.card ka' ^ n * G w)).1 (by simp only [map_sub, map_mul, map_pow, e2, sub_self])
      have e3 : E ((G u * w ^ Nat.card ka' ^ n - u ^ Nat.card ka' ^ n * G w : Ab A) : FractionFieldClosure A) = E (G w) * E w ^ Nat.card ka' ^ n * (γ a - a ^ Nat.card ka' ^ n) := by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, map_sub, map_mul, map_pow, ← e1, ← a2]; ring
      rwa [e3, map_mul, map_mul, map_pow, (h4 _).2 a1, a1, one_pow, one_mul, one_mul] at this
  · rintro ⟨b, s, ho, -, h2⟩
    obtain ⟨ρ, a1, a2, a3⟩ := pt H ho
    obtain ⟨φ, b1, b2⟩ := exists_frobenius_pow_ringEquiv H b
    refine ⟨φ.symm.toRingHom.comp ρ, H.ind (RingHom.eqLocus ((φ.symm.toRingHom.comp ρ).comp (algebraMap A _)) z.toRingHom) (fun k => φ.symm_apply_eq.2 ?_) fun i => φ.symm_apply_eq.2 (j.injective ?_), fun x y h => ?_⟩
    · exact (a2 k).trans ((b2 k).symm.trans (congrArg φ (z.commutes k).symm))
    · refine (a3 i).trans ?_
      rw [b1, th, ← qq H, map_pow]; rfl
    · rw [← map_pow]; refine congrArg φ.symm ?_
      rw [← sub_eq_zero, ← map_sub, a1, Subalgebra.coe_sub, Subalgebra.coe_pow, map_sub, map_pow, ← h, ← e]
      exact h2 _ (mem H ho x)
theorem bij {S' v} (hv : Cut C S' v) {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (fun z k => j (z (t k))) (RationalPointsOfBasicOpen ka' kb (v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t) n) (RationalChartPoints C S' (c * n)) := by
  have := Fact.mk H.ok.1
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  refine ⟨fun z hz => ?_, fun z _ z' _ e => AlgHom.ext_of_adjoin_eq_top H.ad ?_, fun y ⟨⟨s, ho, hb⟩, hf⟩ => ?_⟩
  · obtain ⟨ph, hp⟩ := U.SpecExtA.SpecExtA_extend (B := Ab A) z.toRingHom (((RingHom.injective_iff_ker_eq_bot _).1 fun a b e => inj (congrArg Subtype.val e)).le.trans bot_le)
    have hp : ∀ a, ph (algebraMap A _ a) = z a := DFunLike.congr_fun hp
    obtain ⟨b, s, ho, h3⟩ := back H z ph hp
    have hf : ∀ i, Fx C (c * n) (j (z (t i))) := fun i => by rw [Fx, ← qq H, ← map_pow, hz.2]
    obtain ⟨F, hF⟩ := exF H.ok
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := frobeniusTwist_mem_rationalChartPoints_of_degree (hF.pow (c * b * m)) (S := S') (n := c * (m + 1)) ⟨⟨s, ho, (off H hv ho h3).1 (hp _ ▸ hz.1)⟩, fun i => by rw [Fx, th, pow_right_comm, hf i]⟩
    convert this using 1
    funext i
    rw [th, th, ← pow_mul, ← pow_add, ← mul_add]
    exact (ArtinSchreierMonodromy.fx_of_dvd ⟨b, by ring⟩ (hf i)).symm
  · rintro _ ⟨i, rfl⟩; exact j.injective (congrFun e i)
  · obtain ⟨ρ, a1, a2, a3⟩ := pt H ho
    obtain ⟨φ, b1, b2⟩ := exists_frobenius_pow_ringEquiv H n
    refine ⟨⟨ρ.comp (algebraMap A _), a2⟩, ⟨(off H hv ho a1).2 hb, fun a => (b1 _).symm.trans ?_⟩, funext a3⟩
    refine H.ind (RingHom.eqLocus (φ.toRingHom.comp (ρ.comp (algebraMap A _))) (ρ.comp (algebraMap A _))) (fun k => ?_) (fun i => j.injective ?_) a
    · show φ (ρ _) = ρ _
      rw [a2, b2]
    · show j (φ (ρ _)) = j (ρ _)
      rw [b1, map_pow, a3, qq H]; exact hf i
theorem trd : Algebra.trdeg ka' A = 1 := by
  let _ : Algebra A (Cl K) := (E.toRingHom.comp (algebraMap A _)).toAlgebra
  let _ : Algebra ka' (Cl K) := (j.toRingHom.comp (algebraMap ka' kb)).toAlgebra
  have : IsScalarTower ka' A (Cl K) := .of_algebraMap_eq fun k => (H.hk k).symm
  have : IsScalarTower ka ka' (Cl K) := .of_algebraMap_eq fun k => by
    show _ = j _
    rw [← IsScalarTower.algebraMap_apply, j.commutes]
  have : FaithfulSMul A (Cl K) := (faithfulSMul_iff_algebraMap_injective _ _).2 (E.injective.comp inj)
  have := H.fin
  have := isAlgebraic_fractionField_closure (A := A)
  have : Algebra.IsAlgebraic A (Cl K) := (AlgEquiv.ofRingEquiv (R := A) (f := E) fun _ => rfl).isAlgebraic
  have h1 := trdeg_add_eq ka' A (A := Cl K)
  have h2 := trdeg_add_eq ka ka' (A := Cl K)
  have h3 := trdeg_add_eq ka K (A := Cl K)
  rw [trdeg_eq_zero (A := Cl K), add_zero] at h1 h3
  rw [trdeg_eq_zero, zero_add] at h2
  rw [h1, h2, ← h3, DerivationTranscendenceDegreeOne.trdeg_one H.ok.2.2.2.1]
end PadicSections.G.FunctionFieldLanglands.RationalPointBijection

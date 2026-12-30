import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.StableBasisTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.NagataSubstitution.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

section cp3

open MvPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

universe u

theorem Nagata_pos (S : Type u) [CommRing S] [IsLocalRing S]
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) (g : ℕ)
    (q : MvPolynomial (Fin (g + 1)) S) (hq : q ∈ contentOneSubmonoid S (g + 1)) :
    ∃ N : Fin g → ℕ, (∀ i, 1 ≤ N i) ∧ ∃ D : ℕ,
      IsUnit ((MvPolynomial.finSuccEquiv S g (nagataPolySubst S N q)).coeff D) := by
  set f := map (IsLocalRing.residue S) q with hf
  have fne : f ≠ 0 := hq
  refine ⟨fun j => (2 + f.totalDegree) ^ (j.val + 1), fun j => Nat.one_le_pow _ _ (by omega),
    (MvPolynomial.finSuccEquiv _ g (nagataAlgHom f 1 f)).natDegree, ?_⟩
  apply nagataSubstitution_lemma6 hnil
  rw [nagataSubstitution_lemma7, nagataSubstitution_lemma8, nagataSubstitution_lemma9]
  exact isUnit_leadingCoeff_nagataAlgHom_one f fne

theorem CPc_pos (S : Type u) [CommRing S] [IsLocalRing S]
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) (g : ℕ)
    (q : MvPolynomial (Fin (g + 1)) S) (hq : q ∈ contentOneSubmonoid S (g + 1)) :
    ∃ N : Fin g → ℕ, (∀ i, 1 ≤ N i) ∧ ∀ (a : contentOneLocalization S (g + 1)) (b : MvPolynomial (Fin (g + 1)) S),
        a * algebraMap _ (contentOneLocalization S (g + 1)) (nagataPolySubst S N q) =
            algebraMap _ (contentOneLocalization S (g + 1)) (nagataPolySubst S N b) →
          hasTailContentOneDenom S a →
            ∃ c : MvPolynomial (Fin (g + 1)) S, a = algebraMap _ (contentOneLocalization S (g + 1)) c := by
  obtain ⟨N, hN, D, hD⟩ := Nagata_pos S hnil g q hq
  refine ⟨N, hN, fun a b hab ⟨f, t, ht, hat⟩ => ?_⟩
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin (g + 1)) S) (contentOneLocalization S (g + 1))) :=
    IsLocalization.injective (contentOneLocalization S (g + 1)) (nagataSubstitution_lemma4 S (g + 1))
  have ht' : rename Fin.succ t ∈ contentOneSubmonoid S (g + 1) := by
    have ht0 : map (IsLocalRing.residue S) t ≠ 0 := ht
    show map (IsLocalRing.residue S) (rename Fin.succ t) ≠ 0
    rw [map_rename]
    exact fun h0 => ht0 ((rename_injective _ (Fin.succ_injective g)) (by simpa using h0))
  have key : nagataPolySubst S N b * rename Fin.succ t = nagataPolySubst S N q * f := by
    apply hinj
    rw [map_mul, map_mul, ← hab, ← hat]
    ring
  have hdiv : Polynomial.C t ∣ MvPolynomial.finSuccEquiv S g (nagataPolySubst S N q) * MvPolynomial.finSuccEquiv S g f := by
    refine ⟨MvPolynomial.finSuccEquiv S g (nagataPolySubst S N b), ?_⟩
    rw [← map_mul, ← key, map_mul, nagataSubstitution_lemma5, mul_comm]
  obtain ⟨c, hc⟩ := nagataSubstitution_lemma2 _ _ _ t ⟨D, hD⟩ hdiv
  refine ⟨(MvPolynomial.finSuccEquiv S g).symm c, ?_⟩
  have hf : f = rename Fin.succ t * (MvPolynomial.finSuccEquiv S g).symm c := by
    apply (MvPolynomial.finSuccEquiv S g).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, hc, nagataSubstitution_lemma5]
  have htu : IsUnit (algebraMap _ (contentOneLocalization S (g + 1)) (rename Fin.succ t)) :=
    IsLocalization.map_units (contentOneLocalization S (g + 1)) (⟨_, ht'⟩ : contentOneSubmonoid S (g + 1))
  apply htu.mul_right_cancel
  rw [hat, hf, map_mul, mul_comm]

end cp3

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]

section iso

variable (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ)
  (hτ : ∀ f, polyradiusGaussNorm ρ (τ f : MvPowerSeries (Fin g) C') = polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
  {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

theorem transportOperatorData_stable (b : Fin m → (Fin n → tateGaussField C' g ρ))
    (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) (hst : X.IsStable b A) :
    (transportOperatorData τ hτ X).IsStable (fun j i => gaussFieldAut τ (b j i)) (A.map (gaussValuationRingAutMap τ hτ)) := by
  obtain ⟨hli, hsp, hU⟩ := hst
  set T := gaussFieldAut τ
  have hsum : ∀ (c : Fin m → tateGaussField C' g ρ) (i : Fin n),
      (∑ j, c j • fun i => T (b j i)) i = T ((∑ j, T.symm (c j) • b j) i) := by
    intro c i
    simp [Finset.sum_apply, map_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc j
    have h1 : ∑ j, T.symm (c j) • b j = 0 := by
      funext i
      have := congrFun hc i
      rw [hsum] at this
      simpa using congrArg T.symm this
    have := hli _ h1 j
    simpa using congrArg T this
  · ext x
    rw [Submodule.mem_span_range_iff_exists_fun, gaussPointOperatorData.mem_V, transportOperatorData_eK]
    have hx : x = fun i => T (T.symm (x i)) := by funext i; simp
    have hV : (X.eK.map T).mulVec x = x ↔ X.eK.mulVec (fun i => T.symm (x i)) = fun i => T.symm (x i) := by
      conv_lhs => rw [hx]
      rw [map_ringEquiv_mulVec_apply T]
      constructor
      · intro h; funext i; have := congrFun h i; simpa using congrArg T.symm this
      · intro h; rw [h]
    rw [hV, ← gaussPointOperatorData.mem_V, ← hsp, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun j => T.symm (c j), ?_⟩
      funext i
      have := congrFun hc i
      rw [hsum] at this
      simpa using congrArg T.symm this
    · rintro ⟨c, hc⟩
      refine ⟨fun j => T (c j), ?_⟩
      funext i
      rw [hsum]
      simp only [RingEquiv.symm_apply_apply]
      rw [hc]
      simp
  · intro j
    rw [transportOperatorData_Ut_map, hU j]
    funext i
    simp [Finset.sum_apply, map_sum, gaussValuationRingAutMap_coe]
    rfl

end iso

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

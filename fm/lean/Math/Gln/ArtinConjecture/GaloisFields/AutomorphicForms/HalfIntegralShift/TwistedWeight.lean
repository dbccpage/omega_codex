import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.AlgebraicCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.CoefficientTwist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IntegralShift.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

def embeddingWeightShift (m : InfinitePlace E → ℤ) (τ : E →+* ℂ) : ℤ :=
  if τ = (InfinitePlace.mk τ).embedding then -m (InfinitePlace.mk τ) else m (InfinitePlace.mk τ) - 1

theorem weightShift_embedding (m : InfinitePlace E → ℤ) (w : InfinitePlace E) : embeddingWeightShift m w.embedding = -m w := by
  rw [embeddingWeightShift, InfinitePlace.mk_embedding, if_pos rfl]

theorem weightShift_conjugate_embedding [IsTotallyComplex E] (m : InfinitePlace E → ℤ) (w : InfinitePlace E) :
    embeddingWeightShift m (ComplexEmbedding.conjugate w.embedding) = m w - 1 := by
  rw [embeddingWeightShift, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, if_neg]
  intro h
  exact (InfinitePlace.isComplex_iff.1 (cx w)) h

def detShiftedWeight [IsTotallyComplex E] {N : ℕ} (m : InfinitePlace E → ℤ) (l : ArtinGalois.RCt.WeightWithModels E N) : ArtinGalois.RCt.WeightWithModels E N where
  a τ i := l.a τ i + embeddingWeightShift m τ
  anti τ := fun i j h => add_le_add_left (l.anti τ h) (embeddingWeightShift m τ)
  d := l.d
  d' := l.d'
  ξ i := ArtinGaloisProofs.NormDetTwistShift.detTw (embeddingWeightShift m (AutomorphicRepresentationsGL.coE i)) (l.ξ i)
  ξ' i := ArtinGaloisProofs.NormDetTwistShift.detTw (embeddingWeightShift m (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (l.ξ' i)
  hw i := ArtinGaloisProofs.NormDetTwistShift.isHighestWeight_detTwist _ (l.hw i)
  hw' i := ArtinGaloisProofs.NormDetTwistShift.isHighestWeight_detTwist _ (l.hw' i)

theorem det_diagonalEmbedding (L : NumberFieldOddRank) (γ : GL (Fin L.N) L.K) :
    GeneralLinearGroup.det (iK L γ) = Units.map (algebraMap L.K (FiniteAdeleRing (𝓞 L.K) L.K)).toMonoidHom (GeneralLinearGroup.det γ) :=
  GeneralLinearGroup.map_det _ γ

theorem isWt_S (L : NumberFieldOddRank) [IsTotallyComplex L.K] (η : (FiniteAdeleRing (𝓞 L.K) L.K)ˣ →* ℂˣ) (m : InfinitePlace L.K → ℤ)
    (hη : ∀ y : L.Kˣ, (η (Units.map (algebraMap L.K (FiniteAdeleRing (𝓞 L.K) L.K)).toMonoidHom y) : ℂ) =
      ∏ w : InfinitePlace L.K, w.embedding (y : L.K) ^ (-m w) * (starRingEnd ℂ) (w.embedding (y : L.K)) ^ (m w - 1))
    {wt : (L.K →+* ℂ) → Fin L.N → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin L.N) L.K) V) (h : ArtinGalois.RCt.IsWt wt σ) :
    ArtinGalois.RCt.IsWt (fun τ i => wt τ i + embeddingWeightShift m τ) (tw σ η) := by
  obtain ⟨l, e, rfl, he⟩ := h
  refine ⟨detShiftedWeight m l, e, rfl, fun γ v (p : l.δ) => ?_⟩
  show e ((ed η (iK L γ) : ℂ) • σ γ v) p = ∑ q : l.δ, (detShiftedWeight m l).ent _ p q * e v q
  rw [map_smul, Pi.smul_apply, smul_eq_mul, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc]
  congr 1
  have hd : (ed η (iK L γ) : ℂ) = ∏ i : AutomorphicRepresentationsGL.CP L.K, AutomorphicRepresentationsGL.coE i γ.val.det ^ embeddingWeightShift m (AutomorphicRepresentationsGL.coE i) *
      (starRingEnd ℂ) (AutomorphicRepresentationsGL.coE i γ.val.det) ^ embeddingWeightShift m (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) := by
    show (η (GeneralLinearGroup.det (iK L γ)) : ℂ) = _
    rw [det_diagonalEmbedding, hη]
    refine (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _ _ fun i => ?_).symm
    show i.1.embedding γ.val.det ^ embeddingWeightShift m i.1.embedding *
      (starRingEnd ℂ) (i.1.embedding γ.val.det) ^ embeddingWeightShift m (ComplexEmbedding.conjugate i.1.embedding) = _
    rw [weightShift_embedding, weightShift_conjugate_embedding]
    rfl
  rw [hd]
  show _ * (∏ i, _) = ∏ i, _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det = AutomorphicRepresentationsGL.coE i γ.val.det := (RingHom.map_det _ _).symm
  have h2 : (GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)).val.det =
      (starRingEnd ℂ) (AutomorphicRepresentationsGL.coE i γ.val.det) := by
    rw [← h1]; exact (RingHom.map_det _ _).symm
  show _ = ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det ^ embeddingWeightShift m (AutomorphicRepresentationsGL.coE i) • l.ξ i (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (p i).1 (q i).1 *
    ((GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)).val.det ^
      embeddingWeightShift m (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) •
      l.ξ' i (GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ))) (p i).2 (q i).2
  simp only [Matrix.smul_apply, smul_eq_mul, h1, h2]
  ring

theorem sqrtNormTwistCharacter_principal_eq_prod {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {ℓ : ℕ} {k m : InfinitePlace K → ℤ}
    {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a) (hk : ArtinGalois.Fam.F8B_hk2.IsUnitaryHeckeCharacter₆ ρ)
    (hm : ∀ w, k w = 2 * m w - 1) (y : Kˣ) :
    (sqrtNormTwistCharacter ρ (Units.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)).toMonoidHom y) : ℂ) =
      ∏ w : InfinitePlace K, w.embedding (y : K) ^ (-m w) * (starRingEnd ℂ) (w.embedding (y : K)) ^ (m w - 1) := by
  have e := sqrtNormTwistCharacter_principal_mul_eq_one hρ hk y
  have v : (infinityTypeCharacter k (pr y) : ℂ) * (∏ w : InfinitePlace K, ‖w.embedding (y : K)‖ : ℝ) =
      ∏ w : InfinitePlace K, w.embedding (y : K) ^ m w * (starRingEnd ℂ) (w.embedding (y : K)) ^ (1 - m w) := by
    rw [infinityTypeCharacter_val, show ((∏ w, ph (eu w _) ^ k w : Circle) : ℂ) = _ from map_prod Circle.coeHom _ _, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨m', h1, h2⟩ := exists_phase_zpow_mul_norm_eq (k := k w) ⟨m w - 1, by rw [hm]; ring⟩ (eu w (pr y))
    obtain rfl : m' = m w := by have := hm w; omega
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h2
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, eu_algebraMap_eq_embedding] at h2
    exact h2
  rw [v] at e
  rw [eq_inv_of_mul_eq_one_left e, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [mul_inv, ← _root_.zpow_neg, ← _root_.zpow_neg, neg_sub]

end ArtinGaloisProofs.HalfIntegralShiftReduction

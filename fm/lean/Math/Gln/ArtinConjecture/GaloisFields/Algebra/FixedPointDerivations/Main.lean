import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.FixedPointBijection
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.IntegralityStatements
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.F8A_core
open ArtinGalois.FA

section EFam
variable {B' 𝒜' 𝕂 : Type} [CommRing B'] [CommRing 𝒜'] [Algebra B' 𝒜'] [Field 𝕂]

open Classical in
def eFam (π : B' →+* 𝕂) {j : ℕ} (φ : Fin j → B' →+* DualNumberSynonym 𝕂) (hφ : ∀ l x, DualNumberSynonym.fst (φ l x) = π x)
    (hS : ∀ y : 𝒜' →+* 𝕂, (∀ x, y (algebraMap B' 𝒜' x) = π x) →
      Algebra.FormallySmooth B' (Localization.AtPrime (RingHom.ker y))) :
    (𝒜' →+* 𝕂) → Fin j → 𝒜' →+ 𝕂 := fun y l =>
  if h : ∀ x, y (algebraMap B' 𝒜' x) = π x then
    haveI := hS y h
    Classical.choose (der_exists (B := B') y (φ l) (fun x => by rw [hφ, h]))
  else 0

lemma eFam_spec (π : B' →+* 𝕂) {j : ℕ} (φ : Fin j → B' →+* DualNumberSynonym 𝕂) (hφ : ∀ l x, DualNumberSynonym.fst (φ l x) = π x)
    (hS : ∀ y : 𝒜' →+* 𝕂, (∀ x, y (algebraMap B' 𝒜' x) = π x) →
      Algebra.FormallySmooth B' (Localization.AtPrime (RingHom.ker y)))
    (y : 𝒜' →+* 𝕂) (h : ∀ x, y (algebraMap B' 𝒜' x) = π x) (l : Fin j) :
    IsDer y (eFam π φ hφ hS y l) ∧ ∀ x, eFam π φ hφ hS y l (algebraMap B' 𝒜' x) = DualNumberSynonym.snd (φ l x) := by
  haveI := hS y h
  have hs := Classical.choose_spec (der_exists (B := B') y (φ l) (fun x => by rw [hφ, h]))
  simp only [eFam, dif_pos h]
  exact hs

end EFam

theorem _root_.ArtinGalois.FA.fixed_point_derivations_core_holds : AbstractTwistedTraceOfIntegral := by
  intro hfree hint hval htr hsyz
  intro B _ _ I _ f γB hf hγf hγI 𝕂 _ _ _ _ _ j d D hd hD 𝒜 _ _ _ γ hγ het a ha c Φ
  obtain ⟨hPicZeroTorsionFree, hFin, hEt⟩ := hfree B I 𝒜 het (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)
  haveI := hPicZeroTorsionFree
  haveI := hFin
  let β := Module.finBasis (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)
  obtain ⟨z, hz⟩ := hint htr hsyz B I f γB hf hγf hγI 𝕂 j d hd 𝒜 γ hγ a ha c (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)
    (σI I γB hγI) (γI I γB hγI γ hγ) (σI_alg I γB hγI) (γI_alg I γB hγI γ hγ) (localizedAut_algebraMap I γB hγI γ hγ)
    (πI I) (fun x => πI_alg I x) (fun l => dI I (d l) (hd l)) (fun l => isDer_piI_dI I (d l) (hd l))
    (fun l x => extendedDerivation_algebraMap I (d l) (hd l) x) _ β
  have het' : ∀ (Q : Ideal (AlgebraLocalizedAtPrime I 𝒜)) [Q.IsPrime],
      Q.comap (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)) = RingHom.ker (πI (𝕂 := 𝕂) I) →
      Algebra.IsEtaleAt (Localization.AtPrime I) Q := fun Q _ hQ => hEt Q (hQ.trans (ker_πI I))
  have hS : ∀ y : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂, (∀ x, y (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) = πI I x) →
      Algebra.FormallySmooth (Localization.AtPrime I) (Localization.AtPrime (RingHom.ker y)) := by
    intro y h
    haveI := het' (RingHom.ker y) (by ext x; simp only [Ideal.mem_comap, RingHom.mem_ker, h x])
    infer_instance
  let e := eFam (πI (𝕂 := 𝕂) I) (fun l => dLoc I (d l) (hd l)) (fun l x => dLoc_fst I (d l) (hd l) x) hS
  have hv := hval htr (Localization.AtPrime I) 𝕂 (πI I) (σI I γB hγI) (πI_σI I γB hγI) j
    (fun l => dI I (d l) (hd l)) (fun l => isDer_piI_dI I (d l) (hd l)) (AlgebraLocalizedAtPrime I 𝒜) _ β (γI I γB hγI γ hγ)
    (localizedAut_algebraMap I γB hγI γ hγ) het' (fun k => algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (a k))
    (fun k => by rw [γI_alg, ha]) (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) c) e
    (fun y h l => ⟨(eFam_spec _ _ _ hS y h l).1, fun x => (eFam_spec _ _ _ hS y h l).2 x⟩)
  dsimp only at hv
  have hb := bij (𝕂 := 𝕂) I γB hγI γ hγ
  have fin' : Set.Finite {y' : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 | (∀ x, y' (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) = πI I x) ∧
      ∀ x, y' (γI I γB hγI γ hγ x) = y' x} := (finite_over I).subset fun y h => h.1
  refine ⟨?_, z, ?_⟩
  · have hΦ : _ = Φ := hb.image_eq
    rw [← hΦ]
    exact fin'.image _
  have key : ∑ᶠ y' ∈ {y' : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 | (∀ x, y' (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) = πI I x) ∧
      ∀ x, y' (γI I γB hγI γ hγ x) = y' x},
        (f : 𝕂) ^ j * (y' (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) c) *
          Matrix.det (Matrix.of fun k l => e y' l (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (a k)))) =
      ∑ᶠ y ∈ Φ, y c * Matrix.det (Matrix.of fun k l => D l (y (a k))) := by
    refine finsum_mem_eq_of_bijOn _ hb fun y' hy' => ?_
    have hm := hb.mapsTo hy'
    obtain ⟨hm1, hm2⟩ := hm
    haveI : Algebra.FormallyUnramified B (Localization.AtPrime (RingHom.ker (y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜))))) := by
      haveI := het (RingHom.ker (y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜)))) (by
        ext x
        rw [Ideal.mem_comap, RingHom.mem_ker, hm1 x]
        exact ι_eq_zero_iff I x)
      infer_instance
    have hspec := fun l => eFam_spec (πI (𝕂 := 𝕂) I) (fun l => dLoc I (d l) (hd l))
      (fun l x => dLoc_fst I (d l) (hd l) x) hS y' hy'.1 l
    have hDk : ∀ k l, D l ((y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜))) (a k)) =
        (f : 𝕂) * e y' l (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (a k)) := by
      intro k l
      refine der_transfer (B := B) (y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜))) γB γ hγ hm2 f
        ((e y' l).comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜)).toAddMonoidHom) ?_ (D l) ?_ (a k) (ha k)
      · intro u v
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe, map_mul, RingHom.comp_apply]
        exact (hspec l).1 _ _
      · intro b
        rw [hm1, hD, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe]
        rw [← alg_tower, (hspec l).2]
        exact (extendedDerivation_algebraMap I (d l) (hd l) _).symm
    have hmat : (Matrix.of fun k l => D l ((y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜))) (a k))) =
        (f : 𝕂) • Matrix.of fun k l => e y' l (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (a k)) := by
      ext k l
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, hDk, smul_eq_mul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, RingHom.comp_apply]
    ring
  rw [← key, ← mul_finsum_mem' _ _ fin', ← hv, hz]

end ArtinGaloisProofs.F8A_core

import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.HeckeGenerators
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.LimitUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.IwasawaLimits
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.Augmentation
set_option autoImplicit false
open Filter Polynomial
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoefficientChange
open ArtinGalois.Fam ArtinGalois.Fam.F12_three ArtinGaloisProofs.CoefficientEnlargement₂
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem alg_inj {B : Base} {D : Datum B} {c : Coef B} (Z : Cmp D c) :
    Function.Injective (algebraMap Z.A (integralClosure Z.A (FractionRing Z.A))) := fun x y h =>
  IsFractionRing.injective Z.A (FractionRing Z.A) (congrArg Subtype.val h)

theorem main [CanP] (hU : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (h101 : FamilyAxisTheorem) : Kap := by
  intro B D c H C hC0 hCan ls hls c' hc 𝔊' φ 𝓖
  obtain ⟨H', C', rfl, hH', -⟩ := hU.spec B D c' 𝔊' 𝓖.ok.1 𝓖.can
  obtain ⟨-, -, -, -, hgood0, -, -, -, hext, hden, -⟩ := (hF B D c' H' C' 𝓖.can hH').2 φ 𝓖
  let b : Bse D c := ArtinGaloisProofs.F8F_rec.base ls hls
  let σ : WeightDiamondIwasawaAlgebra D c →+* 𝓖.TT := (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT).comp (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc))
  have hcomp : ∀ s, (𝓖.πT.comp (ι D hc)) (levelwiseAlgebraMap D c s) = σ (b.s s) := fun s => by
    show algebraMap 𝓖.A 𝓖.TT (𝓖.π (ι D hc (levelwiseAlgebraMap D c s))) =
      algebraMap 𝓖.A 𝓖.TT (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.A (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc) (ls s)))
    rw [coefficientMap_levelwiseAlgebraMap, 𝓖.compat _ _ (isLimS D hc ((hls s (ls s)).2 rfl))]
  obtain ⟨Φ, hΦ1, hΦ2⟩ := ArtinGaloisProofs.F8F_rec.lift_base b σ (𝓖.πT.comp (ι D hc)) hcomp
  have hXI : ∀ a ∈ b.OccurringPointsIdeal C, Φ a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨χ, x, Fs, hApp, hx⟩ := hden _ hne
    apply hx
    have e : (x.comp Φ).comp b.incl = (x.comp 𝓖.πT).comp (ι D hc) := RingHom.ext fun t => by
      simp only [RingHom.comp_apply, hΦ2]
    have hocc : C.OccursInDegree D.β ((x.comp Φ).comp b.incl) := by
      rw [e]
      exact ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C hU.occurringPointsClosed₂ hC0 χ _ Fs hApp.1.2.1 (limOf D hc hApp.2.1)
    rw [Bse.OccurringPointsIdeal, Submodule.mem_sInf] at ha
    exact ha _ ⟨Ql B.p, inferInstance, x.comp Φ, rfl, hocc⟩
  let κ : XX C ls hls →+* 𝓖.TT := Ideal.Quotient.lift (b.OccurringPointsIdeal C) Φ hXI
  have hκs : ∀ s, κ (sX C ls hls s) = σ s := fun s => hΦ1 s
  have hκT : κ.comp (mkX C ls hls) = 𝓖.πT.comp (ι D hc) := RingHom.ext fun t => hΦ2 t
  have hσ : Function.Injective σ := fun x y h => mapCoeff_inj hc ((alg_inj 𝓖.toCmp).comp 𝓖.inj h)
  refine ⟨κ, hκs, ?_, fun w => ?_, fun a => ?_, ?_⟩
  · have e : κ.comp (sX C ls hls) = σ := RingHom.ext hκs
    rw [e]; exact hσ
  · show (LimitHeckePolynomial₂ D c w).map (κ.comp (mkX C ls hls)) = (LimitHeckePolynomial₂ D c' w).map 𝓖.πT
    rw [hκT, ← Polynomial.map_map, map_HW_coefficient_enlargement]
  · have hmem : ∀ t : bT D c', algebraMap 𝓖.A 𝓖.TT (𝓖.π t) ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) κ := by
      intro t
      obtain ⟨k, E, crd, hE⟩ := coords c'
      obtain ⟨l', -, hl'⟩ := (hS B D c').2.1
      obtain ⟨ts, rfl⟩ := exists_eq_sum_bST_mul_iota D hc E crd hE t
      rw [map_sum, map_sum]
      refine Subring.sum_mem _ fun i _ => ?_
      rw [map_mul, map_mul]
      refine Subring.mul_mem _ ?_ ?_
      · rw [𝓖.compat _ _ ((hl' _ _).2 rfl)]
        exact Subring.subset_closure (Or.inl ⟨l' (constantSequence D (E i)), rfl⟩)
      · exact Subring.subset_closure (Or.inr ⟨mkX C ls hls (ts i), RingHom.congr_fun hκT (ts i)⟩)
    obtain ⟨⟨α, β⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors 𝓖.A)
      (show integralClosure 𝓖.A (FractionRing 𝓖.A) from a).1
    obtain ⟨tα, rfl⟩ := 𝓖.surj α
    obtain ⟨tβ, hβ⟩ := 𝓖.surj β
    refine ⟨_, hmem tα, _, hmem tβ, ?_, ?_⟩
    · rw [hβ]
      intro h0
      exact nonZeroDivisors.ne_zero β.2 (alg_inj 𝓖.toCmp (h0.trans (map_zero _).symm))
    · apply (show Function.Injective (fun z : integralClosure 𝓖.A (FractionRing 𝓖.A) => (z : FractionRing 𝓖.A))
        from Subtype.val_injective)
      show algebraMap 𝓖.A (FractionRing 𝓖.A) (𝓖.π tβ) * (show integralClosure 𝓖.A (FractionRing 𝓖.A) from a).1 =
        algebraMap 𝓖.A (FractionRing 𝓖.A) (𝓖.π tα)
      rw [hβ, ← hab]
      exact IsLocalization.mk'_spec' _ _ _
  · intro A φ0 𝓕 hs hs'
    have ho := (((h101 B D A c φ0 hs).2 C.loci 𝓕.can).2 𝓕).1
    have ho' := (((h101 B D A c' φ hs').2 C'.loci 𝓖.can).2 𝓖).1
    have hχ : 𝓖.χ0 = 𝓕.χ0 := ArtinGaloisProofs.FamilyLevelIndependence.arith_ext hS _ _ (ho'.1.trans ho.1.symm) (ho'.2.trans ho.2.symm)
    have hpt : 𝓕.x0.comp 𝓕.π = (𝓖.x0.comp 𝓖.π).comp (ι D hc) := by
      have h1 := limOf D hc 𝓖.hx0.1.2
      rw [hχ] at h1
      exact lim_two hS hI A hs.2.2.2 hs'.2.2.2 𝓕.hx0.1.2 h1
    obtain ⟨X0, hX0, -⟩ := hext (Ql B.p) 𝓖.x0 hgood0
    refine ⟨X0.comp κ, ?_, fun z hz => ?_⟩
    · rw [hpt, RingHom.comp_assoc, hκT]
      ext t
      show X0 (algebraMap 𝓖.A 𝓖.TT (𝓖.π (ι D hc t))) = 𝓖.x0 (𝓖.π (ι D hc t))
      rw [← hX0]; rfl
    · rw [RingHom.mem_ker] at hz ⊢
      rw [RingHom.comp_apply, hz, map_zero]

end ArtinGaloisProofs.IwasawaCoefficientChange

theorem ArtinGalois.Fam.F12_three.coefficientExtensionGeneration_holds : ArtinGalois.Fam.F12_three.CoefficientExtensionGeneration := by
  unfold ArtinGalois.Fam.F12_three.CoefficientExtensionGeneration
  intro _ hU hI _ hS hF _ _ _ _ _ h101
  exact ArtinGaloisProofs.IwasawaCoefficientChange.main hU hI hS hF h101

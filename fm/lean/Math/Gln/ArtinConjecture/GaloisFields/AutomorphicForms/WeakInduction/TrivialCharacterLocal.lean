import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedSums
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RealCyclotomicField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open Matrix

theorem exists_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (v : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v := by
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 K)) := FaithfulSMul.algebraMap_injective _ _
  have hker : RingHom.ker (algebraMap (𝓞 F) (𝓞 K)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  have hQb : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hc, Ideal.comap_bot_of_injective _ hinj]
  exact ⟨⟨Q, hQ.isPrime, hQb⟩, HeightOneSpectrum.ext hc⟩

theorem inv_of_tr (hW : ArtinGalois.EL.WDa) {x : LocalCorrespondence.LF} {n m : ℕ} (V : WD x n) (U : WD x m) (htr : V.tr = U.tr)
    (hV : V.inv = ⊤) : U.inv = ⊤ := by
  obtain ⟨h, g, hg⟩ := (hW x).1 n m V U htr
  subst h
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_
  have e := hg w
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV hw, Matrix.one_mul] at e
  have : g⁻¹.val * g.val * U.ρ w = g⁻¹.val * g.val := by rw [Matrix.mul_assoc, ← e]
  simpa [Units.inv_mul] using this

theorem tensor_inv_eq_top_of_both {x : LocalCorrespondence.LF} {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U)
    (hV : V.inv = ⊤) (hV' : V'.inv = ⊤) : U.inv = ⊤ := by
  obtain ⟨hl, t, ht, hr⟩ := h
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.inv_top fun w hw => ?_
  apply Matrix.toLin'.injective
  refine LinearMap.ext_on ht ?_
  rintro _ ⟨a, b, rfl⟩
  simp [(hr a b).2 w, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV hw, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rho_zero hV' hw]

theorem loc_one_of_sq {F : Type} [Field F] [NumberField F] (hR1 : ArtinGalois.EL.R1) (u : RamanujanSelberg.Form F) (h1 : u.n = 1)
    (hu : EqAtAlmostAllPlaces (cuspFormDatum u) 1) (v : RamanujanSelberg.Pl F) (y : (lf v).Kˣ) : ArtinGalois.EL.loc u v y = 1 := by
  have hsq : EqAtAlmostAllPlaces (cuspFormDatum u) (cuspFormDatum u * cuspFormDatum u) := by
    filter_upwards [hu] with w hw m hm
    simp only [Pi.mul_apply, hw m hm, Pi.one_apply, mul_one]
  have e := (hR1 F F).2.1 u u u h1 h1 h1 hsq v y
  have hn := ((hR1 F F).1 u v h1).2.2.1 y
  have hne : ArtinGalois.EL.loc u v y ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  exact mul_left_cancel₀ hne (e.symm.trans (mul_one _).symm)

end ArtinGaloisProofs.WeakInductionTransitivity

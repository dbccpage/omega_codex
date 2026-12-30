import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.InducedCase
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.twistEx
open DworkFamily.St ArtinGalois.FieldTowers

theorem under_fin {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {P : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) :
    {v : RamanujanSelberg.Pl F | ∃ w : RamanujanSelberg.Pl K, ¬ P w ∧ w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  refine ((eventually_cofinite.1 h).image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset ?_
  rintro v ⟨w, hP, hw⟩
  exact ⟨w, hP, HeightOneSpectrum.ext hw⟩

theorem ram_ae {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have hf := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))
  filter_upwards [hf.compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)

theorem conjPl_eq {k : Fld} [NumberField k] [IsCMField k] {v v' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace v v') :
    v' = AutomorphicTensorProduct.cv v := by
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  rw [AutomorphicTensorProduct.cv, AutomorphicTensorProduct.mem_below]
  exact (h _ y (IsCMField.complexConj_apply_apply k (y : k)).symm).symm

theorem closure {k : Fld} [NumberField k] [IsCMField k] {A : Set (RamanujanSelberg.Pl k)} (hA : A.Finite) :
    ∃ Sig : Finset (RamanujanSelberg.Pl k), (∀ v ∈ A, v ∈ Sig) ∧ ∀ v ∈ Sig, ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → v' ∈ Sig := by
  refine ⟨hA.toFinset ∪ hA.toFinset.image AutomorphicTensorProduct.cv, fun v hv => Finset.mem_union_left _ (hA.mem_toFinset.2 hv),
    fun v hv v' hc => ?_⟩
  obtain rfl := conjPl_eq hc
  rcases Finset.mem_union.1 hv with hv | hv
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [AutomorphicTensorProduct.conjPlace_conjPlace₂]
    exact Finset.mem_union_left _ hu

theorem exists_twist (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (B : RamanujanSelberg.Form K) (sB : ArtinGalois.Aut.Sph B.φ) :
    ∃ T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS, T.B = B := by
  have fB : letI := ArtinGalois.alg (hS.le1.trans hS.le2); {v : RamanujanSelberg.Pl k | ∃ w : RamanujanSelberg.Pl K,
      ¬ (∃ a, RamanujanSelberg.Sat w B.φ a) ∧ w.asIdeal.under (𝓞 k) = v.asIdeal}.Finite := by
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    exact under_fin sB
  have fL : letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hS.le3); {v : RamanujanSelberg.Pl k | ∃ P : RamanujanSelberg.Pl L,
      ¬ P.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ P.asIdeal.under (𝓞 k) = v.asIdeal}.Finite := by
    letI := ArtinGalois.alg ((hS.le1.trans hS.le2).trans hS.le3)
    exact under_fin ram_ae
  obtain ⟨Sig, hA, hc⟩ := closure (fB.union fL)
  exact ⟨{ B := B, sph := sB, Sig := Sig,
           ramB := fun w hw v hv => hA v (Or.inl ⟨w, hw, hv⟩),
           ramL := fun P hP v hv => hA v (Or.inr ⟨P, hP, hv⟩),
           conj := hc }, rfl⟩

end ArtinGaloisProofs.twistEx

theorem ArtinGalois.InducedPrimeRankCase.twistEx_holds : ArtinGalois.InducedPrimeRankCase.TwistEx := by
  unfold ArtinGalois.InducedPrimeRankCase.TwistEx
  exact ArtinGaloisProofs.twistEx.exists_twist

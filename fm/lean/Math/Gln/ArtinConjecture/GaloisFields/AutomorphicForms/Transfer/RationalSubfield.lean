import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.TwistComparison
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.RationalsInducible
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalFieldInductionTransport
open ArtinGalois.Pair ArtinGalois.Aut ArtinGalois.Par

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]

omit [NumberField F] in
theorem surj (σ : ℚ ≃+* F) : Function.Surjective (algebraMap (𝓞 ℚ) (𝓞 F)) := fun y =>
  ⟨RingOfIntegers.mapRingHom (σ.symm : F →+* ℚ) y, RingOfIntegers.ext (by
    show algebraMap ℚ F (σ.symm (y : F)) = (y : F)
    rw [RingHom.ext_rat (algebraMap ℚ F) σ.toRingHom]
    exact σ.apply_symm_apply _)⟩

theorem deg_one (σ : ℚ ≃+* F) (w : RamanujanSelberg.Pl F) : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : (w.asIdeal.under (𝓞 ℚ)).IsMaximal := (w.under (𝓞 ℚ)).isMaximal
  exact ArtinGaloisProofs.RationalsInducible.inertiaDeg_of_surjective (surj σ) (w.asIdeal.under (𝓞 ℚ)) w.asIdeal

omit [NumberField F] in
theorem under_inj (σ : ℚ ≃+* F) : Function.Injective (fun w : RamanujanSelberg.Pl F => w.under (𝓞 ℚ)) := fun _ _ h =>
  HeightOneSpectrum.ext (Ideal.comap_injective_of_surjective _ (surj σ) (congrArg HeightOneSpectrum.asIdeal h))

theorem res_ind (σ : ℚ ≃+* F) (b : Dat E) (w : RamanujanSelberg.Pl F) (m : ℕ) :
    res F (ind ℚ b) w m = ind F b w m := by
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsScalarTower (𝓞 ℚ) (𝓞 F) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun x =>
    RingOfIntegers.ext (IsScalarTower.algebraMap_apply ℚ F E (x : ℚ))
  have hu : ∀ u : RamanujanSelberg.Pl E, (u.under (𝓞 F)).under (𝓞 ℚ) = u.under (𝓞 ℚ) := fun u =>
    HeightOneSpectrum.ext (Ideal.under_under u.asIdeal)
  have hd : ∀ u : RamanujanSelberg.Pl E, u.asIdeal.inertiaDeg (𝓞 ℚ) = u.asIdeal.inertiaDeg (𝓞 F) := fun u => by
    have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
    rw [Ideal.inertiaDeg_tower (R := 𝓞 ℚ) (u.under (𝓞 F)).asIdeal u.asIdeal, deg_one σ, one_mul]
  have hs : {u : RamanujanSelberg.Pl E | u.under (𝓞 ℚ) = w.under (𝓞 ℚ)} = {u : RamanujanSelberg.Pl E | u.under (𝓞 F) = w} :=
    Set.ext fun u => ⟨fun h => under_inj σ ((hu u).trans h), fun h => (hu u).symm.trans (congrArg _ h)⟩
  simp only [res, ind, deg_one σ, one_mul, hs, hd]

theorem move (M : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hB : WeakTransferIffDataEq) (σ : ℚ ≃+* F) (χ : RamanujanSelberg.Form E) (hχ : Sph χ.φ) (S : RamanujanSelberg.RealIsobaricSum ℚ)
    (hS : WeakInd χ S) : ∃ S' : RamanujanSelberg.RealIsobaricSum F, WeakInd χ S' := by
  obtain ⟨a₁, -, a₃, -⟩ := hB ℚ E
  obtain ⟨hsum, heq⟩ : IsSum S ∧ EqAtAlmostAllPlaces (isobaricSumDatum S) (ind ℚ (cuspFormDatum χ)) :=
    ⟨a₃ χ S hS, (a₁ χ S hχ (a₃ χ S hS)).1 hS⟩
  have hfr : Module.finrank ℚ F = 1 := by
    rw [← Module.finrank_self ℚ]
    exact (AlgEquiv.ofRingEquiv (f := σ) fun q => (RingHom.ext_rat (σ.toRingHom.comp (algebraMap ℚ ℚ))
      (algebraMap ℚ F) ▸ rfl)).toLinearEquiv.finrank_eq.symm
  choose g hg using fun i => M.one ℚ F hfr (S.f i) (hsum.2 i)
  obtain ⟨-, b₂, -, b₄⟩ := hB ℚ F
  have hgs : ∀ i, IsSum (single (g i)) := fun i => b₄ _ _ (hg i).1
  have hga : ∀ i, EqAtAlmostAllPlaces (isobaricSumDatum (single (g i))) (res F (cuspFormDatum (S.f i))) := fun i =>
    (b₂ _ _ (hsum.2 i) (hgs i)).1 (hg i).1
  let S' : RamanujanSelberg.RealIsobaricSum F := ⟨S.r, g, fun _ => 0⟩
  have hs' : IsSum S' := ⟨fun _ => rfl, fun i => (hgs i).2 (0 : Fin 1)⟩
  refine ⟨S', ((hB F E).1 χ S' hχ hs').2 ?_⟩
  have hh := (under_inj σ).tendsto_cofinite.eventually heq
  filter_upwards [eventually_all.2 hga, hh] with w hw hv m hm
  rw [← res_ind σ (cuspFormDatum χ) w m]
  show _ = ind ℚ (cuspFormDatum χ) (w.under (𝓞 ℚ)) (w.asIdeal.inertiaDeg (𝓞 ℚ) * m)
  rw [deg_one σ, one_mul, ← hv m hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hw i m hm
  rw [show isobaricSumDatum (single (g i)) w m = cuspFormDatum (g i) w m from (Fin.sum_univ_one _).trans (by simp [single])] at h
  simpa [res, deg_one σ, S', hsum.1 i] using h

end ArtinGaloisProofs.RationalFieldInductionTransport

theorem ArtinGalois.GaloisBaseChangeReductions.baseHypothesisOfGaloisHypothesis_holds : ArtinGalois.GaloisBaseChangeReductions.BaseHypothesisOfGaloisHypothesis := by
  unfold ArtinGalois.GaloisBaseChangeReductions.BaseHypothesisOfGaloisHypothesis
  intro M B W h E _ hE hL χ hχ hn
  let := ArtinGalois.Top.alg hE
  obtain ⟨S, hS⟩ := W.2 E hL χ hχ hn
  exact ArtinGaloisProofs.RationalFieldInductionTransport.move M B.dict (IntermediateField.botEquiv ℚ _).symm.toRingEquiv χ hχ S hS

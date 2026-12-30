import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.DisjointMorphismGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullbackUniverse
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoEquivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.LocalizationCoverFaithfullyFlat
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_of_forall_nonempty_pullback_iso_of_isPullback_pi

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ClopenGlue29

variable {k : ℕ} (C : Fin k → Type u) [∀ i, CommRing (C i)]

def idem (i : Fin k) : (∀ j, C j) := Function.update 0 i 1

theorem idem_mul_idem_of_ne {i j : Fin k} (h : i ≠ j) : idem C i * idem C j = 0 := by
  ext l; simp only [idem, Pi.mul_apply, Pi.zero_apply, Function.update_apply]
  by_cases hl : l = i
  · subst hl; simp [h]
  · simp [hl]

theorem sum_idem : ∑ i, idem C i = 1 := by
  classical
  ext l
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)
    (fun c _ hc => by simp only [idem]; rw [Function.update_of_ne (Ne.symm hc)]; rfl)]
  simp [idem]

theorem span_idem_eq_top : Ideal.span (Set.range (idem C)) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← sum_idem C]
  exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩

theorem isLocalizationAway (i : Fin k) :
    letI := (Pi.evalRingHom C i).toAlgebra
    IsLocalization.Away (idem C i) (C i) := by
  classical
  letI := (Pi.evalRingHom C i).toAlgebra
  apply IsLocalization.away_of_isIdempotentElem_of_mul
  · ext j; by_cases h : j = i <;> aesop (add simp idem)
  · intro x y
    constructor
    · intro e; ext j; by_cases h : j = i <;> aesop (add simp idem)
    · intro e; (have h__af := congr_fun e i; simp [idem] at h__af; exact h__af)
  · exact Function.surjective_eval _

theorem opensRange_specMap_eval (i : Fin k) :
    (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))).opensRange =
      (PrimeSpectrum.basicOpen (idem C i) : (Spec (CommRingCat.of (∀ j, C j))).Opens) := by
  letI := (Pi.evalRingHom C i).toAlgebra
  haveI := isLocalizationAway C i
  exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (C i) (idem C i))

variable {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of (∀ i, C i)))

noncomputable def U (i : Fin k) : X.Opens := g ⁻¹ᵁ (PrimeSpectrum.basicOpen (idem C i))

theorem iSup_U : ⨆ i, U C g i = ⊤ := by
  apply top_le_iff.mp
  intro x _
  let y : PrimeSpectrum (∀ j, C j) := g x
  have hx : y ∈ (⨆ i, PrimeSpectrum.basicOpen (idem C i)) := by
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (span_idem_eq_top C)]; exact TopologicalSpace.Opens.mem_top y
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

theorem U_disjoint (i j : Fin k) (h : i ≠ j) : U C g i ⊓ U C g j = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hi, hj⟩
  exfalso
  let y : PrimeSpectrum (∀ j, C j) := g x
  change y ∈ PrimeSpectrum.basicOpen (idem C i) at hi
  change y ∈ PrimeSpectrum.basicOpen (idem C j) at hj
  rw [PrimeSpectrum.mem_basicOpen] at hi hj
  have h0 : idem C i * idem C j ∈ y.asIdeal := by rw [idem_mul_idem_of_ne C h]; exact Ideal.zero_mem _
  rcases y.isPrime.mem_or_mem h0 with h' | h'
  · exact hi h'
  · exact hj h'

noncomputable def compIso {A B D : Scheme.{u}} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ D} (h : p ≫ q = r) (M : D.Modules) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M) ≅ (Scheme.Modules.pullback r).obj M :=
  (Scheme.Modules.pullbackComp p q).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

theorem exists_iso_piece {i : Fin k} {Xi : Scheme.{u}} (gi : Xi ⟶ Spec (CommRingCat.of (C i))) (v : Xi ⟶ X)
    (hv : IsPullback v gi g (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i)))) :
    ∃ ψ : Xi ≅ (U C g i : Scheme.{u}), ψ.hom ≫ (U C g i).ι = v := by
  have hr : Set.range (pullback.fst g (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i)))) = Set.range (U C g i).ι := by
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, opensRange_specMap_eval]; rfl
  refine ⟨hv.isoPullback ≪≫ IsOpenImmersion.isoOfRangeEq _ _ hr, ?_⟩
  rw [Iso.trans_hom, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, IsPullback.isoPullback_hom_fst]

end ClopenGlue29

open ClopenGlue29 in
theorem solution
    {k : ℕ} (C : Fin k → Type u) [∀ i, CommRing (C i)]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of (∀ i, C i)))
    {Xi : Fin k → Scheme.{u}} (gi : ∀ i, Xi i ⟶ Spec (CommRingCat.of (C i))) (v : ∀ i, Xi i ⟶ X)
    (hv : ∀ i, IsPullback (v i) (gi i) g (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))))
    (M N : X.Modules)
    (h : ∀ i, Nonempty ((Scheme.Modules.pullback (v i)).obj M ≅ (Scheme.Modules.pullback (v i)).obj N)) :
    Nonempty (M ≅ N) := by
  classical

  have key : ∀ i : Fin k, Nonempty ((Scheme.Modules.pullback (ClopenGlue29.U C g i).ι).obj M ≅
      (Scheme.Modules.pullback (ClopenGlue29.U C g i).ι).obj N) := fun i => by
    obtain ⟨ψ, hψ⟩ := ClopenGlue29.exists_iso_piece C g (gi i) (v i) (hv i)
    have hι : ψ.inv ≫ v i = (ClopenGlue29.U C g i).ι := by rw [← hψ, Iso.inv_hom_id_assoc]
    obtain ⟨e⟩ := h i
    exact ⟨(ClopenGlue29.compIso hι M).symm ≪≫ (Scheme.Modules.pullback ψ.inv).mapIso e ≪≫ ClopenGlue29.compIso hι N⟩
  let e := fun i => (key i).some
  obtain ⟨Φ, hΦ, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_map_pullback_eq_of_iSup_eq_top_of_disjoint
    (ClopenGlue29.U C g) (ClopenGlue29.iSup_U C g) (ClopenGlue29.U_disjoint C g) M N (fun i => (e i).hom)
  obtain ⟨Ψ, hΨ, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_map_pullback_eq_of_iSup_eq_top_of_disjoint
    (ClopenGlue29.U C g) (ClopenGlue29.iSup_U C g) (ClopenGlue29.U_disjoint C g) N M (fun i => (e i).inv)
  have h1 := (AlgebraicGeometry.Scheme.Modules.existsUnique_map_pullback_eq_of_iSup_eq_top_of_disjoint
    (ClopenGlue29.U C g) (ClopenGlue29.iSup_U C g) (ClopenGlue29.U_disjoint C g) M M (fun i => 𝟙 _)).unique
    (y₁ := Φ ≫ Ψ) (y₂ := 𝟙 M)
    (fun i => by rw [Functor.map_comp, hΦ, hΨ, Iso.hom_inv_id]) (fun i => by rw [CategoryTheory.Functor.map_id])
  have h2 := (AlgebraicGeometry.Scheme.Modules.existsUnique_map_pullback_eq_of_iSup_eq_top_of_disjoint
    (ClopenGlue29.U C g) (ClopenGlue29.iSup_U C g) (ClopenGlue29.U_disjoint C g) N N (fun i => 𝟙 _)).unique
    (y₁ := Ψ ≫ Φ) (y₂ := 𝟙 N)
    (fun i => by rw [Functor.map_comp, hΨ, hΦ, Iso.inv_hom_id]) (fun i => by rw [CategoryTheory.Functor.map_id])
  exact ⟨⟨Φ, Ψ, h1, h2⟩⟩
end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_of_forall_nonempty_pullback_iso_of_isPullback_pi
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_forall_nonempty_pullback_iso_of_isPullback_pi
    {k : ℕ} (C : Fin k → Type u) [∀ i, CommRing (C i)]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of (∀ i, C i)))
    {Xi : Fin k → Scheme.{u}} (gi : ∀ i, Xi i ⟶ Spec (CommRingCat.of (C i))) (v : ∀ i, Xi i ⟶ X)
    (hv : ∀ i, IsPullback (v i) (gi i) g (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))))
    (M N : X.Modules)
    (h : ∀ i, Nonempty ((Scheme.Modules.pullback (v i)).obj M ≅ (Scheme.Modules.pullback (v i)).obj N)) :
    Nonempty (M ≅ N) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_of_forall_nonempty_pullback_iso_of_isPullback_pi.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_exists_forall_nonempty_pullback_iso_of_isPullback_pi_localizationAway

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

universe u

namespace LocIsoGlob29

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))

noncomputable def compIso {A B D : Scheme.{u}} {p : A ⟶ B} {q : B ⟶ D} {r : A ⟶ D} (h : p ≫ q = r) (M : D.Modules) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M) ≅ (Scheme.Modules.pullback r).obj M :=
  (Scheme.Modules.pullbackComp p q).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

noncomputable def restrictIso {U V : (Spec (CommRingCat.of S)).Opens} (hVU : V ≤ U) {𝓛 𝓜 : X.Modules}
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj 𝓛 ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj 𝓜) :
    (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj 𝓛 ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).obj 𝓜 :=
  have hle : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ hx => hVU hx
  (compIso (X.homOfLE_ι hle) 𝓛).symm ≪≫ (Scheme.Modules.pullback (X.homOfLE hle)).mapIso e ≪≫ compIso (X.homOfLE_ι hle) 𝓜

theorem nonempty_pullback_iso_of_isPullback (r : S) {𝓛 𝓜 : X.Modules}
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι).obj 𝓛 ≅
      (Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι).obj 𝓜)
    {Y : Scheme.{u}} (fY : Y ⟶ Spec (CommRingCat.of (Localization.Away r))) (w : Y ⟶ X)
    (hw : IsPullback w fY f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))))) :
    Nonempty ((Scheme.Modules.pullback w).obj 𝓛 ≅ (Scheme.Modules.pullback w).obj 𝓜) := by
  set ι := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) with hι
  haveI : IsOpenImmersion ι := IsOpenImmersion.of_isLocalization r
  haveI : IsOpenImmersion w := MorphismProperty.of_isPullback hw.flip inferInstance
  have hop : ι.opensRange = (PrimeSpectrum.basicOpen r : (Spec (CommRingCat.of S)).Opens) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r)
  have hr1 : Set.range (pullback.fst f ι) = Set.range (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι := by
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, hop]; rfl
  have hr : Set.range w = Set.range (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι := by
    rw [← hr1, ← hw.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr, Set.image_univ]
    exact (Scheme.homeoOfIso hw.isoPullback).surjective
  let φ := IsOpenImmersion.isoOfRangeEq w (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι hr
  have hφ : φ.hom ≫ (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι = w := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  exact ⟨(compIso hφ 𝓛).symm ≪≫ (Scheme.Modules.pullback φ.hom).mapIso e ≪≫ compIso hφ 𝓜⟩

end LocIsoGlob29

open LocIsoGlob29 in
theorem solution
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (M M' : X.Modules)
    (h : LocIsoOnBase f M M') :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧
      ∀ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))) (c : X' ⟶ X),
        IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))) →
        Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj M') := by
  classical

  have key : ∀ s : ↥(Spec (CommRingCat.of S)), ∃ r : S, s ∈ PrimeSpectrum.basicOpen r ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι).obj M ≅
        (Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)).ι).obj M') := by
    intro s
    obtain ⟨U, hsU, ⟨e⟩⟩ := h s
    obtain ⟨_, ⟨r, rfl⟩, hsr, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hsU U.isOpen
    exact ⟨r, hsr, ⟨restrictIso f (fun x hx => hrU hx) e⟩⟩
  choose r hr he using key
  let D : S → (Spec (CommRingCat.of S)).Opens := fun a => PrimeSpectrum.basicOpen a
  have hrD : ∀ s, s ∈ (D (r s) : Set ↥(Spec (CommRingCat.of S))) := fun s => hr s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s : ↥(Spec (CommRingCat.of S)) => (D (r s) : Set ↥(Spec (CommRingCat.of S))))
    (fun s => (D (r s)).isOpen) (fun s _ => Set.mem_iUnion.mpr ⟨s, hrD s⟩)
  set k := t.card with hk
  let idx : Fin k → ↥(Spec (CommRingCat.of S)) := fun i => (t.equivFin.symm i).1
  let rr : Fin k → S := fun i => r (idx i)
  have hspan : Ideal.span (Set.range rr) = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    apply top_le_iff.mp
    intro s _
    obtain ⟨s₀, hs₀t, hs₀⟩ : ∃ s₀ ∈ t, s ∈ (D (r s₀) : Set ↥(Spec (CommRingCat.of S))) := by
      have h__af := ht (Set.mem_univ s)
      simp [Set.mem_iUnion] at h__af
      exact h__af
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨s₀, hs₀t⟩, ?_⟩
    show s ∈ PrimeSpectrum.basicOpen (r (t.equivFin.symm (t.equivFin ⟨s₀, hs₀t⟩)).1)
    rw [Equiv.symm_apply_apply]
    exact hs₀
  refine ⟨k, rr, hspan, ?_⟩

  intro X' f' c hc
  let C : Fin k → Type u := fun i => Localization.Away (rr i)
  have halg : ∀ i, (Pi.evalRingHom C i).comp (algebraMap S (∀ i, C i)) = algebraMap S (C i) := fun i => RingHom.ext fun _ => rfl
  refine AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_forall_nonempty_pullback_iso_of_isPullback_pi C f'
    (fun i => pullback.snd f' (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))))
    (fun i => pullback.fst f' (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))))
    (fun i => IsPullback.of_hasPullback _ _) _ _ (fun i => ?_)

  have big : IsPullback (pullback.fst f' (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i))) ≫ c)
      (pullback.snd f' (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i)))) f
      (Spec.map (CommRingCat.ofHom (algebraMap S (C i)))) := by
    have := (IsPullback.of_hasPullback f' (Spec.map (CommRingCat.ofHom (Pi.evalRingHom C i)))).paste_horiz hc
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, halg] at this
  obtain ⟨e₀⟩ := he (idx i)
  obtain ⟨e⟩ := nonempty_pullback_iso_of_isPullback f (rr i) e₀ _ _ big
  exact ⟨compIso rfl M ≪≫ e ≪≫ (compIso rfl M').symm⟩
end S_AlgebraicGeometry_Polarisation_LocIsoOnBase_exists_forall_nonempty_pullback_iso_of_isPullback_pi_localizationAway
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.LocIsoOnBase.exists_forall_nonempty_pullback_iso_of_isPullback_pi_localizationAway
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (M M' : X.Modules)
    (h : LocIsoOnBase f M M') :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧
      ∀ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of (∀ i : Fin k, Localization.Away (r i)))) (c : X' ⟶ X),
        IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))) →
        Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_exists_forall_nonempty_pullback_iso_of_isPullback_pi_localizationAway.solution
end
section
namespace FermatProofs.S_Module_FaithfullyFlat_pi_and_finitePresentation_pi_of_span_eq_top

set_option autoImplicit false

open TensorProduct

theorem solution
    {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → S) (hg : Ideal.span (Set.range g) = ⊤)
    (C : ι → Type) [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)] [∀ i, Algebra (Localization.Away (g i)) (C i)]
    [∀ i, IsScalarTower S (Localization.Away (g i)) (C i)]
    (hff : ∀ i, Module.FaithfullyFlat (Localization.Away (g i)) (C i))
    (hfp : ∀ i, Algebra.FinitePresentation (Localization.Away (g i)) (C i)) :
    Module.FaithfullyFlat S (∀ i, C i) ∧ Algebra.FinitePresentation S (∀ i, C i) := by
  classical

  have hflat : ∀ i, Module.Flat S (C i) := fun i =>
    haveI : Module.Flat S (Localization.Away (g i)) := IsLocalization.flat _ (Submonoid.powers (g i))
    haveI : Module.Flat (Localization.Away (g i)) (C i) := (hff i).toFlat
    Module.Flat.trans S (Localization.Away (g i)) (C i)
  have hfpS : ∀ i, Algebra.FinitePresentation S (C i) := fun i =>
    haveI : Algebra.FinitePresentation S (Localization.Away (g i)) :=
      IsLocalization.Away.finitePresentation (g i)
    haveI := hfp i
    Algebra.FinitePresentation.trans S (Localization.Away (g i)) (C i)
  refine ⟨?_, inferInstance⟩

  haveI : Module.Flat S (∀ i, C i) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype S ι C).symm
  refine ⟨fun 𝔪 h𝔪 htop => ?_⟩

  obtain ⟨i, hi⟩ : ∃ i, g i ∉ 𝔪 := by
    by_contra hcon
    push Not at hcon
    apply h𝔪.ne_top
    rw [eq_top_iff, ← hg, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hcon i

  have hdisj : Disjoint (↑(Submonoid.powers (g i)) : Set S) ↑𝔪 := by
    rw [Set.disjoint_left]
    rintro x ⟨n, rfl⟩ hx
    exact hi (h𝔪.isPrime.mem_of_pow_mem n hx)
  have hprime : (𝔪.map (algebraMap S (Localization.Away (g i)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g i)) (Localization.Away (g i)) 𝔪 h𝔪.isPrime hdisj

  have hne : (𝔪.map (algebraMap S (Localization.Away (g i)))) • (⊤ : Submodule (Localization.Away (g i)) (C i)) ≠ ⊤ :=
    ((Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mp (hff i)).2 _ hprime.ne_top
  apply hne

  rw [Ideal.smul_top_eq_map] at htop ⊢
  rw [Submodule.restrictScalars_eq_top_iff] at htop ⊢
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have h1 : (Ideal.map (algebraMap S (∀ i, C i)) 𝔪).map (Pi.evalRingHom C i) = ⊤ := by
    rw [htop, Ideal.map_top]
  rw [Ideal.map_map] at h1
  convert h1 using 2
  ext s
  rfl
end S_Module_FaithfullyFlat_pi_and_finitePresentation_pi_of_span_eq_top
end FermatProofs
end
section

set_option autoImplicit false

theorem Module.FaithfullyFlat.pi_and_finitePresentation_pi_of_span_eq_top
    {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → S) (hg : Ideal.span (Set.range g) = ⊤)
    (C : ι → Type) [∀ i, CommRing (C i)] [∀ i, Algebra S (C i)] [∀ i, Algebra (Localization.Away (g i)) (C i)]
    [∀ i, IsScalarTower S (Localization.Away (g i)) (C i)]
    (hff : ∀ i, Module.FaithfullyFlat (Localization.Away (g i)) (C i))
    (hfp : ∀ i, Algebra.FinitePresentation (Localization.Away (g i)) (C i)) :
    Module.FaithfullyFlat S (∀ i, C i) ∧ Algebra.FinitePresentation S (∀ i, C i) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_FaithfullyFlat_pi_and_finitePresentation_pi_of_span_eq_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem solution
    {g d n : ℕ} (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S']
      [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S)
    (h : PolarisedAbelianScheme.Iso u u') (hu : Q S u) : Q S u' := by
  classical

  suffices key : ∀ (a b : PolarisedAbelianScheme g d n S), PolarisedAbelianScheme.Iso b a → Q S a → Q S b from
    key u u' ((AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans).2.1 _ _ h) hu
  intro a b hba ha
  obtain ⟨e, he, hmul, hP, hloc⟩ := hba

  obtain ⟨k, r, hr, hglob⟩ :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.exists_forall_nonempty_pullback_iso_of_isPullback_pi_localizationAway
      b.f ((Scheme.Modules.pullback e.hom).obj a.pol) b.pol hloc

  haveI hff : Module.FaithfullyFlat S (∀ i : Fin k, Localization.Away (r i)) :=
    Module.faithfullyFlat_pi_localizationAway_of_span_eq_top r hr
  haveI : ∀ i : Fin k, Algebra.Etale S (Localization.Away (r i)) := fun i =>
    Algebra.Etale.of_isLocalizationAway (r i)
  have hfp : Algebra.FinitePresentation S (∀ i : Fin k, Localization.Away (r i)) :=
    (Module.FaithfullyFlat.pi_and_finitePresentation_pi_of_span_eq_top r hr
      (fun i => Localization.Away (r i)) (fun _ => inferInstance) (fun _ => inferInstance)).2
  haveI : Algebra.Etale S (∀ i : Fin k, Localization.Away (r i)) := ⟨inferInstance, hfp⟩

  obtain ⟨v, hv⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_univ
    (algebraMap S (∀ i : Fin k, Localization.Away (r i))) b
  obtain ⟨c, hc, hcmul, hcP, ⟨ι⟩⟩ := hv
  obtain ⟨κ⟩ := hglob v.A v.f c hc

  have hcart : IsPullback (c ≫ e.hom) v.f a.f
      (Spec.map (CommRingCat.ofHom (algebraMap S (∀ i : Fin k, Localization.Away (r i))))) := by
    have t : IsPullback e.hom b.f a.f (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
    simpa using hc.paste_horiz t
  have hav : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) a v := by
    refine ⟨c ≫ e.hom, hcart, ?_, ?_, ?_⟩
    · intro T t' x y
      rw [← Category.assoc, hcmul, hmul]
      congr 2
    · intro i
      rw [← Category.assoc, hcP, Category.assoc, hP]
    · exact ⟨((Scheme.Modules.pullbackComp c e.hom).app a.pol).symm ≪≫ κ ≪≫ ι⟩
  have hbv : PolarisedAbelianScheme.IsPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) b v :=
    ⟨c, hc, hcmul, hcP, ⟨ι⟩⟩
  exact hQdesc (∀ i : Fin k, Localization.Away (r i)) b v hbv (property_baseChange _ a v hav ha)
end S_AlgebraicGeometry_PolarisedAbelianScheme_of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale
    {g d n : ℕ} (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S']
      [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S)
    (h : PolarisedAbelianScheme.Iso u u') (hu : Q S u) : Q S u' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale.solution
end

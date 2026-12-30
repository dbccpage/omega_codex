import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.IntegralConnectedness
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.SpecialFibre
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace HenselianPuncturedAcyclicity
variable {Λ : Type} [Field Λ]

theorem ring_side {B R A L : Type} [CommRing B] [HenselianLocalRing B] [CommRing A] [Field L]
    (s : B) (hs : s ∈ IsLocalRing.maximalIdeal B) (J : Ideal B) (hJ : J ≤ Ideal.span {s} * J)
    [CommRing R] [Algebra B R] [IsLocalization.Away s R] (f : R →+* A) (hf : f.IsIntegral) (ι : A →+* L)
    (hi : Function.Injective ι) (hcl : ∀ y : L, ι.IsIntegralElem y → y ∈ ι.range) :
    ConnectedSpace (PrimeSpectrum (A ⧸ J.map (f.comp (algebraMap B R)))) := by
  let _ : Algebra R A := f.toAlgebra
  let _ : Algebra B A := (f.comp (algebraMap B R)).toAlgebra
  have : IsScalarTower B R A := .of_algebraMap_eq' rfl
  let _ : Algebra A L := ι.toAlgebra
  let _ : Algebra B L := (ι.comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A L := .of_algebraMap_eq' rfl
  have : Nontrivial A := ι.domain_nontrivial
  refine IntegralQuotientConnected.conn (L := L) hs hJ (fun x => ?_) hi hcl
  obtain ⟨⟨_, n, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (R := B) (Rₘ := R) (Submonoid.powers s) x (hf x)
  refine ⟨n, ?_⟩
  simpa [Submonoid.smul_def, Algebra.smul_def] using h

theorem core {n : ℕ} [Tor Λ n] {B : Type} [CommRing B] [HenselianLocalRing B] (s : B)
    (hs : s ∈ IsLocalRing.maximalIdeal B) (J : Ideal B) (hJ : J ≤ Ideal.span {s} * J) {Y Z' : SmallScheme₂} {L : Type}
    [Field L] (η : Sp L ⟶ Y) (ν : Y ⟶ Sp (Localization.Away s)) [IsIntegralHom ν] (a' : Z' ⟶ Y)
    (ν' : Z' ⟶ Sp (Localization.Away s ⧸ J.map (algebraMap B (Localization.Away s)))) (h : IsAbsolutelyIntegrallyClosed η)
    (sq : IsPullback ν' a' (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) ν)
    (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst a' M).Acyc := by
  have := h.int
  have : IsAffine Y := isAffine_of_isAffineHom ν
  have : IsClosedImmersion a' := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)
  have : IsAffine Z' := isAffine_of_isAffineHom a'
  let f0 : Localization.Away s →+* Γ(Y, ⊤) := ν.appTop.hom.comp (Scheme.ΓSpecIso (.of (Localization.Away s))).inv.hom
  have hν : ν = Y.isoSpec.hom ≫ specMapOfRingHom₂ f0 := by
    have e := Scheme.toSpecΓ_naturality ν
    rw [← Scheme.isoSpec_hom, ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom] at e
    have e2 := congrArg (· ≫ Spec.map (Scheme.ΓSpecIso (.of (Localization.Away s))).inv) e
    simp only [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id] at e2
    rw [e2]; rfl
  have hint : IsIntegralHom (specMapOfRingHom₂ f0) := by
    have e : specMapOfRingHom₂ f0 = Y.isoSpec.inv ≫ ν := by rw [hν, Iso.inv_hom_id_assoc]
    rw [e]; infer_instance
  have hf0 : f0.IsIntegral := IsIntegralHom.SpecMap_iff.1 hint
  have e0 : ⊤ ≤ η ⁻¹ᵁ (⊤ : Y.Opens) := fun _ _ => trivial
  have hconn := ring_side s hs J hJ f0 hf0 (AffineLineCharts.iota η ⊤ e0) (h.injective' ⊤ e0)
    (fun y hy => h.icl ⊤ e0 (isAffineOpen_top Y) y hy)
  set I' := J.map (f0.comp (algebraMap B (Localization.Away s))) with hI'
  have hr : ∀ y : Y, y ∈ Set.range a' ↔ I' ≤ (Y.isoSpec.hom y).asIdeal := by
    intro y
    have e1 : (ν y).asIdeal = (Y.isoSpec.hom y).asIdeal.comap f0 := by rw [hν]; rfl
    rw [hI', ← Ideal.map_map, Ideal.map_le_iff_le_comap, ← e1]
    constructor
    · rintro ⟨z, rfl⟩ r hr
      have e2 : ν (a' z) = specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s)))) (ν' z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
      rw [e2]
      change Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))) r ∈ (ν' z).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hr]
      exact zero_mem _
    · intro hle
      have : ν y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) := by
        rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
        exact hle
      obtain ⟨u, hu⟩ := this
      obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback sq u y hu
      exact ⟨z, hz⟩
  have hrng : Set.range ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) =
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I')) := by
    rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact (hr (a' z)).1 ⟨z, rfl⟩
    · intro hp
      obtain ⟨y, rfl⟩ := Y.isoSpec.hom.surjective p
      obtain ⟨z, rfl⟩ := (hr y).2 hp
      exact ⟨z, rfl⟩
  have hind : Topology.IsInducing ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) :=
    (a' ≫ Y.isoSpec.hom).isClosedEmbedding.isInducing
  have hpre : PreconnectedSpace Z' := by
    refine ⟨hind.isPreconnected_image.1 ?_⟩
    rw [Set.image_univ, hrng]
    exact isPreconnected_range (PrimeSpectrum.continuous_comap _)
  have hne : Nonempty Z' := by
    obtain ⟨p⟩ := hconn.toNonempty
    have : PrimeSpectrum.comap (Ideal.Quotient.mk I') p ∈ Set.range ((a' ≫ Y.isoSpec.hom : Z' ⟶ Spec (.of Γ(Y, ⊤))) : Z' → PrimeSpectrum Γ(Y, ⊤)) :=
      hrng ▸ ⟨p, rfl⟩
    exact ⟨this.choose⟩
  have hsurj : Function.Surjective a'.appTop.hom := a'.app_surjective ⊤ (isAffineOpen_top Y)
  exact AffineLineCharts.acyc_of_fibre (N := n) h a' M hne (fun f y y' => f.apply_eq_of_preconnectedSpace y y')
    (fun q hq => acyclic_const_isAffine_of_isAbsIntClosedQuotient (n := n) (AffineLineCharts.isAbsIntClosedQuotient_of_surjective₂ (h.isAbsIntClosedQuotient_of_isAffineOpen ⊤ (isAffineOpen_top Y)) _ hsurj) M q hq)

end HenselianPuncturedAcyclicity

theorem henselian_localization_quotient_acyclic {n : ℕ} (Λ : Type) [Field Λ] [Tor Λ n] : StK1 Λ := by
  intro B _ _ s J hs hJ K hK hV m
  have ha : AcycMap Λ (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s))))) :=
    gabber _ fun Y Z' L _ η ν _ a' ν' h sq M => HenselianPuncturedAcyclicity.core s hs J hJ η ν a' ν' h sq M
  have hz : IsZero ((derivedEtalePullback Λ (specMapOfRingHom₂ (Ideal.Quotient.mk (J.map (algebraMap B (Localization.Away s)))))).obj K) :=
    isZero_of_small _ fun x _ => (hV (x.map _) (by
      intro r hr
      change Ideal.Quotient.mk _ r ∈ x.pt.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hr]
      exact zero_mem _)).of_iso ((derivedPullbackCompIso Λ x.x _ _ rfl).app K)
  have := subsingleton_HH_of_isZero hz m
  exact ((ha K hK) m m (zero_add m)).1.subsingleton
end EtaleDuality

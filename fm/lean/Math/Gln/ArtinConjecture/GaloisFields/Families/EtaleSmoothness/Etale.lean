import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.EtalePoint
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
set_option autoImplicit false
set_option linter.style.haveILetI false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

theorem etale_tr {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R' A'] (e : R ≃+* R') (f : A ≃+* A') (hf : ∀ r, f (algebraMap R A r) = algebraMap R' A' (e r))
    (Q : Ideal A) [Q.IsPrime] (h : Algebra.IsEtaleAt R' (Q.comap f.symm.toRingHom)) : Algebra.IsEtaleAt R Q := by
  set Q' := Q.comap f.symm.toRingHom with hQ'
  have hM : Q.primeCompl.map f.toMonoidHom = Q'.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, hQ', Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨f.symm x, hx, by simp⟩
  let g : Localization.AtPrime Q ≃+* Localization.AtPrime Q' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime Q') f hM
  letI iR : Algebra R R' := e.toRingHom.toAlgebra
  letI iL : Algebra R (Localization.AtPrime Q') :=
    ((algebraMap R' (Localization.AtPrime Q')).comp e.toRingHom).toAlgebra
  haveI : IsScalarTower R R' (Localization.AtPrime Q') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale R R' :=
    Algebra.FormallyEtale.of_equiv (R := R) (A := R) (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  haveI : Algebra.FormallyEtale R' (Localization.AtPrime Q') := h
  haveI : Algebra.FormallyEtale R (Localization.AtPrime Q') := Algebra.FormallyEtale.comp R R' _
  refine Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := g.symm) ?_)
  intro r
  apply g.injective
  rw [RingEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q),
    IsLocalization.ringEquivOfRingEquiv_eq, hf, ← IsScalarTower.algebraMap_apply]
  rfl

def trivialCharacterAugmentation {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B) :
    A.AxisIwasawaAlgebra c →+* PadicAlgCl B.p :=
  (ArtinGalois.Fam.Oof B c.Ep).subtype.comp (Iwasawa.aug c.O A.Wax).toRingHom

theorem evI_one_trivialCharacterAugmentation {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B) :
    A.EvI 1 (trivialCharacterAugmentation A c) := by
  refine ⟨fun o => ?_, fun g => ?_⟩
  · simp [trivialCharacterAugmentation]
  · simp [trivialCharacterAugmentation]

variable [ArtinGalois.Fam.CanP]

theorem et_of (hF : FIn) {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p}
    (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.et 𝓦 := by
  intro i k
  obtain ⟨hd, eI, hco, hax, -⟩ := hW.ax i k
  have hs := hW.seed i (hW.c k) (hW.big k)
  obtain ⟨χ, -, -, hAp⟩ := (hW.a i k).cl 1 (trivialCharacterAugmentation (hW.A i) (hW.c k)) (hW.φ i) IsOfFinOrder.one
    (evI_one_trivialCharacterAugmentation _ _) hs.2.2.2
  have hX : ∀ s, MvPowerSeries.constantCoeff s = 0 → trivialCharacterAugmentation (hW.A i) (hW.c k) (eI s) = 0 := by
    intro s hs0
    have hmem : s ∈ Ideal.span (Set.range MvPowerSeries.X) := by
      rw [← ArtinSoluble.CA.ker_constantCoeff, RingHom.mem_ker]; exact hs0
    have hle : Ideal.span (Set.range (MvPowerSeries.X : Fin _ → WeightAlgebra (𝓦.cf k) (𝓦.D i).d)) ≤
        RingHom.ker ((trivialCharacterAugmentation (hW.A i) (hW.c k)).comp eI.toRingHom) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply]
      have h1 := (𝓦.ax i k).univ.1 j
      have h2 := hco.2 (𝓦.ax i k).θ (𝓦.ax i k).univ (.ofAdd (Pi.single j 1))
      have h3 : (MvPowerSeries.X j : WeightAlgebra (𝓦.cf k) (𝓦.D i).d) = ((𝓦.ax i k).θ (.ofAdd (Pi.single j 1)) : _) - 1 := by
        rw [h1]; ring
      rw [h3]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, h2]
      simp [trivialCharacterAugmentation]
    exact hle hmem
  set l := hW.l₀ i k
  let Q : Ideal (hW.𝓕 i k).TT := (𝓦.ax i k).seed.comap l.eT.symm.toRingHom
  have hQ : Q ≤ RingHom.ker ((trivialCharacterAugmentation (hW.A i) (hW.c k)).comp (hW.a i k).α) := by
    intro t ht
    have ht' : MvPowerSeries.constantCoeff ((𝓦.ax i k).ax (l.eT.symm t)) = 0 := ht
    rw [RingHom.mem_ker, RingHom.comp_apply]
    have := hX _ ht'
    rwa [hax, RingEquiv.apply_symm_apply] at this
  have hE := ArtinGaloisProofs.F12_one.p_et hF.up hF.familyThroughAnchorTheorems₂ B (hW.D i) (hW.c k) (hW.𝔊 i k) (hW.φ i) (hW.𝓕 i k) Q χ _ _
    hAp hQ
  exact etale_tr (hW.e i k) l.eT l.alg _ hE

end ArtinGaloisProofs.rk_l2

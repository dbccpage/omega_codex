import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

theorem iwasawa_isNoetherian_isDomain_normal (p : ℕ) (O : Type) [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
    [ArtinSoluble.PComplete p O] (G : Type) [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] [IsMulTorsionFree G] :
    IsNoetherianRing (ArtinSoluble.Iwasawa O G) ∧ IsDomain (ArtinSoluble.Iwasawa O G) ∧ IsIntegrallyClosed (ArtinSoluble.Iwasawa O G) := by
  classical
  refine ⟨inferInstance, inferInstance, ?_⟩
  have : Fact p.Prime := ⟨ArtinSoluble.IsFiniteZpModule.prime G⟩
  obtain ⟨n, ⟨e⟩⟩ := ArtinSoluble.IsFiniteZpModule.exists_basis (p := p) G
  have : IsIntegrallyClosed (MvPowerSeries (Fin n) O) := ArtinSoluble.CA.isIntegrallyClosed_mvPowerSeries (Fin n)
  exact IsIntegrallyClosed.of_equiv (ArtinSoluble.Iwasawa.coords O e).toRingEquiv.symm

theorem transport {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsNoetherianRing S ∧ IsDomain S ∧ IsIntegrallyClosed S) :
    IsNoetherianRing R ∧ IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨isNoetherianRing_of_ringEquiv S e.symm, e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

theorem coef_normal {B : Base} (c : Coef B) (G : Type) [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G]
    [IsMulTorsionFree G] :
    IsNoetherianRing (ArtinSoluble.Iwasawa c.O G) ∧ IsDomain (ArtinSoluble.Iwasawa c.O G) ∧ IsIntegrallyClosed (ArtinSoluble.Iwasawa c.O G) := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  exact iwasawa_isNoetherian_isDomain_normal B.p c.O G

theorem base_normal {B : Base} {D : Datum B} {c : Coef B} (b : Bse D c) :
    IsNoetherianRing b.A ∧ IsDomain b.A ∧ IsIntegrallyClosed b.A := by
  have hw := (ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D)
  have := hw.1
  have := hw.2
  rcases b.kind with ⟨e, -⟩ | ⟨b', e, -, -, -⟩
  · exact transport e (coef_normal c (WeightGroup D × Dg D))
  · exact transport e (coef_normal b'.c' (WeightGroup D))

end ArtinGaloisProofs.f6_63v

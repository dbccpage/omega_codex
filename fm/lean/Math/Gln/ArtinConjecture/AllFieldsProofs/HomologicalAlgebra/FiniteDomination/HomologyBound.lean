import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.ChainEndomorphismHomologyBound

open CategoryTheory Limits

lemma homologyMap_eq_zero {V : Type*} [Category V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex V c} (ψ : K ⟶ L) (i : ι) (h : ψ.f i = 0)
    [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap ψ i = 0 := by
  have hc : HomologicalComplex.cyclesMap ψ i = 0 := by
    rw [← cancel_mono (L.iCycles i), HomologicalComplex.cyclesMap_i, h]
    simp
  rw [← cancel_epi (K.homologyπ i), HomologicalComplex.homologyπ_naturality, hc]
  simp

lemma isZero_homology {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] {ι : Type*}
    {c : ComplexShape ι} {K : HomologicalComplex V c} (ψ : K ⟶ K) (hψ : Homotopy ψ (𝟙 K)) (i : ι)
    (h : ψ.f i = 0) [K.HasHomology i] : IsZero (K.homology i) := by
  rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← hψ.homologyMap_eq i,
    homologyMap_eq_zero ψ i h]

end ArtinAllFieldsLemmas.ChainEndomorphismHomologyBound

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits

theorem resBound_holds : ArtinAllFieldsProofs.Dim.ResBound := by
  classical
  unfold ArtinAllFieldsProofs.Dim.ResBound
  intro Γ _ P φ L hφ hvan A _ ρ i hi
  refine IsZero.of_iso ?_ (groupHomologyIso (Rep.of ρ) i P)
  let F := (Rep.coinvariantsTensor ℤ Γ).obj (Rep.of ρ)
  have h : Homotopy φ (𝟙 P.complex) :=
    ProjectiveResolution.liftHomotopy (𝟙 _) φ (𝟙 P.complex) (by simp [hφ]) (by simp)
  refine ArtinAllFieldsLemmas.ChainEndomorphismHomologyBound.isZero_homology
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
    ((F.mapHomotopy h).trans (Homotopy.ofEq (by simp [F]))) i ?_
  rw [Functor.mapHomologicalComplex_map_f, hvan i hi.le, Functor.map_zero]

end ArtinAllFieldsProofs.Dim

end

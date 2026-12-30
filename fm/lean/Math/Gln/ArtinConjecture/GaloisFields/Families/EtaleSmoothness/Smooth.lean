import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

def NuOpen : Prop := ∀ [ArtinGalois.Fam.CanP], FIn → ∀ (B : ArtinGalois.Fam.Base) (D D' : ArtinGalois.Fam.Datum B) (L : ArtinGalois.Fam.DatumLiesOver D D'),
  ∃ n : ℕ, ∀ g : ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D, ∃ g', L.ν g' = g ^ B.p ^ n

def AxisPrimeUnderGenerated : Prop := ∀ [ArtinGalois.Fam.CanP] (B : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum B) (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B)
  (k : PadicCoefficientRing₂ B.p) (m d : ℕ) (hd : d = A.dW) (b : Bas D m) (e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (eI : WeightAlgebra k d ≃+* A.AxisIwasawaAlgebra c)
  (j : ArtinGalois.Fam.WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j), k.O = ArtinGalois.Fam.Oof B c.Ep → IsCoord c k b.b e →
  IsCoord c k (fun y => (Multiplicative.ofAdd fun i => y.toAdd (Fin.cast hd.symm i) : A.Wax)) eI →
  Function.Injective j → j.range.FiniteIndex →
  ∀ θS : PadicIntPower B.p m →* (WeightAlgebra k m)ˣ, IsUniv θS → ∀ θI : PadicIntPower B.p d →* (WeightAlgebra k d)ˣ, IsUniv θI →
  ∃ J : Set (Fin m), RingHom.ker ((MvPowerSeries.map (residue k.O)).comp ((eI.symm.toRingHom.comp
      (ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id _) (j.comp (MonoidHom.fst _ _)) (hj.1.comp continuous_fst))).comp e.toRingHom)) =
    (maximalIdeal k.O).map MvPowerSeries.C ⊔ Ideal.span (MvPowerSeries.X '' J)

theorem iwasawaAlgebraMap_of₄ {O G G' : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [CommGroup G']
    [TopologicalSpace G'] (φ : G →* G') (hφ : Continuous φ) (g : G) :
    ArtinGalois.Fam.iwasawaAlgebraMap (RingHom.id O) φ hφ (Iwasawa.of O g) = Iwasawa.of O (φ g) := by
  simp [ArtinGalois.Fam.iwasawaAlgebraMap]
  rfl

variable [ArtinGalois.Fam.CanP]

set_option maxHeartbeats 800000 in
theorem law_und_of_axisPrimeUnderGenerated (hF : FIn) (hC : K_coord) (hU : AxisPrimeUnderGenerated) {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p}
    (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.und 𝓦 := by
  intro i k
  obtain ⟨hd, eI, hco, hax, -⟩ := hW.ax i k
  set a := hW.a i k
  set l := hW.l₀ i k
  have hji := (hF.axisWeightMapUnique₂ B (hW.D i) (hW.A i)).2 a.j a.hj
  obtain ⟨⟨θS, hθS, -⟩, -⟩ := (hC hF B).2.2.1 (hW.c k) (𝓦.cf k) (hW.hk k) _ (𝓦.m i) (hW.bas i).b
  obtain ⟨J, hJ⟩ := hU B (hW.D i) (hW.A i) (hW.c k) (𝓦.cf k) (𝓦.m i) (𝓦.D i).d hd (hW.bas i) (hW.e i k) eI
    a.j a.hj (hW.hk k) (hW.he i k) hco hji.1 hji.2 θS hθS (𝓦.ax i k).θ (𝓦.ax i k).univ
  refine ⟨J, ?_⟩
  rw [← hJ, AxOn.P, RingHom.comap_ker]
  congr 1
  ext1 s
  simp only [AxOn.red, RingHom.comp_apply]
  congr 1
  apply eI.injective
  rw [hax, l.alg, a.αS]
  simp

set_option maxHeartbeats 800000 in
theorem law_smooth_of_norm_open (hF : FIn) (hν : NuOpen) {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p}
    (hW : IsPadicFamilySystem Δ D₀ 𝓦) : FamilySystemLaws.smoothnessLaw 𝓦 := by
  intro i' i h k θ' θ hθ' hθ
  obtain ⟨n, hn⟩ := hν hF B (hW.D i) (hW.D i') (hW.L h)
  refine ⟨n, fun x => ?_⟩
  obtain ⟨g', hg'⟩ := hn ((hW.bas i).b x)
  refine ⟨(hW.bas i').b.symm g', ?_⟩
  have e1 := hW.sm h k (θ' ((hW.bas i').b.symm g'))
  have e2 := (hW.he i' k).2 θ' hθ' ((hW.bas i').b.symm g')
  have e3 := (hW.he i k).2 θ hθ (x ^ B.p ^ n)
  apply (hW.e i k).injective
  rw [e1, e2, e3, ArtinGalois.Fam.DatumLiesOver.sm, iwasawaAlgebraMap_of₄, ContinuousMulEquiv.apply_symm_apply, hg']
  simp only [map_pow]
end ArtinGaloisProofs.rk_l2

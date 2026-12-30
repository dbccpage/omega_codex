import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Coordinates


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem abelRelationGenusZero_of_levelsExist_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hDB : GenusZeroDataExistenceAtEveryPrime p) (hFM : AbelRelationFormalPartAtEveryPrime p) (hDT : EigensectionDeterminantLimitAtEveryPrime p) (hL : LevelPropertiesAtEveryPrime p)
    (hCH : ChowFormExistence p) (hI : ImplicitDifferentialTrdegOne p) : AbelRelationGenusZeroAtEveryPrime p := by
  intro X hg hn hNS M z hF
  have hA := abel_relation_at_point_atEveryPrime hC hG hDB hFM hDT X hg hn hNS M z hF
  refine ⟨fun XX hXX => ?_, fun hLv => ?_⟩
  · obtain ⟨N, hh, μ, -, -, -, -, -, h⟩ := hA
    exact ⟨(h XX hXX).1, N, fun _ => GaussFieldAbelConverse.zc p hh, μ, (h XX hXX).2⟩
  obtain ⟨δ, Y, h0, -, hCrv, hV, hform⟩ := hL X M z hF hLv hA
  have h1 := (hCH _ _ δ z.G.θ Y z.IsVisible₂ hCrv hV).1
  refine ⟨⟨Y ⟨0, h0⟩, (hV _).2 ⟨(hCrv.2.1 _).1, _, 1, (one_smul _ _).symm⟩⟩,
    fun y hy => ⟨(h1 y hy).1, (h1 y hy).2, fun XX hXX u hu => ?_⟩⟩
  obtain ⟨g, v, hg⟩ := hform y hy XX hXX
  obtain ⟨q, hq⟩ := hI _ _ (h1 y hy).1 u v fun a ha => hu ((z.G.memIffMemRangeEmbedding _).2 ⟨a, ha⟩)
  refine ⟨fun j => g j * q, fun φ y' hy' hφ hθ L x0 F hL D hD hr j k => ?_⟩
  rw [hg φ y' ((h1 y hy).2 y' hy' (spec_of_algHom_ratio hy.1 φ hφ) hθ).1 hφ L x0 F hL D hD hr j k,
    hq φ L (D k) hr (hD k).2.1 (hD k).2.2.1 fun a => (hD k).2.2.2.1 _ ((z.G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩), map_mul,
    mul_assoc]

theorem chowFormGenusZero_of_levelsExist_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hDB : GenusZeroDataExistenceAtEveryPrime p) (hFM : AbelRelationFormalPartAtEveryPrime p) (hDT : EigensectionDeterminantLimitAtEveryPrime p) (hL : LevelPropertiesAtEveryPrime p)
    (hCH : ChowFormExistence p) : ChowFormGenusZeroAtEveryPrime p := by
  intro X hg hn hNS M z hF hLv
  obtain ⟨δ, Y, -, hδ, hCrv, hV, -⟩ := hL X M z hF hLv (abel_relation_at_point_atEveryPrime hC hG hDB hFM hDT X hg hn hNS M z hF)
  obtain ⟨Ch, h⟩ := (hCH _ _ δ z.G.θ Y z.IsVisible₂ hCrv hV).2
  exact ⟨δ, Ch, hδ, h⟩

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Tp

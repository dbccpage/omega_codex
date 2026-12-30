import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.ProductsOfLinearForms

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem spec_of_algHom_ratio {CC : Type} [Field CC] [Algebra ℂ_[p] CC] {n : ℕ} {y y' : Fin n → CC} (hy : y ≠ 0)
    (φ : L0.Rat p y →ₐ[ℂ_[p]] CC) (hφ : ∀ (j k : Fin n) (r : L0.Rat p y), (r : CC) = y j / y k → φ r = y' j / y' k) :
    Spec p y y' := by
  intro k f hf h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
  have ha' : y' a ≠ 0 := fun h => by
    have := hφ a a 1 (by rw [div_self ha]; rfl)
    rw [map_one, h, div_zero] at this
    exact one_ne_zero this
  let r : Fin n → L0.Rat p y := fun j => ⟨y j / y a, IntermediateField.subset_adjoin _ _ ⟨j, a, rfl⟩⟩
  have h1 : aeval r f = 0 := by
    apply (L0.Rat p y).val.injective
    have := Pl.aeval_mul_of_isHomogeneous₃ f hf (y a)⁻¹ y
    rw [h0, mul_zero] at this
    change (L0.Rat p y).val (aeval r f) = (L0.Rat p y).val 0
    rw [map_zero, ← this, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext j
    exact div_eq_inv_mul _ _
  have h2 := Pl.aeval_mul_of_isHomogeneous₃ f hf (y' a)⁻¹ y'
  have h3 : aeval (fun j => (y' a)⁻¹ * y' j) f = φ (aeval r f) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext j
    rw [hφ j a (r j) rfl, div_eq_inv_mul]
  rw [h3, h1, map_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ha'))

theorem abelRelationGenusZero_of_levelsExist (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hDB : GenusZeroDataExistence p) (hFM : AbelRelationFormalPart p) (hDT : EigensectionDeterminantLimit p) (hL : LevelProperties p)
    (hCH : ChowFormExistence p) (hI : ImplicitDifferentialTrdegOne p) : AbelRelationGenusZero p := by
  intro X hg hn hNS M z hF
  have hA := abel_relation_at_point hC hG hDB hFM hDT X hg hn hNS M z hF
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

theorem chowFormGenusZero_of_levelsExist (hC : InC p) (hG : GaussFieldCocycleHypotheses p) (hDB : GenusZeroDataExistence p) (hFM : AbelRelationFormalPart p) (hDT : EigensectionDeterminantLimit p) (hL : LevelProperties p)
    (hCH : ChowFormExistence p) : ChowFormGenusZero p := by
  intro X hg hn hNS M z hF hLv
  obtain ⟨δ, Y, -, hδ, hCrv, hV, -⟩ := hL X M z hF hLv (abel_relation_at_point hC hG hDB hFM hDT X hg hn hNS M z hF)
  obtain ⟨Ch, h⟩ := (hCH _ _ δ z.G.θ Y z.IsVisible₂ hCrv hV).2
  exact ⟨δ, Ch, hδ, h⟩
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Tp

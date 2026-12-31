import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.SphericalCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section good
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) [Z.μ.IsMulRightInvariant]

def HeckeCoordinateRelation (x : PlaceCartanIndex Sg r → ℂ) {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (μ : Fin r → ℤ) (j : ℕ) : Prop :=
  ∑ x' ∈ DoubleCosetRepresentatives₈ v (gi v r j), ((doubleCosetDegree v (tμ r v μ * x') : ℂ))⁻¹ * x (ix Sg hv (tμ r v μ * x')) =
    ((doubleCosetDegree v (tμ r v μ) : ℂ))⁻¹ * (x (ix Sg hv (tμ r v μ)) * x (ix Sg hv (gi v r j)))

def Good (x : PlaceCartanIndex Sg r → ℂ) : Prop :=
  (∀ p q : PlaceCartanIndex Sg r, CartanHeckeOperator Z Sg p = CartanHeckeOperator Z Sg q → x p = x q) ∧
  (∀ p : PlaceCartanIndex Sg r, CartanHeckeOperator Z Sg p = 1 → x p = 1) ∧
  (∀ p q : PlaceCartanIndex Sg r, star (CartanHeckeOperator Z Sg p) = CartanHeckeOperator Z Sg q → star (x p) = x q) ∧
  (∀ (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg) (μ : Fin r → ℤ) (j : Fin (r + 1)), HeckeCoordinateRelation Sg x hv μ j) ∧
  (∀ (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg), x (ix Sg hv (gi v r r)) * x (ix Sg hv (gi v r r)⁻¹) = 1)

variable {Z Sg} {Φ : ((PlaceCartanIndex Sg r → ℂ) → ℂ) → HS Z Sg →L[ℂ] HS Z Sg} {μ : HS Z Sg → Measure (PlaceCartanIndex Sg r → ℂ)}
  (hS : SpecOut (CartanHeckeOperator Z Sg) Φ μ) (w : HS Z Sg)
include hS

theorem g1 : ∀ᵐ x ∂μ w, ∀ p q : PlaceCartanIndex Sg r, CartanHeckeOperator Z Sg p = CartanHeckeOperator Z Sg q → x p = x q := by
  have hc := ae_crd_eq_apply hS w
  rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
  by_cases h : CartanHeckeOperator Z Sg p = CartanHeckeOperator Z Sg q
  · filter_upwards [rel_eq Z Sg hS (BM_crd_apply p) (BM_crd_apply q) (by rw [apply_crd_eq_operator hS, apply_crd_eq_operator hS, h]) w, hc] with x hx hx' _
    rw [← hx' p, ← hx' q]; exact hx
  · exact ae_of_all _ fun x h' => absurd h' h

theorem g2 : ∀ᵐ x ∂μ w, ∀ p : PlaceCartanIndex Sg r, CartanHeckeOperator Z Sg p = 1 → x p = 1 := by
  have hc := ae_crd_eq_apply hS w
  rw [ae_all_iff]; intro p
  by_cases h : CartanHeckeOperator Z Sg p = 1
  · filter_upwards [rel_eq Z Sg hS (BM_crd_apply p) boundedMeasurable_one₂ (by rw [apply_crd_eq_operator hS, h, hS.1]) w, hc] with x hx hx' _
    rw [← hx' p]; simpa using hx
  · exact ae_of_all _ fun x h' => absurd h' h

theorem g3 : ∀ᵐ x ∂μ w, ∀ p q : PlaceCartanIndex Sg r, star (CartanHeckeOperator Z Sg p) = CartanHeckeOperator Z Sg q → star (x p) = x q := by
  have hc := ae_crd_eq_apply hS w
  rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
  by_cases h : star (CartanHeckeOperator Z Sg p) = CartanHeckeOperator Z Sg q
  · have hb : IsBoundedMeasurable₃ (star (boundedCoordinate (CartanHeckeOperator Z Sg) p)) := by
      obtain ⟨hm, B, hB⟩ := BM_crd_apply (T := CartanHeckeOperator Z Sg) p
      exact ⟨continuous_star.measurable.comp hm, B, fun x => by simpa using hB x⟩
    have e : Φ (star (boundedCoordinate (CartanHeckeOperator Z Sg) p)) = Φ (boundedCoordinate (CartanHeckeOperator Z Sg) q) := by
      rw [(hS.2.2 _ (BM_crd_apply p)).2.1, apply_crd_eq_operator hS, apply_crd_eq_operator hS, h]
    filter_upwards [rel_eq Z Sg hS hb (BM_crd_apply q) e w, hc] with x hx hx' _
    rw [← hx' p, ← hx' q]; simpa using hx
  · exact ae_of_all _ fun x h' => absurd h' h

set_option maxHeartbeats 800000 in
theorem ae_heckeCoordinateRelation {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) (μ' : Fin r → ℤ) (j : ℕ) : ∀ᵐ x ∂μ w, HeckeCoordinateRelation Sg x hv μ' j := by
  have hc := ae_crd_eq_apply hS w
  have hs := Φ_sum Z Sg hS (DoubleCosetRepresentatives₈ v (gi v r j))
    (fun x' => ((doubleCosetDegree v (tμ r v μ' * x') : ℂ))⁻¹ • boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (tμ r v μ' * x')))
    (fun x' => boundedMeasurable_smul₂ _ (BM_crd_apply _))
  have hm' : IsBoundedMeasurable₃ (((doubleCosetDegree v (tμ r v μ') : ℂ))⁻¹ •
      (boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (tμ r v μ')) * boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (gi v r j)))) :=
    boundedMeasurable_smul₂ _ (boundedMeasurable_mul₅ (BM_crd_apply _) (BM_crd_apply _))
  have e : Φ (∑ x' ∈ DoubleCosetRepresentatives₈ v (gi v r j), ((doubleCosetDegree v (tμ r v μ' * x') : ℂ))⁻¹ • boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (tμ r v μ' * x'))) =
      Φ (((doubleCosetDegree v (tμ r v μ') : ℂ))⁻¹ •
        (boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (tμ r v μ')) * boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (gi v r j)))) := by
    rw [hs.2, Φ_smul hS (boundedMeasurable_mul₅ (BM_crd_apply _) (BM_crd_apply _)), Φ_mul hS (BM_crd_apply _) (BM_crd_apply _), apply_crd_eq_operator hS, apply_crd_eq_operator hS,
      ← heckeOperator_eq_cartanHeckeOperator, ← heckeOperator_eq_cartanHeckeOperator, ← Top_opRel Z Sg hv (tμ r v μ') (gi v r j)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Φ_smul hS (BM_crd_apply _), apply_crd_eq_operator hS, ← heckeOperator_eq_cartanHeckeOperator]
  filter_upwards [rel_eq Z Sg hS hs.1 hm' e w, hc] with x hx hx'
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hx'] at hx
  exact hx

theorem g4 : ∀ᵐ x ∂μ w, ∀ (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg) (μ' : Fin r → ℤ) (j : Fin (r + 1)), HeckeCoordinateRelation Sg x hv μ' j := by
  rw [ae_all_iff]; intro v
  by_cases hv : v ∈ Sg
  · exact ae_of_all _ fun x h' => absurd hv h'
  have H : ∀ᵐ x ∂μ w, ∀ (μ' : Fin r → ℤ) (j : Fin (r + 1)), HeckeCoordinateRelation Sg x hv μ' j := by
    rw [ae_all_iff]; intro μ'; rw [ae_all_iff]; intro j
    exact ae_heckeCoordinateRelation hS w hv μ' j
  filter_upwards [H] with x hx hv' μ' j
  exact hx μ' j

theorem g5 : ∀ᵐ x ∂μ w, ∀ (v : RamanujanSelberg.Pl k) (hv : v ∉ Sg),
    x (ix Sg hv (gi v r r)) * x (ix Sg hv (gi v r r)⁻¹) = 1 := by
  have hc := ae_crd_eq_apply hS w
  rw [ae_all_iff]; intro v
  by_cases hv : v ∈ Sg
  · exact ae_of_all _ fun x h' => absurd hv h'
  have e : Φ (boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (gi v r r)) * boundedCoordinate (CartanHeckeOperator Z Sg) (ix Sg hv (gi v r r)⁻¹)) = Φ 1 := by
    rw [Φ_mul hS (BM_crd_apply _) (BM_crd_apply _), apply_crd_eq_operator hS, apply_crd_eq_operator hS, ← heckeOperator_eq_cartanHeckeOperator, ← heckeOperator_eq_cartanHeckeOperator, Top_central, hS.1]
  filter_upwards [rel_eq Z Sg hS (boundedMeasurable_mul₅ (BM_crd_apply _) (BM_crd_apply _)) boundedMeasurable_one₂ e w, hc] with x hx hx' hv'
  simp only [Pi.mul_apply, hx'] at hx
  simpa using hx

theorem good_ae : ∀ᵐ x ∂μ w, Good Z Sg x := by
  filter_upwards [g1 hS w, g2 hS w, g3 hS w, g4 hS w, g5 hS w] with x a b c d e
  exact ⟨a, b, c, d, e⟩

end good
end ArtinGaloisProofs.HeckeSpectralMeasurePair

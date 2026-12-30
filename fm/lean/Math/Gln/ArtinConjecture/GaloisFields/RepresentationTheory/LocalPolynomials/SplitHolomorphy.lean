import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitMean
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SchurBounds
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.BesselInequality
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def dominantPairSize {n : ℕ} (p : UnitaryLift.Dom n × UnitaryLift.Dom n) : ℤ := ∑ i, p.1.1 i + ∑ i, p.2.1 i

def dominantWeightPairsUpTo (n : ℕ) (L : ℤ) : Finset (UnitaryLift.Dom n × UnitaryLift.Dom n) := (box_fin n L).toFinset

theorem mem_dominantWeightPairsUpTo {n : ℕ} {L : ℤ} {p : UnitaryLift.Dom n × UnitaryLift.Dom n} : p ∈ dominantWeightPairsUpTo n L ↔ dominantPairSize p ≤ L := by
  unfold dominantWeightPairsUpTo dominantPairSize; simp

theorem torusIntegralSU_eq_zero_of_lt {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (S S' : Finset (Fin (2 * n + 1) × Fin n)) (p : UnitaryLift.Dom n × UnitaryLift.Dom n)
    (hp : ((e + S.card + S'.card : ℕ) : ℤ) < dominantPairSize p) : TorusIntegralSU n sp f S S' p = 0 := by
  have h1 := locPoly_restrict_mem_specialUnitaryTorusPolynomials hsp ζ hζ e f hf
  have h2 := mul_mem_specialUnitaryTorusPolynomials (mul_mem_specialUnitaryTorusPolynomials h1 (mS_mem_SzSU_card S)) (mS'_Sz S')
  have h3 := integral_mul_schur_eq_zero_of_degree_lt h2 p hp
  unfold TorusIntegralSU
  rw [← h3]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Pi.mul_apply]; ring

theorem continuedMeanSU_fin {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) (y0 y1 x0 x1 : Fin n → ℂ) :
    ContinuedMeanSU n sp ζ y0 y1 x0 x1 f = (((2 * n + 1).factorial : ℕ) : ℂ)⁻¹ * RootFactorSU ζ y0 y1 x0 x1 *
      ∑ p ∈ dominantWeightPairsUpTo n (e + 2 * Fintype.card (Fin (2 * n + 1) × Fin n) : ℕ),
        SymplecticTransfer.schur p.1.1 (fun i => ζ * y0 i) * SymplecticTransfer.schur p.2.1 (fun i => conj ζ * y1 i) *
        ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
          numeratorCoeffSU ζ x0 x1 S S' * TorusIntegralSU n sp f S S' p := by
  unfold ContinuedMeanSU
  congr 1
  refine tsum_eq_sum fun p hp => ?_
  rw [mem_dominantWeightPairsUpTo, not_le] at hp
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun S' _ => ?_)
  rw [torusIntegralSU_eq_zero_of_lt hsp ζ hζ e f hf S S' p (lt_of_le_of_lt ?_ hp), mul_zero]
  have a1 := Finset.card_le_univ S
  have a2 := Finset.card_le_univ S'
  push_cast; omega

theorem differentiable_prod_prod_one_sub_mul {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (u v : E → Fin n → ℂ)
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) :
    Differentiable ℂ fun z => ∏ i, ∏ j, (1 - u z i * v z j) :=
  diff_prod _ _ fun i _ => diff_prod _ _ fun j _ =>
    (differentiable_const _).sub (((differentiable_pi.1 hu) i).mul ((differentiable_pi.1 hv) j))

theorem differentiable_pi_const_mul {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (u : E → Fin n → ℂ)
    (hu : Differentiable ℂ u) : Differentiable ℂ fun z => fun i => c * u z i :=
  differentiable_pi.2 fun i => ((differentiable_pi.1 hu) i).const_mul c

theorem continuedMeanSU_diff {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : ℕ) (f : grp n sp → ℂ)
    (hf : f ∈ LocPoly n sp ζ e) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y0 y1 x0 x1 : E → Fin n → ℂ) (h0 : Differentiable ℂ y0) (h1 : Differentiable ℂ y1)
    (g0 : Differentiable ℂ x0) (g1 : Differentiable ℂ x1) (z₀ : E)
    (hden : (∏ i, ∏ j, (1 - y0 z₀ i * x1 z₀ j)) * (∏ i, ∏ j, (1 - y1 z₀ i * x0 z₀ j)) *
      ∏ i, ∏ j, (1 - (ζ * x0 z₀ i) * (conj ζ * x1 z₀ j)) ≠ 0) :
    DifferentiableAt ℂ (fun z => ContinuedMeanSU n sp ζ (y0 z) (y1 z) (x0 z) (x1 z) f) z₀ := by
  simp only [continuedMeanSU_fin hsp ζ hζ e f hf]
  have hnum := (differentiable_prod_prod_one_sub_mul x0 x1 g0 g1).mul (differentiable_prod_prod_one_sub_mul x1 x0 g1 g0)
  have hden' := ((differentiable_prod_prod_one_sub_mul y0 x1 h0 g1).mul (differentiable_prod_prod_one_sub_mul y1 x0 h1 g0)).mul
    (differentiable_prod_prod_one_sub_mul _ _ (differentiable_pi_const_mul ζ x0 g0) (differentiable_pi_const_mul (conj ζ) x1 g1))
  have hD : DifferentiableAt ℂ (fun z => RootFactorSU ζ (y0 z) (y1 z) (x0 z) (x1 z)) z₀ := by
    unfold RootFactorSU
    set Nf : E → ℂ := fun z => (∏ i, ∏ j, (1 - x0 z i * x1 z j)) * ∏ i, ∏ j, (1 - x1 z i * x0 z j) with hNf
    set Df : E → ℂ := fun z => (∏ i, ∏ j, (1 - y0 z i * x1 z j)) * (∏ i, ∏ j, (1 - y1 z i * x0 z j)) *
        ∏ i, ∏ j, (1 - (ζ * x0 z i) * (conj ζ * x1 z j)) with hDf
    have hN : Differentiable ℂ Nf := hnum
    have hDd : Differentiable ℂ Df := hden'
    have hD0 : Df z₀ ≠ 0 := hden
    simp only [div_eq_mul_inv]
    exact (hN z₀).mul ((hDd z₀).inv hD0)
  refine ((differentiableAt_const _).mul hD).mul ?_
  refine (diff_sum _ _ fun p _ => ?_) z₀
  refine (((schur_diff p.1).comp (differentiable_pi_const_mul ζ y0 h0)).mul ((schur_diff p.2).comp
    (differentiable_pi_const_mul (conj ζ) y1 h1))).mul (diff_sum _ _ fun S _ => diff_sum _ _ fun S' _ => ?_)
  refine Differentiable.mul ?_ (differentiable_const _)
  unfold numeratorCoeffSU
  exact (diff_prod _ _ fun k _ => (((differentiable_pi.1 g0) k.2).const_mul ζ).neg).mul
    (diff_prod _ _ fun k _ => (((differentiable_pi.1 g1) k.2).const_mul (conj ζ)).neg)

end ArtinGaloisProofs.a12_l7n_triv7

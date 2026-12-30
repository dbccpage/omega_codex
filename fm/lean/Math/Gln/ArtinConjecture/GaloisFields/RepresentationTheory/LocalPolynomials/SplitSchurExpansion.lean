import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.TorusVariables
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.KoikeLittlewood
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.ShiftedRoots
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

def sT' {sp : Prop} (hsp : sp) : PlaceSide sp := ⟨true, fun _ => hsp⟩

def mS {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) (θ : Fin (2 * n) → ℝ) : ℂ := ∏ k ∈ S, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1
def mS' {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) (θ : Fin (2 * n) → ℝ) : ℂ :=
  ∏ k ∈ S, (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1)⁻¹

def numeratorCoeffSU {n : ℕ} (ζ : ℂ) (x0 x1 : Fin n → ℂ) (S S' : Finset (Fin (2 * n + 1) × Fin n)) : ℂ :=
  (∏ k ∈ S, -(ζ * x0 k.2)) * ∏ k ∈ S', -(conj ζ * x1 k.2)

def TorusIntegralSU (n : ℕ) (sp : Prop) (f : grp n sp → ℂ) (S S' : Finset (Fin (2 * n + 1) × Fin n))
    (p : UnitaryLift.Dom n × UnitaryLift.Dom n) : ℂ :=
  ∫ θ, (f (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) * (mS S θ * mS' S' θ)) *
    (SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)) * wSU n θ) ∂nu (2 * n)

def RootFactorSU {n : ℕ} (ζ : ℂ) (y0 y1 x0 x1 : Fin n → ℂ) : ℂ :=
  ((∏ i, ∏ j, (1 - x0 i * x1 j)) * ∏ i, ∏ j, (1 - x1 i * x0 j)) /
    ((∏ i, ∏ j, (1 - y0 i * x1 j)) * (∏ i, ∏ j, (1 - y1 i * x0 j)) *
      ∏ i, ∏ j, (1 - (ζ * x0 i) * (conj ζ * x1 j)))

def ContinuedMeanSU (n : ℕ) (sp : Prop) (ζ : ℂ) (y0 y1 x0 x1 : Fin n → ℂ) (f : grp n sp → ℂ) : ℂ :=
  (((2 * n + 1).factorial : ℕ) : ℂ)⁻¹ * RootFactorSU ζ y0 y1 x0 x1 *
    ∑' p : UnitaryLift.Dom n × UnitaryLift.Dom n, SymplecticTransfer.schur p.1.1 (fun i => ζ * y0 i) * SymplecticTransfer.schur p.2.1 (fun i => conj ζ * y1 i) *
      ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
        numeratorCoeffSU ζ x0 x1 S S' * TorusIntegralSU n sp f S S' p

theorem prod_one_sub_expand {κ : Type} [Fintype κ] (u : κ → ℂ) :
    ∏ k, (1 - u k) = ∑ S : Finset κ, ∏ k ∈ S, -(u k) := by
  have := Finset.prod_add (fun k => -(u k)) (fun _ => (1 : ℂ)) (Finset.univ : Finset κ)
  simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl fun k _ => by ring

theorem psi_expand {n : ℕ} (ζ : ℂ) (x0 x1 : Fin n → ℂ) (θ : Fin (2 * n) → ℝ) :
    (∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * (ζ * x0 i))) *
      (∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * (conj ζ * x1 i))) =
    ∑ S : Finset (Fin (2 * n + 1) × Fin n), ∑ S' : Finset (Fin (2 * n + 1) × Fin n),
      numeratorCoeffSU ζ x0 x1 S S' * (mS S θ * mS' S' θ) := by
  have e1 : ∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * (ζ * x0 i)) =
      ∏ k : Fin (2 * n + 1) × Fin n, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1 * (ζ * x0 k.2)) :=
    (Fintype.prod_prod_type (fun k : Fin (2 * n + 1) × Fin n => 1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1 * (ζ * x0 k.2))).symm
  have e2 : ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * (conj ζ * x1 i)) =
      ∏ k : Fin (2 * n + 1) × Fin n, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1)⁻¹ * (conj ζ * x1 k.2)) :=
    (Fintype.prod_prod_type (fun k : Fin (2 * n + 1) × Fin n =>
      1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1)⁻¹ * (conj ζ * x1 k.2))).symm
  rw [e1, e2, prod_one_sub_expand, prod_one_sub_expand, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_
  unfold numeratorCoeffSU mS mS'
  have a1 : ∏ k ∈ S, -(ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1 * (ζ * x0 k.2)) =
      (∏ k ∈ S, -(ζ * x0 k.2)) * ∏ k ∈ S, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => by ring
  have a2 : ∏ k ∈ S', -((ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1)⁻¹ * (conj ζ * x1 k.2)) =
      (∏ k ∈ S', -(conj ζ * x1 k.2)) * ∏ k ∈ S', (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) k.1)⁻¹ := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => by ring
  rw [a1, a2]; ring

theorem continuous_subsetMonomialSU {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) : Continuous (mS S) :=
  continuous_finsetProd _ fun k _ => (continuous_apply k.1).comp (continuous_snocInvProd_torusExp n)

theorem cont_mS' {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) : Continuous (mS' S) :=
  continuous_finsetProd _ fun k _ => ((continuous_apply k.1).comp (continuous_snocInvProd_torusExp n)).inv₀ fun θ => snocInvProd_torusExp_ne_zero θ k.1

theorem norm_subsetMonomialSU {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) (θ : Fin (2 * n) → ℝ) : ‖mS S θ‖ = 1 := by
  unfold mS; rw [norm_prod]; simp [norm_snocInvProd_torusExp]

theorem norm_mS' {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) (θ : Fin (2 * n) → ℝ) : ‖mS' S θ‖ = 1 := by
  unfold mS'; rw [norm_prod]; simp [norm_snocInvProd_torusExp]

theorem mS_mem_SzSU_card {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) : mS S ∈ SpecialUnitaryTorusPolynomials n S.card := by
  have h := prod_mem_grad (SpecialUnitaryTorusPolynomials n) (one_mem_specialUnitaryTorusPolynomials n) (fun L L' x y hx hy => mul_mem_specialUnitaryTorusPolynomials hx hy) S
    (fun k => monoSU (Pi.single k.1 (1 : ℤ))) (fun _ => 1) fun k _ =>
      Submodule.subset_span ⟨_, by rw [ArtinGaloisProofs.a12_l7n_triv7.l1_single]; simp, rfl⟩
  have e : mS S = ∏ k ∈ S, monoSU (Pi.single k.1 (1 : ℤ)) := by
    funext θ; simp only [mS, Finset.prod_apply, monoSU_single, zpow_one]
  rw [e]; simpa using h

theorem mS'_Sz {n : ℕ} (S : Finset (Fin (2 * n + 1) × Fin n)) : mS' S ∈ SpecialUnitaryTorusPolynomials n S.card := by
  have h := prod_mem_grad (SpecialUnitaryTorusPolynomials n) (one_mem_specialUnitaryTorusPolynomials n) (fun L L' x y hx hy => mul_mem_specialUnitaryTorusPolynomials hx hy) S
    (fun k => monoSU (Pi.single k.1 (-1 : ℤ))) (fun _ => 1) fun k _ =>
      Submodule.subset_span ⟨_, by rw [ArtinGaloisProofs.a12_l7n_triv7.l1_single]; simp, rfl⟩
  have e : mS' S = ∏ k ∈ S, monoSU (Pi.single k.1 (-1 : ℤ)) := by
    funext θ; simp only [mS', Finset.prod_apply, monoSU_single, _root_.zpow_neg, zpow_one]
  rw [e]; simpa using h

end ArtinGaloisProofs.a12_l7n_triv7

import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.InverseOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeDoubleCosetInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem hecke_const_mul₂ (v : Pl k) (t : GL (Fin m) (v.adicCompletion k)) (c : ℂ) (φ : G k m → ℂ) (h : G k m) : hecke v t (fun x => c * φ x) h = c * hecke v t φ h := by
  unfold hecke
  conv_rhs => rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun y => ?_
  rw [smul_finsum]
  rfl

theorem two (hcm : SphericalHeckeGeneratorsCommute) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (φ : G k m → ℂ)
    (hφ : ∀ x ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (h : G k m) :
    hecke v (blockScalarDiagonal i ϖ)⁻¹ (hecke v (blockScalarDiagonal j ϖ)⁻¹ φ) h =
      hecke v (blockScalarDiagonal (m - i) ϖ) (hecke v (blockScalarDiagonal (m - j) ϖ) φ) (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹) * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) := by
  obtain ⟨-, -, ce, -⟩ := exists_maximalCompact_doubleCoset_inv v ϖ i hi
  have cz : ∀ x : GL (Fin m) (v.adicCompletion k), (finitePlaceEmbedding v x : G k m) * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹) = finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹) * finitePlaceEmbedding v x := fun x => by
    rw [← map_mul, ← map_mul, ce]
  have e1 : hecke v (blockScalarDiagonal j ϖ)⁻¹ φ = fun h => hecke v (blockScalarDiagonal (m - j) ϖ) φ (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) := funext fun h => hecke_inv_eq_hecke_complement v ϖ j hj φ hφ h
  have hK := (hcm k m v ϖ (m - j) φ hϖ (Nat.sub_le _ _) hφ).1
  rw [e1, hecke_inv_eq_hecke_complement v ϖ i hi _ (fun x hx g => by rw [mul_assoc, cz, ← mul_assoc, hK x hx])]
  unfold hecke
  refine finsum_congr fun y => finsum_congr fun _ => ?_
  beta_reduce
  refine finsum_congr fun y' => finsum_congr fun _ => ?_
  rw [mul_assoc (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) (finitePlaceEmbedding v y.out), cz, ← mul_assoc]

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → SubgroupHeckeOperatorsCommute := by
  intro kit _ k _ _ m u ϖ i j F hϖ hi hj hK
  funext g
  have hφ : ∀ x ∈ KO u m, ∀ h : G k m, F (g * uh (h * finitePlaceEmbedding u x)) = F (g * uh h) := fun x hx h => by
    rw [map_mul, ← mul_assoc, hK x hx]
  have e1 : ∀ (l : ℕ) (h : G k m), ep u ϖ l F (g * uh h) = ((√(q u) ^ (l + l * (m - l)) : ℝ) : ℂ)⁻¹ * hecke u (blockScalarDiagonal l ϖ)⁻¹ (fun x => F (g * uh x)) h := fun l h => by
    unfold ep hecke
    simp only [one_mul, map_mul, mul_assoc]
  have e2 : ∀ a b : ℕ, ep u ϖ a (ep u ϖ b F) g = ((√(q u) ^ (a + a * (m - a)) : ℝ) : ℂ)⁻¹ * (((√(q u) ^ (b + b * (m - b)) : ℝ) : ℂ)⁻¹ *
      hecke u (blockScalarDiagonal a ϖ)⁻¹ (hecke u (blockScalarDiagonal b ϖ)⁻¹ fun x => F (g * uh x)) 1) := fun a b => by
    rw [← hecke_const_mul₂]
    show _ * hecke u (blockScalarDiagonal a ϖ)⁻¹ (fun h => ep u ϖ b F (g * uh h)) 1 = _
    simp only [e1]
  rw [e2, e2, two kit.hcm u ϖ hϖ i j hi hj _ hφ, two kit.hcm u ϖ hϖ j i hj hi _ hφ,
    (kit.hcm k m u ϖ (m - i) _ hϖ (Nat.sub_le _ _) hφ).2.2 (m - j) (Nat.sub_le _ _)]
  ring

end GeneralLinearForms.Proofs₂.HeckeDoubleCosetInverse

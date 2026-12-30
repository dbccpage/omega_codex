import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.CyclotomicReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.UnitriangularInverse

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem Nn_monic (ζ : ℂ_[p]) (j : ℕ) : (CyclotomicNewtonPolynomial p ζ j).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem Nn_natDegree (ζ : ℂ_[p]) (j : ℕ) : (CyclotomicNewtonPolynomial p ζ j).natDegree = j := by
  unfold CyclotomicNewtonPolynomial
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem nm_blockTriangular (ζ : ℂ_[p]) (q : ℕ) : (nm p ζ q).BlockTriangular id := by
  intro k j hjk
  show (CyclotomicNewtonPolynomial p ζ j).coeff k = 0
  apply coeff_eq_zero_of_natDegree_lt
  rw [Nn_natDegree]; exact hjk

theorem nm_diag_eq_one (ζ : ℂ_[p]) (q : ℕ) (k : Fin q) : nm p ζ q k k = 1 := by
  show (CyclotomicNewtonPolynomial p ζ k).coeff k = 1
  have := (Nn_monic p ζ k).coeff_natDegree
  rwa [Nn_natDegree] at this

theorem norm_nm_mul_P_le {e : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ e)) {ρ : ℝ} (hρ : ρ ≤ rho p e)
    (k j : Fin (p ^ e)) : ‖nm p ζ (p ^ e) k j‖ * P p (k * ρ) ≤ P p (j * ρ) := by
  have h := weightedBoundProd_holds p ρ j (fun i => ζ ^ (i : ℕ) - 1)
    (fun i => norm_primitiveRoot_pow_sub_one_le p hζ hρ (lt_trans i.isLt j.isLt))
  have e1 : CyclotomicNewtonPolynomial p ζ j = ∏ i : Fin j, (X - C (ζ ^ (i : ℕ) - 1)) := by
    unfold CyclotomicNewtonPolynomial; exact Finset.prod_range (fun a => X - C (ζ ^ a - 1))
  show ‖(CyclotomicNewtonPolynomial p ζ j).coeff k‖ * P p (k * ρ) ≤ P p (j * ρ)
  rw [e1]; exact h k

theorem isUnit_det_coefficient_matrix (ζ : ℂ_[p]) (q : ℕ) : IsUnit (nm p ζ q).det := by
  rw [Matrix.det_of_upperTriangular (nm_blockTriangular p ζ q)]
  simp [nm_diag_eq_one]

def DualBasisMatrix (e : ℕ) (ζ : ℂ_[p]) (j k : ℕ) : ℂ_[p] :=
  if h : j < p ^ e ∧ k < p ^ e then (nm p ζ (p ^ e))⁻¹ ⟨j, h.1⟩ ⟨k, h.2⟩ else 0

def BinomialToDualMatrix (e : ℕ) (ζ : ℂ_[p]) (k j : ℕ) : ℂ_[p] :=
  if h : k < p ^ e ∧ j < p ^ e then nm p ζ (p ^ e) ⟨k, h.1⟩ ⟨j, h.2⟩ else 0

theorem gam_eq (e : ℕ) (ζ : ℂ_[p]) (j : ℕ) (hj : j < p ^ e) (x : ℤ_[p]) :
    gam p e ζ j x = ∑ k ∈ Finset.range (p ^ e), DualBasisMatrix p e ζ j k * levelBinomialFunction p e k x := by
  unfold gam
  rw [dif_pos hj, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DualBasisMatrix, dif_pos (show j < p ^ e ∧ (k : ℕ) < p ^ e from ⟨hj, k.isLt⟩)]

theorem levelBinomialFunction_eq_sum_binomialToDualMatrix (e : ℕ) (ζ : ℂ_[p]) (k : ℕ) (hk : k < p ^ e) (x : ℤ_[p]) :
    levelBinomialFunction p e k x = ∑ j ∈ Finset.range (p ^ e), BinomialToDualMatrix p e ζ k j * gam p e ζ j x := by
  rw [Finset.sum_range]
  have h1 : ∀ j : Fin (p ^ e), BinomialToDualMatrix p e ζ k j * gam p e ζ j x =
      ∑ k' : Fin (p ^ e), (nm p ζ (p ^ e) ⟨k, hk⟩ j * (nm p ζ (p ^ e))⁻¹ j k') * levelBinomialFunction p e k' x := by
    intro j
    rw [BinomialToDualMatrix, dif_pos (show k < p ^ e ∧ (j : ℕ) < p ^ e from ⟨hk, j.isLt⟩)]
    simp only [gam, dif_pos j.isLt, Fin.eta, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hmul : ∀ k' : Fin (p ^ e), ∑ j : Fin (p ^ e),
      nm p ζ (p ^ e) ⟨k, hk⟩ j * (nm p ζ (p ^ e))⁻¹ j k' = (1 : Matrix (Fin (p ^ e)) (Fin (p ^ e)) ℂ_[p]) ⟨k, hk⟩ k' := by
    intro k'
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_det_coefficient_matrix p ζ _)]
  simp_rw [hmul, Matrix.one_apply]
  simp

theorem nonneg_of_SB {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {u : ℕ → ℤ_[p] → ℂ_[p]}
    {al : ℕ → ℝ} {q : ℕ} {c : ℝ} (hq : 0 < q) (hal : ∀ i, 0 ≤ al i)
    (hreal : ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p u (fun _ => 0) x)
    (h : TensorWeightedMassBound p μ u al q c) : 0 ≤ c := by
  obtain ⟨f, hf⟩ := hreal
  exact le_trans (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => hal _))
    (h (fun _ => 0) (fun _ => hq) f hf)

theorem binomialDualWeightedBoundIff_holds : BinomialDualWeightedBoundIff p := by
  intro ι _ μ e ζ ρ c _ hζ hρ hρe
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  have hbet : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (levelBinomialFunction p e) K x :=
    tens_real p (levelBinomialFunction p e) (del p e) (fun i j => ((j.choose i : ℕ) : ℂ_[p])) (p ^ e) (p ^ e)
      (fun i _ x => (binomial_basis_holds p).1 e i x) (fun K hK => del_real p e K hK)
  have descentField2 : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (gam p e ζ) K x :=
    tens_real p (gam p e ζ) (levelBinomialFunction p e) (DualBasisMatrix p e ζ) (p ^ e) (p ^ e)
      (fun j hj x => gam_eq p e ζ j hj x) hbet
  have hal : ∀ k : ℕ, 0 ≤ P p (k * ρ) := fun _ => (P_pos p _).le
  have hinv := unitriangularInverseBound_holds p (p ^ e) (nm p ζ (p ^ e)) (fun k => P p (k * ρ)) (nm_blockTriangular p ζ _)
    (nm_diag_eq_one p ζ _) (fun _ => hal _) (norm_nm_mul_P_le p hζ hρe)
  constructor
  · intro hB
    refine tensorPower_changeOfBasis_bound p ι μ (gam p e ζ) (levelBinomialFunction p e) (DualBasisMatrix p e ζ) (fun k => P p (k * ρ))
      (fun k => P p (k * ρ)) (p ^ e) (p ^ e) c (fun j hj x => gam_eq p e ζ j hj x) ?_ hal hbet hal
      (nonneg_of_BB p hB) hB
    intro j hj k hk
    rw [DualBasisMatrix, dif_pos ⟨hj, hk⟩]
    exact hinv ⟨j, hj⟩ ⟨k, hk⟩
  · intro hS
    refine tensorPower_changeOfBasis_bound p ι μ (levelBinomialFunction p e) (gam p e ζ) (BinomialToDualMatrix p e ζ) (fun k => P p (k * ρ))
      (fun k => P p (k * ρ)) (p ^ e) (p ^ e) c (fun k hk x => levelBinomialFunction_eq_sum_binomialToDualMatrix p e ζ k hk x) ?_ hal descentField2 hal
      (nonneg_of_SB p hq hal (descentField2 _ fun _ => hq) hS) hS
    intro k hk j hj
    rw [BinomialToDualMatrix, dif_pos ⟨hk, hj⟩]
    exact norm_nm_mul_P_le p hζ hρe ⟨k, hk⟩ ⟨j, hj⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W

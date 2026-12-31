import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.AnnulusIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.MeanZeroConvolution

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exp_sq0 (X : Matrix (Fin n) (Fin n) 𝕜) (h : X * X = 0) : NormedSpace.exp X = 1 + X := by
  rw [NormedSpace.exp_eq_tsum 𝕜]
  show ∑' k : ℕ, ((k.factorial : 𝕜)⁻¹) • X ^ k = 1 + X
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
    have : 2 ≤ k := by simp at hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [pow_add, pow_two, h, zero_mul, smul_zero])]
  simp [Finset.sum_range_succ]

theorem ex_val {p q : Fin n} (h : p ≠ q) (y : 𝕜) : (ex (single p q y)).val = of (blk p q 1 y 0 1) := by
  have e : (ex (single p q y)).val = NormedSpace.exp (single p q y) := rfl
  rw [e, exp_sq0 _ (by rw [single_mul_single_of_ne _ _ _ _ (Ne.symm h)])]
  ext a b
  simp only [Matrix.add_apply, one_apply, single_apply, of_apply, blk]
  split_ifs <;> first | (simp; done) | (exfalso; simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq] at *; omega)

theorem swapMatrix_val {p q : Fin n} (h : p ≠ q) : (transpositionMatrix₂ p q : GL (Fin n) 𝕜).val = of (blk p q 0 1 1 0) := by
  ext a b
  show (1 : Matrix _ _ 𝕜) (Equiv.swap p q a) b = _
  simp only [one_apply, of_apply, blk, Equiv.swap_apply_def]
  split_ifs <;> first | (simp; done) | (exfalso; simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq] at *; omega)

def twoPlaceTorusElement (p q : Fin n) (a b : 𝕜ˣ) : Fin n → 𝕜ˣ := fun i => if i = p then a else if i = q then b else 1

theorem diagonal_pair_val {p q : Fin n} (h : p ≠ q) (a b : 𝕜ˣ) : (dg (twoPlaceTorusElement p q a b)).val = of (blk p q a.val 0 0 b.val) := by
  ext i j
  show (diagonal fun i => ((twoPlaceTorusElement p q a b i : 𝕜ˣ) : 𝕜)) i j = _
  simp only [diagonal_apply, of_apply, blk, twoPlaceTorusElement]
  split_ifs <;> first | (simp; done) | (exfalso; simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq] at *; omega)

def up (p q : Fin n) (h : p ≠ q) (β : 𝕜) : GL (Fin n) 𝕜 := ⟨of (blk p q 1 β 0 1), of (blk p q 1 (-β) 0 1),
  by rw [blk_mul h, ← blk_one p q]; congr 2 <;> ring, by rw [blk_mul h, ← blk_one p q]; congr 2 <;> ring⟩

theorem up_uni {p q : Fin n} (h : p < q) (β : 𝕜) : Uni (up p q h.ne β) := by
  intro a b hab
  show blk p q 1 β 0 1 a b = _
  simp only [blk]
  split_ifs <;> first | (simp; done) | (exfalso; simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, ne_eq] at *; omega)

theorem apply_torus_mul_of_mem_II {L : List CharacterEntry} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) {p q : Fin n} (h : p ≠ q) (a b : 𝕜ˣ) (y g : GL (Fin n) 𝕜) (hy : Uni y) :
    f (y * dg (twoPlaceTorusElement p q a b) * g) = (ch (L.getD p 0) a * mp a.val (((n : ℂ) - 1) / 2 - p.val)) *
      (ch (L.getD q 0) b * mp b.val (((n : ℂ) - 1) / 2 - q.val)) * f g := by
  rw [hf.2 y _ g hy]
  congr 1
  rw [Finset.prod_eq_mul p q h (fun i _ hi => by simp [twoPlaceTorusElement, hi.1, hi.2, archimedeanChar_one, mp_one]) (by simp) (by simp)]
  simp [twoPlaceTorusElement, h.symm]

end GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral

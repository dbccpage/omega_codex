import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.IwahoriHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairDiagonal
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.Columns
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.Part05

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCosetCount₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.ShintaniRecursionProof

theorem card_blk (n i : ℕ) (hi : i ≤ n) : Nat.card (Blk n i) = i * (n - i) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun a : Fin n => a.val < i) (q := fun b : Fin n => i ≤ b.val)), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fin.card_filter_val_lt]
  congr 1
  · omega
  · have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun b : Fin n => b.val < i)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
    have e : (Finset.univ.filter fun b : Fin n => i ≤ b.val) = Finset.univ.filter fun b : Fin n => ¬ b.val < i := by
      ext b; simp
    rw [e]; omega

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ}

theorem uni_Uni {R : Type} [CommRing R] {i : ℕ} (x : Blk n i → R) : Uni (uni x) := by
  intro a b hab
  have hab' : b.val ≤ a.val := hab
  change (1 + blk x : Matrix (Fin n) (Fin n) R) a b = _
  rw [Matrix.add_apply, Matrix.one_apply, blk, Matrix.of_apply, dif_neg (by omega), add_zero]

theorem sum_blk (i : ℕ) (hi : i ≤ n) (z : ℂ) : ∑ᶠ _ : Blk n i → 𝓞 k ⧸ v.asIdeal, z = ((q v : ℝ) : ℂ) ^ (i * (n - i)) * z := by
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_fun, card_blk n i hi]
  congr 1
  unfold q
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  push_cast
  rfl

end GeneralLinearForms.Proofs₂.HeckeCosetCount₂

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Automorphism
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.ActionOnForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

theorem exists_eq_sum_pow_mul_cyclicCover {l : ℕ} (hl : 0 < l) (c : KummerCyclicCover (k := k) (F := F) l E) (e : E) :
    ∃ a : ℕ → F, e = ∑ i ∈ Finset.range l, c.y ^ i * algebraMap F E (a i) := by
  have hfin : Module.Finite F E := Module.finite_of_finrank_pos (c.deg ▸ hl)
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite F c.y) c.gen
  have hdim : pb.dim = l := by rw [← pb.finrank, c.deg]
  refine ⟨fun i => if h : i < pb.dim then pb.basis.repr e ⟨i, h⟩ else 0, ?_⟩
  conv_lhs => rw [← pb.basis.sum_repr e]
  rw [show Finset.range l = Finset.range pb.dim by rw [hdim], ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun i => if h : i < pb.dim then pb.basis.repr e ⟨i, h⟩ else 0) (i : ℕ) =
      pb.basis.repr e i := by simp [i.2]
  rw [h1, Algebra.smul_def, pb.basis_eq_pow, mul_comm]
  rfl

theorem BSplitE3_act {l : ℕ} (c : KummerCyclicCover (k := k) (F := F) l E) (ζ : k) (σ : E ≃ₐ[F] E)
    (hσ : σ c.y = algebraMap F E (algebraMap k F ζ) * c.y) (j : ℕ) (η : KaehlerDifferential k F)
    (n : ℕ) : (⇑(BSplitE2_P (k := k) σ))^[n] (c.y ^ j • pull E η) = (ζ ^ j) ^ n • (c.y ^ j • pull E η) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, BSplitE2_ksmul, BSplitE2_smul, BSplitE2_pull, map_pow,
      hσ, mul_pow, mul_smul, ← IsScalarTower.algebraMap_apply, ← map_pow, algebraMap_smul, smul_smul,
      ← pow_succ]

end G
end PadicSections

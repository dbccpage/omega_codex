import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem v4_a {A k : Type} [CommRing A] [IsDomain A] [Field k] (φ : A →+* k) {f : A[X]} (s : (f.map φ).Separable) {a b : A} (x : f.eval a = 0) (y : f.eval b = 0) (h : φ (a - b) = 0) : a = b := by_contra fun n => by
  obtain ⟨c, u⟩ := f.binomExpansion b (a - b)
  rw [add_sub_cancel, x, y, zero_add, sq, ← mul_assoc, ← add_mul, eq_comm, mul_eq_zero_iff_right (sub_ne_zero.2 n)] at u
  refine s.eval₂_derivative_ne_zero (.id _) (x := φ b) ?_ ?_ <;> rw [eval₂_id]
  · rw [eval_map_apply, y, map_zero]
  rw [derivative_map, eval_map_apply, eq_neg_of_add_eq_zero_left u, map_neg, map_mul, h, mul_zero, neg_zero]
theorem v4_holds : V4 := by
  intro p hp g f b p2 m h cf e
  have te := (C.c4_k0 p2).2.2.1
  generalize maxUnramified p = K at cf te ⊢
  have k : ∀ b : Qb p, aeval b f = 0 → ∃ a : unitBallValuationSubring₂ p, a.1 = b ∧ f.eval a = 0 := fun b e => (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (unitBallValuationSubring₂ p) b from ⟨f, m, e⟩)).imp fun a o =>
    ⟨o, Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := Qb p) a f).symm.trans ((congrArg (aeval · f) o).trans e))⟩
  obtain ⟨c, q⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) b).2 fun σ => by
    obtain ⟨a, u, x⟩ := k (σ b) (by
      rw [← map_zero σ, ← e, aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
      exact congrArg (· * _) (σ.commutes ⟨_, cf i⟩).symm)
    obtain ⟨b, rfl, y⟩ := k b e
    have l : ‖(a - b).1‖ < 1 := (congrArg (fun t => ‖t - b.1‖) u).trans_lt (norm_galois_sub_lt_one_of_Te_mem te σ (mem_unitBallValuationSubring_iff.1 b.2))
    exact u.symm.trans (congrArg _ (v4_a _ (h _ _ _ IsLocalRing.residue_surjective rfl).1 x y ((IsLocalRing.residue_eq_zero_iff _).2 (((unitBallValuationSubring₂ p).valuation_lt_one_iff _).2 ((abvValuationSubring_valuation_lt_one_iff _ _).2 l)))))
  exact q ▸ c.2
end ProPGrothendieck.CurveTowers.V

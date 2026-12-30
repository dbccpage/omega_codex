import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Defs
import Gln.GaussianModel.FiniteCovers.Square.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville

noncomputable section
namespace FiniteCoverTheory.Plane.Band.Crossing
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {B : P.Band} (X : B.Crossing) {N M : L.Sub Unit}

def len : ℝ := cork X.K * X.deg

theorem len_nonneg : 0 ≤ X.len := mul_nonneg (jetCorank_nonneg _) X.deg_nonneg

theorem cost_len_mul_mean_share_sub_span_le {H : ℝ} {A : L.Sub Unit}
    (h : HasTotalLengthLeCost H fun v a => rk (redAt v a A ⊔ redAt v a X.K) - rk (redAt v a N ⊔ redAt v a M ⊔ redAt v a X.K)) :
    X.len * X.mean (fun p => X.share p A - X.span p N M) ≤ H := by
  refine le_trans (le_of_eq ?_) (h.sum_integral_le P.D fun p m => (X.pos p m).le)
  rw [len, mul_assoc, deg_mul_mean, Finset.mul_sum]; refine Finset.sum_congr rfl fun p m => ?_
  rw [mul_left_comm, share_eq, span, ← integral_sub (X.integrable_rk _ m) (X.integrable _ _ m), ← integral_const_mul]
  congr 2 with v
  rw [← X.corank_reduction p v]; simp only [hat_apply, ← jet_sup, rk_jet, mul_sub, corank_mul_share, exc]; ring

theorem liouville (n : Bdl N) (m : Bdl M) :
    X.len * X.mean (fun p => X.share p (N ⊔ M) - X.span p N M) ≤ ht N + ht M - ht (N ⊓ M) - ht (N ⊔ M) :=
  X.cost_len_mul_mean_share_sub_span_le <| (cost_lengthBound_sup n m).mono le_rfl fun v _ a _ => by
    have l := (redAt v a).sup_le N M
    have := excess_sup_right_le (redAt v a (N ⊔ M)) (redAt v a N ⊔ redAt v a M) (redAt v a X.K)
    rwa [excess_of_ge₂ l, excess_of_ge₂ (sup_le_sup_right l _), Spec.rk_eq] at this

@[simp] theorem span_K_eq_share (p) (N : L.Sub Unit) : X.span p N X.K = X.share p N := by
  simp only [share_eq, span, hat_apply, ← jet_sup, rk_jet, sh_sup_self]

theorem share_le {p} (m : p ∈ X.S) (N : L.Sub Unit) : X.share p N ≤ sh X.K N := by
  have := X.beyond_le N X.K m
  rwa [beyond, span_K_eq_share, ← X.span_bot p X.K, span_comm, span_K_eq_share, share_bot, sub_zero] at this

theorem sup_K : B.K ⊔ X.K = ⊤ := by
  have d z : B.ψ z = 0 ∨ X.β z = 0 := or_iff_not_imp_left.2 X.disjoint
  have i : B.ψ ⊓ X.β = 0 := funext fun z => by rcases d z with e | e <;> simp [e, show 0 ≤ X.β z from X.profile.nonneg z, show 0 ≤ B.ψ z from B.profile.nonneg z]
  have s : B.ψ ⊔ X.β = B.ψ + X.β := by rw [← _root_.inf_add_sup B.ψ, i, zero_add]
  have := P.M.K_inf (w := B.w) B.profile X.profile <| by
    rw [s, mass, integral_add' B.profile.profile.integrable X.profile.profile.integrable]
    exact (add_le_add le_rfl X.mass_mem.2).trans_lt X.width
  rw [i] at this; exact this.symm.trans (P.K_zero _)

theorem stepanov (f : P.Fin X.β) {N M : B.J} (n : Bdl N.1) (m : Bdl M.1) :
    X.len * X.mean (fun p => 1 - X.span p N.1 M.1) ≤ ht N.1 + ht M.1 + (P.E X.β + comass X.β * mass B.ψ * (1 - rk (N ⊔ M))) / B.w := by
  have k := P.isBundle_K B.w f
  have w := X.w_pos
  have top : N.1 ⊔ M.1 ⊔ X.K = ⊤ := top_unique (X.sup_K ▸ sup_le_sup_right (N ⊔ M).ge _)
  have h := X.cost_len_mul_mean_share_sub_span_le (A := ⊤) (N := N.1) (M := M.1) <| ((cost_lengthBound_sup n m).add (cost_lengthBound_sup (Bdl.sup n m) k)).mono le_rfl fun v _ a _ => by
    have l := (redAt v a).sup_le N.1 M.1
    have := excess_sup_right_le (redAt v a (N.1 ⊔ M.1)) (redAt v a N.1 ⊔ redAt v a M.1) (redAt v a X.K)
    rw [excess_of_ge₂ l, excess_of_ge₂ (sup_le_sup_right l _), Spec.rk_eq] at this
    rw [top]; simp only [Lax.map_top, top_sup_eq, GaussianFoundations.rk_top]; linarith
  simp only [share_top, top, Degrees.ht_top] at h
  have s := P.comass_mul_le X.profile (Bdl.inf (Bdl.sup n m) k) inf_le_right
  have c := corank_inf_add_sup (N.1 ⊔ M.1) X.K
  have r := Jets.corank_mul_rank (N ⊔ M)
  have b := B.fibred.jetCorank_eq_mass_div₂
  rw [top, jetCorank_top, X.jetCorank_eq_mass_div] at c; rw [b] at r
  simp only [cork, GaussianFoundations.rk_top, Nat.card_unique, Nat.cast_one, Jets.val_sup] at c b r
  rw [show rk ((N.1 ⊔ M.1) ⊓ X.K) = 1 - mass X.β / B.w - mass B.ψ / B.w * (1 - rk (N ⊔ M)) by linarith] at s
  have e : ht X.K = (1 - mass X.β / B.w) * comass X.β + P.E X.β / B.w := by
    have := P.ht_K (Nat.cast_pos.1 w) f X.probe.lt; field_simp; linarith
  have := Degrees.ht_nonneg (Bdl.inf n m)
  simp only [div_eq_mul_inv] at *; linarith

end FiniteCoverTheory.Plane.Band.Crossing

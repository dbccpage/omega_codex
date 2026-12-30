import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Regular

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Model

variable {σ κ R A B K : Type} {g : ℕ} [Fintype κ] [CommRing R] [CommRing A] [CommRing B]
  [NormedField K] [IsUltrametricDist K]

structure Quadrics (R κ : Type) (g : ℕ) where
  origin : κ → R
  linear : κ → Fin g → R
  quadratic : κ → κ × κ → R

def Quadrics.Solves (E : Quadrics R κ g) (φ : R →+* A) (x : Fin g → A) (u : κ → A) : Prop :=
  ∀ i, u i - φ (E.origin i) = ∑ a, φ (E.linear i a) * x a -
    ∑ s, φ (E.quadratic i s) * ((u s.1 - φ (E.origin s.1)) * (u s.2 - φ (E.origin s.2)))

variable (K) in
def Model.unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  mul_mem' ha hb := by simpa using mul_le_one₀ ha (norm_nonneg _) hb

theorem Model.mem_unitBall {x : K} : x ∈ unitBall K ↔ ‖x‖ ≤ 1 := .rfl

omit [IsUltrametricDist K] in
theorem Model.norm_mul_le_right {a : K} (ha : ‖a‖ ≤ 1) (b : K) : ‖a * b‖ ≤ ‖b‖ :=
  (norm_mul a b).trans_le (mul_le_of_le_one_left (norm_nonneg b) ha)

variable (K) in
def Model.congruentPairs {ρ : ℝ} (hρ : 0 ≤ ρ) : Subring (K × K) where
  carrier := {x | x ∈ (unitBall K).prod (unitBall K) ∧ ‖x.2 - x.1‖ ≤ ρ}
  zero_mem' := ⟨zero_mem _, by simpa⟩
  one_mem' := ⟨one_mem _, by simpa⟩
  neg_mem' ha := ⟨neg_mem ha.1, by
    rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, norm_sub_rev]
    exact ha.2⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [show (a * b).2 - (a * b).1 = a.2 * (b.2 - b.1) + b.1 * (a.2 - a.1) by simp; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((norm_mul_le_right ha.1.2 _).trans hb.2) ((norm_mul_le_right hb.1.1 _).trans ha.2))⟩

namespace Quadrics.Solves
variable {E : Quadrics R κ g}

protected theorem map {φ : R →+* A} {x u} (h : E.Solves φ x u) (ψ : A →+* B) :
    E.Solves (ψ.comp φ) (fun a => ψ (x a)) fun i => ψ (u i) := fun i => by
  simpa using congrArg ψ (h i)

theorem sub_eq {φ : R →+* A} {x u u'} (h : E.Solves φ x u) (h' : E.Solves φ x u') (i : κ) :
    u i - u' i = -∑ s, φ (E.quadratic i s) * ((u s.1 - u' s.1) * (u s.2 - φ (E.origin s.2)) +
      (u s.2 - u' s.2) * (u' s.1 - φ (E.origin s.1))) := by
  rw [← sub_sub_sub_cancel_right _ _ (φ (E.origin i)), h i, h' i, sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unique {φ : R →+* MvPowerSeries σ A} {x u u'} (h : E.Solves φ x u) (h' : E.Solves φ x u')
    (h0 : ∀ i, constantCoeff (u i) = constantCoeff (φ (E.origin i)))
    (h0' : ∀ i, constantCoeff (u' i) = constantCoeff (φ (E.origin i))) : u = u' := by
  refine funext fun i => eq_of_sub_mem_vanishing fun n => ?_
  induction n generalizing i with
  | zero => exact mem_vanishing_zero
  | succ n ih =>
    rw [h.sub_eq h']
    exact neg_mem (sum_mem fun s _ => Ideal.mul_mem_left _ _ (add_mem
      (mul_mem_vanishing (ih _) (mem_vanishing_one.2 (by simp [h0])))
      (mul_mem_vanishing (ih _) (mem_vanishing_one.2 (by simp [h0'])))))

theorem eq_of_norm_lt_one {φ : R →+* K} {x u u'} (h : E.Solves φ x u) (h' : E.Solves φ x u')
    (hφ : ∀ c, ‖φ c‖ ≤ 1) (hu : ∀ i, ‖u i - φ (E.origin i)‖ < 1)
    (hu' : ∀ i, ‖u' i - φ (E.origin i)‖ < 1) : u = u' := by
  by_contra hne
  have pos : 0 < ‖u - u'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have key (j) {c : K} (hc : ‖c‖ < 1) : ‖(u j - u' j) * c‖ < ‖u - u'‖ :=
    (norm_mul_le_of_le (norm_le_pi_norm (u - u') j) le_rfl).trans_lt (mul_lt_of_lt_one_right pos hc)
  have add (a b : K) (ha : ‖a‖ < ‖u - u'‖) (hb : ‖b‖ < ‖u - u'‖) : ‖a + b‖ < ‖u - u'‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  refine lt_irrefl _ ((pi_norm_lt_iff pos).2 fun i => ?_)
  rw [Pi.sub_apply, h.sub_eq h', norm_neg]
  exact Finset.sum_induction _ (‖·‖ < ‖u - u'‖) add (by rwa [norm_zero]) fun s _ =>
    (norm_mul_le_right (hφ _) _).trans_lt (add _ _ (key _ (hu _)) (key _ (hu' _)))

theorem hasCoeffsIn {φ : R →+* A} {x} {u : κ → MvPowerSeries σ A} (h : E.Solves (C.comp φ) x u)
    (h0 : ∀ i, constantCoeff (u i) = φ (E.origin i)) {S : Subring A} (hφ : ∀ c, φ c ∈ S)
    (hx : ∀ a, HasCoeffsIn S (x a)) (i : κ) : HasCoeffsIn S (u i) := by
  classical
  rw [← sub_add_cancel (u i) (C (φ (E.origin i)))]
  refine (coeffsIn σ S).add_mem (fun d => ?_) (hasCoeffsIn_C (hφ _))
  induction d using WellFoundedLT.induction generalizing i with | _ d ih
  have e := h i
  simp only [RingHom.comp_apply] at e
  rw [e, map_sub, map_sum, map_sum]
  simp only [coeff_C_mul]
  refine sub_mem (sum_mem fun a _ => mul_mem (hφ _) (hx a d)) (sum_mem fun s _ => mul_mem (hφ _) ?_)
  rw [coeff_mul]
  refine sum_mem fun ⟨a, b⟩ hab => ?_
  obtain rfl : a + b = d := by simpa using hab
  obtain rfl | ha := eq_zero_or_pos a
  · simp [h0]
  obtain rfl | hb := eq_zero_or_pos b
  · simp [h0]
  exact mul_mem (ih _ (lt_add_of_pos_right _ hb) _) (ih _ (lt_add_of_pos_left _ ha) _)

theorem boundedBy_sub {φ φ' : R →+* K} {u u' : κ → MvPowerSeries (Fin g) K} {ρ : ℝ}
    (h : E.Solves (C.comp φ) X u) (h' : E.Solves (C.comp φ') X u')
    (h0 : ∀ i, constantCoeff (u i) = φ (E.origin i))
    (h0' : ∀ i, constantCoeff (u' i) = φ' (E.origin i)) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    (hφ' : ∀ c, ‖φ' c‖ ≤ 1) (hρ : ∀ c, ‖φ' c - φ c‖ ≤ ρ) (i : κ) : BoundedBy ρ (u' i - u i) := by
  let w (i) : MvPowerSeries (Fin g) (K × K) := fun d => (coeff d (u i), coeff d (u' i))
  have e (i) : map (RingHom.fst K K) (w i) = u i := rfl
  have e' (i) : map (RingHom.snd K K) (w i) = u' i := rfl
  have H : E.Solves (C.comp (φ.prod φ')) X w := fun i =>
    eq_of_map_eq (φ := ![RingHom.fst K K, RingHom.snd K K]) (fun a b k => Prod.ext (k 0) (k 1))
      (Fin.forall_fin_two.2 ⟨by simpa [e] using h i, by simpa [e'] using h' i⟩)
  exact fun d => (H.hasCoeffsIn (S := congruentPairs K ((norm_nonneg _).trans (hρ 0)))
    (fun i => Prod.ext (h0 i) (h0' i)) (fun c => ⟨⟨hφ c, hφ' c⟩, hρ c⟩) hasCoeffsIn_X i d).2

end Quadrics.Solves

end MainClauses.AnabelianReciprocity.ProP.Comparison

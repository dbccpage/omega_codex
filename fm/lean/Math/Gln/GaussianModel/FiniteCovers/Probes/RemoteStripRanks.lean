import Gln.GaussianModel.FiniteCovers.Probes.TranslateCrossing
import Gln.GaussianModel.FiniteCovers.Probes.PrimeMultiples

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {M : Marking P} {w : ℕ} {p : Nat.Primes}
  {h ε ξ ℓ R : ℝ}

namespace Marking.Free
variable (f : M.Free w (strip h ξ (log p))) (ph : 0 < h)
include f ph

theorem part {x y : ℝ} (a : ξ ≤ x) (b : x + y ≤ ξ + log p) : M.Free w (strip h x y) :=
  f.mono (Layers.open_strip ph.le ..) (indicator_le_indicator_of_subset (preimage_mono (Ioo_subset_Ioo a b)) fun _ => ph.le)

theorem ae_excess_le (g : p ∈ P.good) (e : 0 < ε) (l : ℓ ∈ Icc 0 (log p)) (m : (1 + ε) * (h * log p) ≤ w) : ∀ᵐ v ∂placesOver P.D p, ∀ t,
    letI red := redAt v (ε * h * exp ξ * log p * P.D.ord p v)
    w * exc (red (M.V w t)) (red (P.mult w p ((1 + ε) * (h * log p)))) ≤
      w * exc (red (M.V w t)) (red (P.K w (strip h ξ ℓ))) + M.law.real (Ici t) * (h * (log p - ℓ)) + ε * (h * log p) := by
  filter_upwards [P.ae_at g, ae_liesOver P.D p, P.ae_fibred g] with v At o F t
  have lp := half_le_log p
  have n := M.width_pos f.mass_lt
  have pw := f.fibred.pos
  have pa : 0 < ε * h * exp ξ * log p * P.D.ord p v := by have := o.pos; positivity
  have ms : mass (strip h ξ (log p) : Z → ℝ) = h * log p := Layers.mass_strip (by linarith)
  have lt : mass (strip h ξ (log p) : Z → ℝ) < w := by linarith [f.width, mass_nonneg M.profile.profile]
  have k := At.mult (s := (1 + ε) * (h * log p)) (ξ := ξ) f.profile.profile lt ph.le (fun z => indicator_le_self' (fun _ _ => ph.le) z)
    fun z n => (indicator_apply_ne_zero.1 n.ne').1
  rw [show ((1 + ε) * (h * log p) - h * log p) * exp ξ = ε * h * exp ξ * log p by ring] at k
  have k := ((FiniteCoverTheory.redLE_iff pa).2 k).le o.regular pa
  have F := F ξ f.profile lt (fun z n => (indicator_apply_ne_zero.1 n).1) _ pa
  generalize ε * h * exp ξ * log p * P.D.ord p v = a at k F
  have cut := (F.splits (s := Finset.univ) (U := fun b : Bool => Z.pos ⁻¹' if b then Iio (ξ + ℓ) else Ioi (ξ + ℓ))
    ⟨fun b => .preimage Z.continuous_pos (by split_ifs; exacts [isOpen_Iio, isOpen_Ioi]),
      fun i _ j _ n => disjoint_left.2 fun z => by cases i <;> cases j <;> simp at n ⊢ <;> exact le_of_lt,
      (ae_pos_ne Z (ξ + ℓ)).mono fun z n _ => by simpa using n.symm⟩).inf_eq
  have e₁ : (Z.pos ⁻¹' Iio (ξ + ℓ)).indicator (strip h ξ (log p)) = strip h ξ ℓ := by
    simp only [strip, constIndicatorProfile, indicator_indicator, ← preimage_inter, Iio_inter_Ioo, min_eq_left (add_le_add_right l.2 ξ)]
  have e₂ : (Z.pos ⁻¹' Ioi (ξ + ℓ)).indicator (strip h ξ (log p)) = strip h (ξ + ℓ) (log p - ℓ) := by
    simp only [strip, constIndicatorProfile, indicator_indicator, ← preimage_inter, Ioi_inter_Ioo, max_eq_left (le_add_of_nonneg_right (a := ξ) l.1), add_add_sub_cancel]
  simp only [Fintype.univ_bool, Finset.inf_insert, Finset.inf_singleton, ↓reduceIte, Bool.false_eq_true, e₁, e₂] at cut
  have f' := f.part ph (x := ξ + ℓ) (y := log p - ℓ) (by linarith [l.1]) (by linarith)
  have rest := ((redAt v a).excess_spec_le _ _).trans_eq (f'.hasShare t isOpen_univ)
  rw [indicator_univ, f'.fibred.jetCorank_eq_mass_div₂, Layers.mass_strip (sub_nonneg.2 l.2), ← mul_div_assoc, le_div_iff₀ pw] at rest
  have two := excess_inf_le₂ (redAt v a (M.V w t)) (redAt v a (P.K w (strip h ξ ℓ))) (redAt v a (P.K w (strip h (ξ + ℓ) (log p - ℓ))))
  have tri := excess_triangle₄ (redAt v a (M.V w t)) (redAt v a (P.K w (strip h ξ (log p)))) (redAt v a (P.mult w p ((1 + ε) * (h * log p))))
  rw [cut] at two
  rw [excess_of_ge₂ k, Spec.rk_eq, Spec.rk_eq] at tri
  linear_combination (w : ℝ) * tri + (w : ℝ) * two + rest + P.mul_rk_K n f.profile.profile lt.le - ms - P.rk_mult n p ⟨by positivity, m⟩

theorem measure_le (g : p ∈ P.good) (e : ε ∈ Ioc 0 1) (l : ℓ ∈ Icc 0 (log p)) (m : 2 * (h * log p) ≤ w) (c : NearBoundedHeightSubbundle R (ε * (h * log p) / w) (M.poly w)) :
    (placesOver P.D p).real {v | ¬∀ t ∈ Ioc (-w : ℝ) 0, letI red := redAt v (ε * h * exp ξ * log p * P.D.ord p v)
      h * ℓ * M.law.real (Ici t) - w * exc (red (M.V w t)) (red (P.K w (strip h ξ ℓ))) ≤
        h * log p * (M.law.real (Ici t) - M.law.real (Ici (t + 3 * (h * log p))) + 4 * ε)} ≤
      (w / (h * log p) + 1) * (R / (ε * (h * log p) / w) / (ε * h * exp ξ * log p)) := by
  obtain ⟨e, e1⟩ := e
  obtain ⟨q, ne⟩ := exists_ne p
  obtain ⟨S, b, hS, near⟩ := c
  have lp := half_le_log p
  have n := M.width_pos f.mass_lt
  have pw := f.fibred.pos
  have px : 0 < h * log p := by positivity
  have pR := (ht_nonneg b).trans hS
  have ae := f.ae_excess_le ph g e l (le_trans (by gcongr; linarith) m)
  generalize hx : h * log p = x at *
  have u (p s) := P.neutral_of_const (P.const_mult w p s)
  let X (k : ℕ) := S ⊓ P.mult w q ((k + 1) * x)
  let T := P.mult w p ((1 + ε) * x)
  have bX (k) : Bdl (X k) := Bdl.inf b (u ..).1
  have cost (k) := ((cost_lengthBound_sup (bX k) (u p ((1 + ε) * x)).1).le (K := R) (by
    linarith [(u p ((1 + ε) * x)).2, ht_nonneg (Bdl.inf (bX k) (u p ((1 + ε) * x)).1), ht_nonneg (Bdl.sup (bX k) (u p ((1 + ε) * x)).1),
      show ht (X k) ≤ _ from ht_inf_neutral b (u ..)])).measure_le P.D (η := ε * x / w) (by positivity) p (Δ := ε * h * exp ξ * log p) (by positivity)
  refine le_trans ?_ ((Finset.sum_le_sum (s := .range ⌈w / x⌉₊) fun k _ => cost k).trans (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (ae.mono fun v ae bad => ?_))) (measureReal_biUnion_finset_le _ _)
  refine by_contra fun good => bad fun t m => ?_
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, k < (w + t) / x ∧ (w + t) / x ≤ k + 1 := by
    obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (div_pos (show 0 < w + t by linarith [m.1]) px)).ne'
    exact ⟨k, by simpa using (Nat.ceil_eq_iff k.succ_ne_zero).1 e⟩
  have loss := not_lt.1 fun h => good (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_ceil.2 (k1.trans_le (by gcongr; linarith [m.2]))), _, le_rfl, h⟩)
  rw [lt_div_iff₀ px] at k1; rw [div_le_iff₀ px] at k2
  have ae := ae t
  generalize ε * h * exp ξ * log p * P.D.ord p v = a at ae loss ⊢
  have d : dist (M.poly w ⊓ P.mult w q ((k + 1) * x)) (X k) ≤ ε * x / w := (dist_inf_inf ..).trans (by simpa)
  have key := M.excess_V_inf_mult f.mass_lt (t := t + 3 * x) (a := (k + 1) * x) (b := (1 + ε) * x) ne (by positivity) le_rfl (by positivity) (by nlinarith)
  rw [P.mult_of_nonpos w p le_rfl, inf_top_eq, inf_assoc] at key
  have a1 : exc (M.V w (t + 3 * x) ⊓ (M.poly w ⊓ P.mult w q ((k + 1) * x))) T ≤ ε * x / w + exc (X k) T :=
    (excess_mono₃ inf_le_right le_rfl).trans ((excess_triangle₄ _ (X k) _).trans (add_le_add_left ((excess_le_dist₂ ..).trans d) _))
  have a2 : exc (X k) T ≤ ε * x / w + exc (redAt v a (X k)) (redAt v a T) := by rw [exc, exc, Spec.rk_eq]; linarith
  have a3 : exc (redAt v a (X k)) (redAt v a T) ≤ ε * x / w + exc (redAt v a (M.V w t)) (redAt v a T) :=
    (excess_triangle₄ _ (redAt v a (M.V w t)) _).trans (add_le_add_left (((redAt v a).excess_spec_le ..).trans
      ((excess_mono₃ le_rfl (M.le_V n q (s := (k + 1) * x) (by linarith))).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le d)))) _)
  have z : 0 ≤ ε * x * M.law.real (Ici (t + 3 * x)) := by positivity
  linear_combination (w : ℝ) * a1 + (w : ℝ) * a2 + (w : ℝ) * a3 + ae - key + z + M.law.real (Ici t) * hx + 3 * mul_div_cancel₀ (ε * x) pw.ne'

end Marking.Free

theorem Plane.Translates.rk_inf_le {v a φ β u} (t : P.Translates w v a φ β u) (p : 0 < mass φ) (e : mass β = (1 - ε) * mass φ) (pe : 0 ≤ ε)
    {m : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW m) (V : L.Sub Unit) (s) : letI red := redJets v a (P.K w β)
    rk (jet _ V ⊓ cellFlag (P.K w) φ m s) - rk (red (jet _ V) ⊓ red (cellFlag (P.K w) β (fun z => m (z * u⁻¹)) s)) ≤
      ε + (mass φ * rk (jet (P.K w φ) V) - w * exc (redAt v a V) (redAt v a (P.K w φ))) / mass φ := by
  have k : redAt v a (P.K w φ) ≤ redAt v a (P.K w β) := by simpa using t.red_le isOpen_univ
  have l := t.flag_le c s
  generalize cellFlag (P.K w) φ m s = Y, cellFlag (P.K w) β (fun z => m (z * u⁻¹)) s = Y' at l
  have up (K) : redAt v a V ⊔ redAt v a K ≤ redAt v a (V ⊔ K) := (redAt v a).sup_le ..
  have a1 : exc (redAt v a ((V ⊔ P.K w φ) ⊓ Y.1)) (redAt v a (V ⊔ P.K w β) ⊓ redAt v a Y'.1) ≤ _ :=
    (excess_mono₃ ((redAt v a).inf_le ..) (inf_le_inf ((sup_le_sup_left k _).trans (up _)) l)).trans (excess_inf_right_le ..)
  have a1 := (rk_le_rk_add_excess _ _).trans (add_le_add_right a1 _)
  rw [excess_of_ge₂ (up _), Spec.rk_eq, Spec.rk_eq] at a1
  have r {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {K : (Z → ℝ) → α} {ψ Q} (f : Fibred K ψ w Q) (X : Jets (K ψ)) :
      mass ψ * (1 - rk X) = w * (1 - rk X.1) := by
    rw [← mul_div_cancel₀ (mass ψ) f.pos.ne', ← f.jetCorank_eq_mass_div₂, mul_assoc, mul_one_sub, Jets.corank_mul_rank, cork, f.rk_top]; ring
  have b1 := r t.fibred (jet _ V ⊓ Y)
  have b2 := r t.reduced (redJets v a _ (jet _ V) ⊓ redJets v a _ Y')
  have b3 := r t.fibred (jet _ V)
  have b4 := r t.fibred ⊥
  simp only [Jets.val_inf, val_jet, val_redJets, rk_bot, Jets.val_bot, e] at b1 b2 b3 b4
  rw [← sub_le_iff_le_add', le_div_iff₀ p, exc, Spec.rk_eq]
  linear_combination (w : ℝ) * a1 - b1 + b2 + b3 - b4 + mul_nonneg (mul_nonneg pe p.le) (rk_nonneg (redJets v a _ (jet _ V) ⊓ redJets v a _ Y'))

end FiniteCoverTheory

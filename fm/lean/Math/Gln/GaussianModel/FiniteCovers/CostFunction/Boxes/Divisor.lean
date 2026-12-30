import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.ZeroCounting
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LiouvilleHeights
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Cells
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Cost.Box
namespace Plane.Band.Crossing
variable {P : Plane L Z} {B : P.Band} (X : B.Crossing) {p : Nat.Primes} (A A' : L.Sub Unit)

def div (v : L.Place) : ℝ := ∑ p ∈ X.S, X.Δ p * P.D.ord p v

theorem ae_div : ∀ᵐ v, (∀ p ∈ X.S, P.D.ord p v = 0) ∨ ∃ p ∈ X.S, 0 < P.D.ord p v ∧ RegularPlace v ∧ ∀ q ≠ p, P.D.ord q v = 0 := by
  filter_upwards [Values.ae_one_prime P.D, ae_all_iff.2 fun p => Values.ae_placesOver.1 (ae_liesOver P.D p)] with v one r
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨p, m, e⟩ := by simpa using h
  have l : 0 < P.D.ord p v := (Places.order_nonneg _ _).lt_of_ne' e
  exact ⟨p, m, l, (r p l).regular, fun q ne => by_contra fun h => ne (one q p h e)⟩

theorem depth_div : Depth X.div := ⟨integrable_finsetSum _ fun _ _ => (Places.integrable_order _).const_mul _, X.ae_div.mono fun v h =>
  h.imp (fun h => Finset.sum_eq_zero fun p m => by simp [h p m]) fun ⟨p, m, l, r, _⟩ =>
    ⟨Finset.sum_pos' (fun q m => mul_nonneg (X.pos q m).le (Places.order_nonneg _ _)) ⟨p, m, mul_pos (X.pos p m) l⟩, r⟩⟩

theorem integral_div : ∫ v, X.div v = X.deg := (integral_finsetSum _ fun _ _ => (Places.integrable_order _).const_mul _).trans
  (Finset.sum_congr rfl fun p _ => by rw [integral_const_mul, Places.integral_order (P.D.div_nonneg p), P.D.divisorDegree_div, mul_one])

theorem coprime_div (h : p ∉ X.S) : Coprime (P.D.ord p) X.div := X.ae_div.mono fun v k =>
  k.symm.imp (fun ⟨_, m, _, _, e⟩ => e p (ne_of_mem_of_not_mem m h).symm) fun h => Finset.sum_eq_zero fun p m => by simp [h p m]

theorem integrable_excess_reduction (m : p ∈ X.S) : Integrable (fun v => exc (X.red p v A) (X.red p v A')) (placesOver P.D p) := by
  simp only [exc, Spec.rk_eq]
  exact (Meas.integrable_rk_over (D := P.D) (p := p) (Z := fun v => X.red p v A ⊔ X.red p v A')
    ((Meas _ _).sup (Meas.redAt _) (Meas.redAt _)) (X.pos p m)).sub (integrable_const _)

theorem excMod_div : excMod X.div A A' = ∑ p ∈ X.S, X.Δ p * ∫ v, exc (X.red p v A) (X.red p v A') ∂placesOver P.D p := by
  trans ∫ v, ∑ p ∈ X.S, excessUpToDepth A A' v (X.Δ p * P.D.ord p v)
  · refine integral_congr_ae (X.ae_div.mono fun v h => ?_)
    obtain h | ⟨p, m, -, -, e⟩ := h
    · simp +contextual [div, h]
    · dsimp only [div]; rw [Finset.sum_eq_single_of_mem p m, Finset.sum_eq_single_of_mem p m] <;> simp +contextual [e]
  rw [integral_finsetSum _ fun p _ => integrable_excessUpToDepth _ _ ((Places.integrable_order _).const_mul _)]
  refine Finset.sum_congr rfl fun p m => ?_
  rw [Integers.integral_placesOver, ← integral_const_mul]
  refine integral_congr_ae ((Values.ae_placesOver.1 (ae_liesOver P.D p)).mono fun v r => ?_)
  rcases (Places.order_nonneg (P.D.div p) v).eq_or_lt' with e | l
  · simp [PrimeDivisors.ord, e]
  · exact (excTo_red (r l).regular (mul_pos (X.pos p m) l) ..).trans (mul_assoc ..)

variable {A'} in
theorem excMod_div_eq (l : X.K ≤ A') : excMod X.div A A' = X.len * X.mean (X.beyond · A A') := by
  rw [excMod_div, len, mul_assoc, deg_mul_mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p m => ?_
  rw [mul_left_comm, X.beyond_eq _ _ m, ← integral_const_mul (cork _)]
  congr 2; ext v
  have k := (X.red p v).mono l
  rw [Jets.excess_jets_eq_div_corank, corank_reduction, mul_div_cancel₀ _ X.corank_K_pos.ne']
  simp only [hat_apply, val_jet, exc, sup_eq_left.2 k, sup_assoc, sup_eq_right.2 k]

theorem share_le_sh (m : p ∈ X.S) : X.share p A ≤ sh X.K A := by
  have := X.beyond_le A X.K m
  have e v : X.hat p v X.K = ⊥ := by ext1; simp [hat_apply]
  simpa only [X.beyond_eq _ _ m, e, excess_bot₂, ← share_eq, sh] using this

variable {A} in
theorem beyond_jet_le (a : Bdl A) (k : Bdl B.K) : X.len * X.mean (X.beyond · (A ⊔ B.K) A) ≤ ht A + ht B.K - ht (A ⊓ B.K) - ht (A ⊔ B.K) :=
  (mul_le_mul_of_nonneg_left (X.mean_mono fun _ m => (X.span_K m A).symm ▸ sub_le_sub_right (X.span_mono m le_rfl le_sup_left) _) X.len_nonneg).trans
    (X.liouville a k)

variable {A} in
theorem carry (f : P.Fin X.β) (a : Bdl A) (k : Bdl B.K) {N : B.J} (n : Bdl N.1) : X.len * (1 - sh X.K (A ⊔ A') - X.mean (X.beyond · N.1 A')) ≤
    ht A + ht B.K + ht N.1 + (P.E X.β + comass X.β * mass B.ψ * (1 - rk (jet B.K A ⊔ N))) / B.w := by
  have s := X.stepanov f (N := jet B.K A) (Bdl.sup a k) n
  have t := mul_le_mul_of_nonneg_left (X.mean_mono (f := fun p => 1 - sh X.K (A ⊔ A') - X.beyond p N.1 A')
    (g := fun p => 1 - X.span p (A ⊔ B.K) N.1 + X.beyond p (A ⊔ B.K) A) fun p m => by
      linarith [X.span_le_add (A ⊔ B.K) N.1 m A A', (X.span_mono m le_sup_left le_sup_right).trans (X.share_le_sh (A ⊔ A') m)]) X.len_nonneg
  have c (c : ℝ) : X.len * X.mean (fun _ => c) = X.len * c := by rw [len, mul_assoc, deg_mul_mean, ← Finset.sum_mul, mul_assoc, deg]
  rw [X.mean_add, X.mean_sub, mul_sub, c] at t
  rw [val_jet] at s
  linarith [X.beyond_jet_le a k, ht_nonneg (Bdl.inf a k)]

end Plane.Band.Crossing
end FiniteCoverTheory

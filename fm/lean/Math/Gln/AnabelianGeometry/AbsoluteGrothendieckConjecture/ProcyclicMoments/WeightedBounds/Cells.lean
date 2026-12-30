import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.BinomialBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.TensorPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.PolynomialBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap_eq_iff (e : ℕ) (y z : ℤ_[p]) :
    ap p e y = ap p e z ↔ ‖y - z‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ap
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  exact (ZMod.val_injective _).eq_iff

theorem ap_natCast {e K : ℕ} (h : K < p ^ e) : ap p e (K : ℤ_[p]) = K := by
  unfold ap
  rw [map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem mem_cell_iff {ι : Type} (e : ℕ) (a x : Lat p ι) :
    x ∈ cell p e a ↔ ∀ l, ap p e (x l) = ap p e (a l) := by
  simp only [cell, Set.mem_ofPred_eq, ap_eq_iff]

theorem tens_del {ι : Type} [Fintype ι] (e : ℕ) (K : ι → ℕ) (x : Lat p ι) :
    tens p (del p e) K x = if ∀ l, ap p e (x l) = K l then 1 else 0 := by
  unfold tens
  split_ifs with h
  · exact Finset.prod_eq_one fun l _ => by simp [del, h l]
  · push Not at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [del, hl])

theorem norm_int_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [Int.cast_natCast]; exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] n
  · rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] n

theorem del_real {ι : Type} [Fintype ι] (e : ℕ) (K : ι → ℕ) (hK : ∀ l, K l < p ^ e) :
    ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (del p e) K x := by
  classical
  have hc := AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_cell_clopen p e (fun l => (K l : ℤ_[p]))
  refine ⟨LocallyConstant.charFn ℂ_[p] hc, fun x => ?_⟩
  rw [tens_del]
  have hiff : x ∈ cell p e (fun l => (K l : ℤ_[p])) ↔ ∀ l, ap p e (x l) = K l := by
    rw [mem_cell_iff]
    simp only [ap_natCast p (hK _)]
  by_cases hx : x ∈ cell p e (fun l => (K l : ℤ_[p]))
  · rw [(LocallyConstant.charFn_eq_one ℂ_[p] x hc).2 hx, if_pos (hiff.1 hx)]
  · rw [(LocallyConstant.charFn_eq_zero ℂ_[p] x hc).2 hx, if_neg (fun h => hx (hiff.2 h))]

theorem tens_real {ι : Type} [Fintype ι] (u v : ℕ → ℤ_[p] → ℂ_[p]) (A : ℕ → ℕ → ℂ_[p]) (q q' : ℕ)
    (hu : ∀ i < q, ∀ x, u i x = ∑ j ∈ Finset.range q', A i j * v j x)
    (hv : ∀ K : ι → ℕ, (∀ l, K l < q') →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p v K x)
    (K : ι → ℕ) (hK : ∀ l, K l < q) :
    ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p u K x := by
  classical
  have hJ : ∀ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'), ∀ l, J l < q' :=
    fun J hJ l => Finset.mem_range.mp (Fintype.mem_piFinset.mp hJ l)
  choose! g hg using hv
  refine ⟨∑ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'), (∏ l, A (K l) (J l)) • g J,
    fun x => ?_⟩
  rw [lc_sum_apply]
  simp only [tens, LocallyConstant.smul_apply, smul_eq_mul]
  rw [Finset.prod_congr rfl (fun l _ => hu (K l) (hK l) (x l)), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun J hJm => ?_
  rw [hg J (hJ J hJm) x, tens, Finset.prod_mul_distrib]

theorem binomialBoundInitial_holds : BinomialBoundInitial p := by
  intro ι _ μ m x hx hcell
  have hS : TensorWeightedMassBound p μ (del p m) (fun _ => 1) (p ^ m) ((p : ℝ) ^ x) := by
    intro K hK f hf
    rw [Finset.prod_const_one, mul_one]
    refine hcell (fun l => (K l : ℤ_[p])) f fun y => ?_
    have hiff : y ∈ cell p m (fun l => (K l : ℤ_[p])) ↔ ∀ l, ap p m (y l) = K l := by
      rw [mem_cell_iff]; simp only [ap_natCast p (hK _)]
    rw [hf y, tens_del]
    exact ⟨fun hy => if_pos (hiff.1 hy), fun hy => if_neg (fun h => hy (hiff.2 h))⟩
  refine tensorPower_changeOfBasis_bound p ι μ (levelBinomialFunction p m) (del p m) (fun i j => ((j.choose i : ℕ) : ℂ_[p]))
    (fun k => P p (k * 0)) (fun _ => 1) (p ^ m) (p ^ m) _ (fun i _ x => (binomial_basis_holds p).1 m i x) ?_
    (fun _ => zero_le_one) (fun K hK => del_real p m K hK) (fun _ => (P_pos p _).le)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hS
  intro i _ j _
  rw [mul_zero, P_zero, mul_one]
  exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] _

theorem binomialBoundLevelOne_holds : BinomialBoundLevelOne p := by
  intro ι _ μ ρ y hρ hB a f hf
  have hp := (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set r : ℝ := ((p : ℝ) - 1) * ρ with hr
  have hbet : ∀ K : ι → ℕ, (∀ l, K l < p ^ 1) →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (levelBinomialFunction p 1) K x :=
    tens_real p (levelBinomialFunction p 1) (del p 1) (fun i j => ((j.choose i : ℕ) : ℂ_[p])) (p ^ 1) (p ^ 1)
      (fun i _ x => (binomial_basis_holds p).1 1 i x) (fun K hK => del_real p 1 K hK)
  have hS : TensorWeightedMassBound p μ (del p 1) (fun _ => P p r) (p ^ 1) ((p : ℝ) ^ y) := by
    refine tensorPower_changeOfBasis_bound p ι μ (del p 1) (levelBinomialFunction p 1)
      (fun b k => ((((-1 : ℤ) ^ (k - b) * (k.choose b : ℤ) : ℤ)) : ℂ_[p]))
      (fun _ => P p r) (fun k => P p (k * ρ)) (p ^ 1) (p ^ 1) _
      (fun i _ x => (binomial_basis_holds p).2 1 i x) ?_ (fun _ => (P_pos p _).le) hbet (fun _ => (P_pos p _).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB
    intro i _ j hj
    rw [pow_one] at hj
    have hj' : (j : ℝ) ≤ (p : ℝ) - 1 := by
      have : j + 1 ≤ p := hj
      have : ((j + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
      push_cast at this; linarith
    calc _ ≤ 1 * P p r := mul_le_mul_of_nonneg_right (norm_int_le_one p _) (P_pos p _).le
      _ ≤ P p (j * ρ) := by rw [one_mul]; exact P_anti p (mul_le_mul_of_nonneg_right hj' hρ)
  set K : ι → ℕ := fun l => ap p 1 (a l) with hK
  have hKl : ∀ l, K l < p ^ 1 := fun l => ap_lt p 1 (a l)
  have h1 := hS K hKl f (fun x => by
    rw [tens_del]
    by_cases hx : x ∈ cell p 1 a
    · rw [(hf x).1 hx, if_pos ((mem_cell_iff p 1 a x).1 hx)]
    · rw [(hf x).2 hx, if_neg (fun h => hx ((mem_cell_iff p 1 a x).2 h))])
  rw [Finset.prod_const, Finset.card_univ] at h1
  have hPr : P p r ^ Fintype.card ι = (p : ℝ) ^ (-(Fintype.card ι * r)) := by
    unfold P
    rw [← Real.rpow_mul_natCast hp0.le]; ring_nf
  rw [hPr] at h1
  have hpos : 0 < (p : ℝ) ^ (-(Fintype.card ι * r)) := Real.rpow_pos_of_pos hp0 _
  rw [← le_div_iff₀ hpos, Real.rpow_neg hp0.le, div_inv_eq_mul, ← Real.rpow_add hp0] at h1
  have heq : y + (Fintype.card ι : ℝ) * r = y + Fintype.card ι * ((p : ℝ) - 1) * ρ := by
    rw [hr]; ring
  rw [heq] at h1
  exact h1

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W

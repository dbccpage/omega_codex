import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.BoundedFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.CompositumBound

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

noncomputable section

open Filter Topology

variable {L : Type*} [NontriviallyNormedField L]

theorem orthonormalBaseExtension_lim (P : L → Prop) (f : L → L) (A : ℝ) (hA : 0 ≤ A)
    (hsub : ∀ z w, P z → P w → P (z - w))
    (hfsub : ∀ z w, P z → P w → f (z - w) = f z - f w)
    (hfb : ∀ z, P z → ‖f z‖ ≤ A * ‖z‖) [CompleteSpace L] (X : Set L)
    (hX : ∀ x ∈ X, ∀ ε : ℝ, 0 < ε → ∃ d, P d ∧ ‖x - d‖ < ε) :
    ∃ g : L → L, (∀ x ∈ X, ∃ d : ℕ → L, (∀ n, P (d n)) ∧ Tendsto d atTop (𝓝 x)) ∧
      ∀ x ∈ X, ∀ d : ℕ → L, (∀ n, P (d n)) → Tendsto d atTop (𝓝 x) →
        Tendsto (fun n => f (d n)) atTop (𝓝 (g x)) := by
  classical
  have hex : ∀ x (n : ℕ), ∃ d, x ∈ X → P d ∧ ‖x - d‖ < 1 / ((n : ℝ) + 1) := by
    intro x n
    by_cases hx : x ∈ X
    · obtain ⟨d, hd, hdx⟩ := hX x hx (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨d, fun _ => ⟨hd, hdx⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose d0 hd0 using hex
  have hconv : ∀ x ∈ X, Tendsto (d0 x) atTop (𝓝 x) := by
    intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hd0 x n hx).2.le
  have hP : ∀ x ∈ X, ∀ n, P (d0 x n) := fun x hx n => (hd0 x n hx).1
  have hdiff : ∀ a b : ℕ → L, (∀ n, P (a n)) → (∀ n, P (b n)) →
      ∀ n, ‖f (a n) - f (b n)‖ ≤ A * ‖a n - b n‖ := by
    intro a b ha hb n
    rw [← hfsub _ _ (ha n) (hb n)]
    exact hfb _ (hsub _ _ (ha n) (hb n))
  have hcs : ∀ x ∈ X, CauchySeq (fun n => f (d0 x n)) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc := (hconv x hx).cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (ε / (A + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hdiff (d0 x) (d0 x) (hP x hx) (hP x hx)
    have h2 : ‖d0 x m - d0 x n‖ < ε / (A + 1) := by rw [← dist_eq_norm]; exact hN m hm n hn
    calc ‖f (d0 x m) - f (d0 x n)‖ ≤ A * ‖d0 x m - d0 x n‖ := by
          rw [← hfsub _ _ (hP x hx m) (hP x hx n)]
          exact hfb _ (hsub _ _ (hP x hx m) (hP x hx n))
      _ ≤ A * (ε / (A + 1)) := mul_le_mul_of_nonneg_left h2.le hA
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hlim : ∀ x, ∃ y, x ∈ X → Tendsto (fun n => f (d0 x n)) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcs x hx)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hlim
  refine ⟨g, fun x hx => ⟨d0 x, hP x hx, hconv x hx⟩, ?_⟩
  intro x hx d hd hdx
  have h0 : Tendsto (fun n => f (d n) - f (d0 x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n => A * ‖d n - d0 x n‖) atTop (𝓝 (A * 0)) := by
      refine (Tendsto.const_mul A ?_)
      have := (hdx.sub (hconv x hx)).norm
      simpa using this
    rw [mul_zero] at h1
    exact squeeze_zero (fun n => norm_nonneg _) (hdiff d (d0 x) hd (hP x hx)) h1
  have := h0.add (hg x hx)
  simp only [sub_add_cancel, zero_add] at this
  exact this

abbrev finiteSumData (L : Type*) := Σ n : ℕ, (Fin n → L) × (Fin n → L)

def sumDataValue (r : finiteSumData L) : L := ∑ k, r.2.1 k * r.2.2 k

def sumDataFunctionalValue (l : L → L) (r : finiteSumData L) : L := ∑ k, l (r.2.1 k) * r.2.2 k

def sumDataIsAdmissible (K' H' : Subfield L) (r : finiteSumData L) : Prop :=
  (∀ k, r.2.1 k ∈ H') ∧ ∀ k, IsAlgebraic K' (r.2.2 k)

def sumDataAppend (r s : finiteSumData L) : finiteSumData L :=
  ⟨r.1 + s.1, (Fin.append r.2.1 s.2.1, Fin.append r.2.2 s.2.2)⟩

theorem sumDataValue_app (r s : finiteSumData L) : sumDataValue (sumDataAppend r s) = sumDataValue r + sumDataValue s := by
  show ∑ k : Fin (r.1 + s.1), Fin.append r.2.1 s.2.1 k * Fin.append r.2.2 s.2.2 k =
    ∑ k, r.2.1 k * r.2.2 k + ∑ k, s.2.1 k * s.2.2 k
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem sumDataFunctionalValue_app (l : L → L) (r s : finiteSumData L) :
    sumDataFunctionalValue l (sumDataAppend r s) = sumDataFunctionalValue l r + sumDataFunctionalValue l s := by
  show ∑ k : Fin (r.1 + s.1), l (Fin.append r.2.1 s.2.1 k) * Fin.append r.2.2 s.2.2 k =
    ∑ k, l (r.2.1 k) * r.2.2 k + ∑ k, l (s.2.1 k) * s.2.2 k
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem sumDataIsAdmissible_app {K' H' : Subfield L} {r s : finiteSumData L} (hr : sumDataIsAdmissible K' H' r)
    (hs : sumDataIsAdmissible K' H' s) : sumDataIsAdmissible K' H' (sumDataAppend r s) := by
  constructor
  · intro k
    simp only [sumDataAppend]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hr.1 i
    · rw [Fin.append_right]; exact hs.1 i
  · intro k
    simp only [sumDataAppend]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hr.2 i
    · rw [Fin.append_right]; exact hs.2 i

def sumDataNeg (r : finiteSumData L) : finiteSumData L := ⟨r.1, (fun k => -r.2.1 k, r.2.2)⟩

theorem sumDataValue_neg (r : finiteSumData L) : sumDataValue (sumDataNeg r) = -sumDataValue r := by
  simp [sumDataValue, sumDataNeg, Finset.sum_neg_distrib]
  rfl

theorem sumDataFunctionalValue_neg (l : L → L) (hl : ∀ z, l (-z) = -l z) (r : finiteSumData L) :
    sumDataFunctionalValue l (sumDataNeg r) = -sumDataFunctionalValue l r := by
  simp [sumDataFunctionalValue, sumDataNeg, hl, Finset.sum_neg_distrib]
  rfl

theorem sumDataIsAdmissible_neg {K' H' : Subfield L} {r : finiteSumData L} (hr : sumDataIsAdmissible K' H' r) :
    sumDataIsAdmissible K' H' (sumDataNeg r) :=
  ⟨fun k => H'.neg_mem (hr.1 k), hr.2⟩

def sumDataSMul (c : L) (r : finiteSumData L) : finiteSumData L := ⟨r.1, (r.2.1, fun k => c * r.2.2 k)⟩

theorem sumDataValue_smulR (c : L) (r : finiteSumData L) : sumDataValue (sumDataSMul c r) = c * sumDataValue r := by
  simp only [sumDataValue, sumDataSMul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem sumDataFunctionalValue_smulR (l : L → L) (c : L) (r : finiteSumData L) :
    sumDataFunctionalValue l (sumDataSMul c r) = c * sumDataFunctionalValue l r := by
  simp only [sumDataFunctionalValue, sumDataSMul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

def sumDataMul (r s : finiteSumData L) : finiteSumData L :=
  ⟨r.1 * s.1, (fun k => r.2.1 (finProdFinEquiv.symm k).1 * s.2.1 (finProdFinEquiv.symm k).2,
    fun k => r.2.2 (finProdFinEquiv.symm k).1 * s.2.2 (finProdFinEquiv.symm k).2)⟩

theorem sumDataValue_mulR (r s : finiteSumData L) : sumDataValue (sumDataMul r s) = sumDataValue r * sumDataValue s := by
  show ∑ k : Fin (r.1 * s.1), r.2.1 (finProdFinEquiv.symm k).1 * s.2.1 (finProdFinEquiv.symm k).2 *
      (r.2.2 (finProdFinEquiv.symm k).1 * s.2.2 (finProdFinEquiv.symm k).2) =
    (∑ k, r.2.1 k * r.2.2 k) * ∑ k, s.2.1 k * s.2.2 k
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p => r.2.1 p.1 * s.2.1 p.2 * (r.2.2 p.1 * s.2.2 p.2))]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

def maxUnramifiedImage : Subfield ℂ_[p] := (maxUnramified p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p])

theorem maxUnramifiedImage_le : maxUnramifiedImage p ≤ completedMaxUnramified p := Subfield.le_topologicalClosure _

def unramifiedResidueAlgClosed : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a : ℕ → ℂ_[p], (∀ i, a i ∈ maxUnramifiedImage p) → (∀ i, ‖a i‖ ≤ 1) →
    ∃ y ∈ maxUnramifiedImage p, ‖y‖ ≤ 1 ∧ ‖y ^ n + ∑ i ∈ Finset.range n, a i * y ^ i‖ < 1

variable {p}

theorem exists_maxUnramifiedImage_norm_sub_lt_one (x : ℂ_[p]) (hx : x ∈ completedMaxUnramified p) : ∃ b ∈ maxUnramifiedImage p, ‖x - b‖ < 1 := by
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hx 1 one_pos
  exact ⟨b, hb, by rwa [← dist_eq_norm]⟩

theorem exists_norm_aeval_lt_one_of_maxUnramifiedImage (h : unramifiedResidueAlgClosed p) (P : Polynomial (completedMaxUnramified p)) (hP : P.Monic)
    (hn : 0 < P.natDegree) (hc : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) :
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 := by
  have key : ∀ i, ∃ b ∈ maxUnramifiedImage p, ‖(P.coeff i : ℂ_[p]) - b‖ < 1 :=
    fun i => exists_maxUnramifiedImage_norm_sub_lt_one _ (P.coeff i).2
  choose a ha hd using key
  have han : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    have h1 := IsUltrametricDist.norm_add_le_max ((P.coeff i : ℂ_[p])) (a i - P.coeff i)
    rw [add_sub_cancel] at h1
    refine h1.trans (max_le (hc i) ?_)
    rw [norm_sub_rev]; exact (hd i).le
  obtain ⟨y, hyS, hy1, hyQ⟩ := h P.natDegree hn a ha han
  refine ⟨y, maxUnramifiedImage_le p hyS, hy1, ?_⟩
  have hev : Polynomial.aeval y P =
      y ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, (P.coeff i : ℂ_[p]) * y ^ i := by
    conv_lhs => rw [hP.as_sum]
    simp [map_sum, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rfl
  have hdiff : Polynomial.aeval y P =
      (y ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, a i * y ^ i) +
        ∑ i ∈ Finset.range P.natDegree, ((P.coeff i : ℂ_[p]) - a i) * y ^ i := by
    rw [hev, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : ‖∑ i ∈ Finset.range P.natDegree, ((P.coeff i : ℂ_[p]) - a i) * y ^ i‖ < 1 := by
    obtain ⟨i, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hn.ne') (fun i => ((P.coeff i : ℂ_[p]) - a i) * y ^ i)
    refine lt_of_le_of_lt hle ?_
    rw [norm_mul, norm_pow]
    calc ‖(P.coeff i : ℂ_[p]) - a i‖ * ‖y‖ ^ i ≤ ‖(P.coeff i : ℂ_[p]) - a i‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hy1
      _ < 1 := by rw [mul_one]; exact hd i
  rw [hdiff]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hyQ hs)

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res

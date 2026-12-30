import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.CommonKernel

noncomputable section

open Classical

namespace PadicSections.G.DerivationSpanInduction

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.DerivationIterateRules PadicSections.G.IteratedDerivationKernel

variable {k R ι : Type} [Field k] [Field R] [Algebra k R]
variable {F₁ : Subfield R} {Vs : Subring R} {δ : ι → R → R} {x : ι → k} {p : ℕ}

theorem step (H : Hyp F₁ Vs δ x p) (hp : p.Prime) [CharP R p] (i : ι) (T : Set ι) (e : ℕ) :
    e ≤ p → ∀ h ∈ Gk F₁ Vs δ T, (δ i)^[e] h = 0 →
      h ∈ Submodule.span k (Gk F₁ Vs δ (insert i T)) := by
  by_cases hi : i ∈ T
  · intro _ h hh _
    rw [Set.insert_eq_of_mem hi]
    exact Submodule.subset_span hh
  induction e with
  | zero =>
    intro _ h _ he
    rw [show h = 0 from he]
    exact Submodule.zero_mem _
  | succ e ih =>
    intro hep h hh he
    set X := algebraMap k R (x i) with hX
    have hXF : X ∈ F₁ := H.hxF i
    have hX1 : δ i X = 1 := by rw [H.hx i i, if_pos rfl]
    set g := (δ i)^[e] h with hg
    have hgG : g ∈ Gk F₁ Vs δ T := iter_G H i e hh
    have hgi : δ i g = 0 := by
      rw [hg, ← Function.iterate_succ_apply' (δ i) e h]; exact he
    have hgG' : g ∈ Gk F₁ Vs δ (insert i T) := by
      refine ⟨hgG.1, hgG.2.1, fun t ht => ?_⟩
      rcases Set.mem_insert_iff.1 ht with rfl | ht
      · exact hgi
      · exact hgG.2.2 t ht
    set c : k := ((e.factorial : k))⁻¹ * x i ^ e with hc
    have hcR : algebraMap k R c = ((e.factorial : R))⁻¹ * X ^ e := by
      rw [hc, map_mul, map_inv₀, map_natCast, map_pow]
    have hfac : ((e.factorial : ℕ) : R) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff R p] at h0
      have := (Nat.Prime.dvd_factorial hp).1 h0
      omega
    have hinvF : ((e.factorial : R))⁻¹ ∈ F₁ := F₁.inv_mem (natCast_mem F₁ _)
    have hinv0 : δ i ((e.factorial : R))⁻¹ = 0 :=
      d_inv (H.hD i) (natCast_mem F₁ _) (d_natCast (H.hD i) _)
    have hcF : algebraMap k R c ∈ F₁ := by rw [hcR]; exact F₁.mul_mem hinvF (F₁.pow_mem hXF _)
    have hcgF : algebraMap k R c * g ∈ F₁ := F₁.mul_mem hcF hgG.1
    set h' := h - algebraMap k R c * g with hh'
    have hh'G : h' ∈ Gk F₁ Vs δ T := by
      refine ⟨F₁.sub_mem hh.1 hcgF, Vs.sub_mem hh.2.1 (Vs.mul_mem (H.hkV c) hgG.2.1), fun t ht => ?_⟩
      have hti : t ≠ i := fun h => hi (h ▸ ht)
      have hXt : δ t X = 0 := by rw [H.hx t i, if_neg hti]
      have hct : δ t (algebraMap k R c) = 0 := by
        rw [hcR, (H.hD t _ hinvF _ (F₁.pow_mem hXF e)).2.2, d_pow_zero (H.hD t) hXF hXt,
          d_inv (H.hD t) (natCast_mem F₁ _) (d_natCast (H.hD t) _)]
        ring
      rw [d_sub (H.hD t) hh.1 hcgF, hh.2.2 t ht, derOn_const_mul (H.hD t) hcF hct hgG.1, hgG.2.2 t ht]
      ring
    have he' : (δ i)^[e] h' = 0 := by
      rw [hh', iter_sub H i e _ hh.1 _ hcgF, hcR, mul_assoc,
        derivation_iterate_const_mul H i e hinvF hinv0 _ (F₁.mul_mem (F₁.pow_mem hXF _) hgG.1),
        d_iter_pow_mul (H.hD i) hXF hgG.1 hX1 hgi e, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul, ← hg,
        sub_self]
    have hsp := ih (by omega) h' hh'G he'
    have : h = h' + c • g := by rw [Algebra.smul_def, hh']; ring
    rw [this]
    exact Submodule.add_mem _ hsp (Submodule.smul_mem _ c (Submodule.subset_span hgG'))

theorem span_all (H : Hyp F₁ Vs δ x p) (hp : p.Prime) [CharP R p] (T : Finset ι) :
    Gk F₁ Vs δ ∅ ⊆ Submodule.span k (Gk F₁ Vs δ (T : Set ι)) := by
  induction T using Finset.induction_on with
  | empty => simpa using (Submodule.subset_span : Gk F₁ Vs δ ∅ ⊆ _)
  | insert i T _ ih =>
    refine ih.trans ?_
    rw [Finset.coe_insert]
    refine Submodule.span_le.2 fun h hh => ?_
    exact step H hp i T p le_rfl h hh (H.hn i h hh.1)

theorem span_univ [Fintype ι] (H : Hyp F₁ Vs δ x p) (hp : p.Prime) [CharP R p] {h : R}
    (hF : h ∈ F₁) (hV : h ∈ Vs) :
    h ∈ Submodule.span k {g | g ∈ F₁ ∧ g ∈ Vs ∧ ∀ i, δ i g = 0} := by
  have := span_all H hp Finset.univ ⟨hF, hV, fun t ht => absurd ht (Set.notMem_empty t)⟩
  simpa [Gk] using this

end PadicSections.G.DerivationSpanInduction

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.BidegreeFiltration
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem poly_adj (V : Subgroup F) (h : V → ℂ_[p]) :
    h ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0) ↔ h ∈ BidegreeProductSpan p ρ V {d | d.2 = 0} := by
  constructor
  · intro hh
    have hh' : h ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0)) := hh
    rw [Algebra.adjoin_eq_span] at hh'
    refine (Submodule.span_le.2 ?_) hh'
    intro x hx
    have key : ∃ l0 : List (V → ℂ_[p]), (∀ φ ∈ l0, φ ∈ HomsOfWeight₂ p ρ V 0) ∧ x = l0.prod := by
      induction hx using Submonoid.closure_induction with
      | mem y hy => exact ⟨[y], by simpa using hy, by simp⟩
      | one => exact ⟨[], by simp, rfl⟩
      | mul a b _ _ ha hb =>
        obtain ⟨la, hla, rfl⟩ := ha
        obtain ⟨lb, hlb, rfl⟩ := hb
        exact ⟨la ++ lb, fun φ h => (List.mem_append.1 h).elim (hla φ) (hlb φ), by simp⟩
    obtain ⟨l0, hl0, rfl⟩ := key
    exact Submodule.subset_span ⟨(l0.length, 0), by simp, l0, [], rfl, rfl, hl0, by simp, by simp⟩
  · intro hh
    suffices hs : BidegreeProductSpan p ρ V {d | d.2 = 0} ≤ Subalgebra.toSubmodule (Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0)) from hs hh
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩
    have : l1 = [] := List.length_eq_zero_iff.1 (h1.trans hd)
    subst this
    show l0.prod * ([] : List (V → ℂ_[p])).prod ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0)
    rw [List.prod_nil, mul_one]
    exact Subalgebra.list_prod_mem _ fun φ hφ => Algebra.subset_adjoin (hl0 φ hφ)

theorem poly_adj2 (V : Subgroup F) (h : V → ℂ_[p]) :
    h ∈ Submodule.span ℂ_[p] {h | ∃ u ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0), h = u ∨ ∃ ψ ∈ HomsOfWeight₂ p ρ V 1, h = u * ψ} ↔
      h ∈ BidegreeProductSpan p ρ V {d | d.2 < 2} := by
  constructor
  · refine fun hh => (Submodule.span_le.2 ?_) hh
    rintro g ⟨u, hu, hg | ⟨ψ, hψ, hg⟩⟩ <;> rw [SetLike.mem_coe, hg]
    · refine bidegreeProductSpan_mono p ρ V ?_ ((poly_adj p ρ V u).1 hu)
      intro d hd; simp only [Set.mem_setOf_eq] at hd ⊢; omega
    · rw [mul_comm]
      refine bidegreeProductSpan_mono p ρ V ?_ (weightOne_mul_mem_bidegreeProductSpan p ρ V _ hψ ((poly_adj p ρ V u).1 hu))
      rintro d ⟨e, he, rfl⟩; simp only [Set.mem_setOf_eq] at he ⊢; omega
  · refine fun hh => (Submodule.span_le.2 ?_) hh
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩
    have hu : l0.prod ∈ Algebra.adjoin ℂ_[p] (HomsOfWeight₂ p ρ V 0) :=
      Subalgebra.list_prod_mem _ fun φ hφ => Algebra.subset_adjoin (hl0 φ hφ)
    simp only [Set.mem_setOf_eq] at hd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | hd
    · have : l1 = [] := List.length_eq_zero_iff.1 (h1.trans (by omega))
      subst this
      exact Submodule.subset_span ⟨l0.prod, hu, Or.inl (by simp)⟩
    · obtain ⟨ψ, rfl⟩ := List.length_eq_one_iff.1 (h1.trans hd)
      exact Submodule.subset_span ⟨l0.prod, hu, Or.inr ⟨ψ, hl1 ψ (by simp), by simp⟩⟩

def commutationInvariantSubmodule (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {h | ∀ u v w, h (w * (u * v)) = h (w * (v * u))}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb u v w => by simp only [Pi.add_apply, ha u v w, hb u v w]
  smul_mem' := fun c h hh u v w => by simp only [Pi.smul_apply, hh u v w]

theorem list_prod_hom_mul_comm (V : Subgroup F) (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, isContinuousHomToCp p V φ) :
    ∀ u v w, l.prod (w * (u * v)) = l.prod (w * (v * u)) := by
  induction l with
  | nil => intro u v w; rfl
  | cons φ l ih =>
    intro u v w
    have hφ := (hl φ (by simp)).2
    simp only [List.prod_cons, Pi.mul_apply, ih (fun ψ h => hl ψ (List.mem_cons_of_mem _ h)) u v w, hφ, add_comm (φ u)]

theorem bidegreeProductSpan_mul_mul_comm (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeProductSpan p ρ V D) :
    ∀ u v w, h (w * (u * v)) = h (w * (v * u)) := by
  have : BidegreeProductSpan p ρ V D ≤ commutationInvariantSubmodule p V := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩ u v w
    simp only [Pi.mul_apply,
      list_prod_hom_mul_comm p V l0 (fun φ h => isHom_of_mem_Hw p ρ V (hl0 φ h)) u v w,
      list_prod_hom_mul_comm p V l1 (fun φ h => isHom_of_mem_Hw p ρ V (hl1 φ h)) u v w]
  exact this hh

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences

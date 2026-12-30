import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isDivOf_unique_of_isFunField (hF : IsFunField ka K) {f : K} {D D' : HDiv ka K} (h : IsDivOf ka K f D)
    (h' : IsDivOf ka K f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
  have e : V.1.valuation t ^ D V = V.1.valuation t ^ D' V := by rw [← h V t ht, ← h' V t ht]
  have hi := fun m n : ℤ => zpow_le_zpow_iff_right_of_lt_one₀ (a := V.1.valuation t) (m := m) (n := n)
    (DivisorDegreeElementary.unif_pos ht) ht.1
  exact le_antisymm ((hi _ _).1 e.ge) ((hi _ _).1 e.le)

theorem mem_riemannRochSpace_of_isDivOf_sub {f : K} {E E1 : HDiv ka K} (hE : 0 ≤ E) (h : IsDivOf ka K f (E - E1)) :
    f ∈ LSp E1 := by
  apply Submodule.subset_span
  intro V t ht
  show V.1.valuation f ≤ V.1.valuation t ^ (-(E1 V))
  rw [h V t ht, Finsupp.sub_apply,
    zpow_le_zpow_iff_right_of_lt_one₀ (DivisorDegreeElementary.unif_pos ht) ht.1]
  have := Finsupp.le_def.1 hE V
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem ncard_effectiveDivisors_in_class_le [Finite ka] (hF : IsFunField ka K) (n : ℕ) (A : HDiv ka K) :
    {E : HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ E - A ∈ Prin ka K}.Finite ∧
      {E : HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ E - A ∈ Prin ka K}.ncard ≤ Nat.card ka ^ (n + 1) := by
  classical
  set T := {E : HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ E - A ∈ Prin ka K}
  have hT : T.Finite := (finite_effectiveDivisors_deg_eq hF n).subset fun E hE => ⟨hE.1, hE.2.1⟩
  refine ⟨hT, ?_⟩
  rcases T.eq_empty_or_nonempty with h0 | ⟨E1, hE1⟩
  · rw [h0, Set.ncard_empty]; exact Nat.zero_le _
  obtain ⟨g, hg⟩ := exists_nat_isGenus hF
  have hfd : ∀ D : HDiv ka K, FiniteDimensional ka (LSp D) := fun D => (hg.1 D).1
  haveI := hfd E1
  haveI : Finite (LSp E1) := Module.finite_of_finite ka
  have hP : ∀ E ∈ T, E - E1 ∈ Prin ka K := fun E hE => by
    have : E - E1 = (E - A) - (E1 - A) := by abel
    rw [this]; exact sub_mem hE.2.2 hE1.2.2
  let φ : HDiv ka K → K := fun E => if h : E - E1 ∈ Prin ka K then Classical.choose h else 0
  have hφ : ∀ E ∈ T, φ E ≠ 0 ∧ IsDivOf ka K (φ E) (E - E1) := fun E hE => by
    simp only [φ, dif_pos (hP E hE)]
    exact (Classical.choose_spec (hP E hE))
  have hle : T.ncard ≤ ((LSp E1 : Submodule ka K) : Set K).ncard :=
    Set.ncard_le_ncard_of_injOn φ (fun E hE => mem_riemannRochSpace_of_isDivOf_sub hE.1 (hφ E hE).2)
      (fun E hE E' hE' he => by
        have h1 := (hφ E hE).2
        have h2 := (hφ E' hE').2
        rw [he] at h1
        have := isDivOf_unique_of_isFunField hF h1 h2
        simpa using this) (Set.toFinite _)
  have hc : ((LSp E1 : Submodule ka K) : Set K).ncard = Nat.card ka ^ Module.finrank ka (LSp E1) := by
    rw [← Nat.card_coe_set_eq]; exact Module.natCard_eq_pow_finrank
  rw [hc] at hle
  have hup := finrank_riemannRochSpace_le_deg_add_one₂ hF hfd E1 hE1.1
  rw [hE1.2.1] at hup
  have hr : Module.finrank ka (LSp E1) ≤ n + 1 := by omega
  exact hle.trans (Nat.pow_le_pow_right Nat.card_pos hr)

end G
end PadicSections

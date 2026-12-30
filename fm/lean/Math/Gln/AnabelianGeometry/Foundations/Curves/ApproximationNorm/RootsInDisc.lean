import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.PolynomialRoots
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.FiniteFibres
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximationNormBounds
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

omit [Field Ω] in
theorem card_eq_sum_count (s : Multiset Ω) (Z : Finset Ω) (hs : ∀ z ∈ s, z ∈ Z) :
    (Multiset.card s : ℤ) = ∑ z ∈ Z, (s.count z : ℤ) := by
  rw [← Multiset.toFinset_sum_count_eq, Nat.cast_sum]
  refine Finset.sum_subset (fun z hz => hs z (Multiset.mem_toFinset.1 hz)) fun z _ hz => ?_
  rw [Multiset.count_eq_zero.2 (fun h => hz (Multiset.mem_toFinset.2 h))]; rfl

theorem sum_eq_card_roots_filter_sub (b : ConstantFieldWithResidueMap l Ω κ) (t : F) (E : HDiv Ω F) (c : b.O) (P Q : Polynomial Ω)
    (h : ∀ z : Ω, (P.rootMultiplicity z : ℤ) - Q.rootMultiplicity z = E.sum fun R n => if ArtinSchreierPicard.Val R t z then n else 0) :
    (E.sum fun R m => if ∃ z : b.O, ArtinSchreierPicard.Val R t z.1 ∧ b.r z = b.r c then m else 0) =
      ((P.roots.filter fun z => ‖b.j (z - c.1)‖ < 1).card : ℤ) -
        (Q.roots.filter fun z => ‖b.j (z - c.1)‖ < 1).card := by
  set pr : HPlace Ω F → Prop := fun R => ∃ z : b.O, ArtinSchreierPicard.Val R t z.1 ∧ b.r z = b.r c with hpr
  set ch : HPlace Ω F → Ω := fun R => if hR : pr R then (Classical.choose hR).1 else 0 with hch
  set Z : Finset Ω := (E.support.filter pr).image ch ∪
    ((P.roots + Q.roots).filter fun z => ‖b.j (z - c.1)‖ < 1).toFinset with hZ
  have hchs : ∀ R (hR : pr R), ArtinSchreierPicard.Val R t (ch R) ∧ ‖b.j (ch R - c.1)‖ < 1 := by
    intro R hR
    have hs := Classical.choose_spec hR
    have e : ch R = (Classical.choose hR).1 := by rw [hch]; exact dif_pos hR
    rw [e]
    exact ⟨hs.1, (norm_sub_lt_one_iff_residue_eq_key b _ c).2 ⟨(Classical.choose hR).2, hs.2⟩⟩
  have hZd : ∀ z ∈ Z, ‖b.j (z - c.1)‖ < 1 := by
    intro z hz
    rcases Finset.mem_union.1 hz with h1 | h1
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 h1
      exact (hchs R (Finset.mem_filter.1 hR).2).2
    · exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 h1)).2
  have hcnt : ∀ (S : Polynomial Ω), (∀ z ∈ S.roots.filter (fun z => ‖b.j (z - c.1)‖ < 1), z ∈ Z) →
      ((S.roots.filter fun z => ‖b.j (z - c.1)‖ < 1).card : ℤ) = ∑ z ∈ Z, (S.rootMultiplicity z : ℤ) := by
    intro S hS
    rw [card_eq_sum_count _ Z hS]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Multiset.count_filter, if_pos (hZd z hz), Polynomial.count_roots]
  have hPZ : ∀ z ∈ P.roots.filter (fun z => ‖b.j (z - c.1)‖ < 1), z ∈ Z := by
    intro z hz
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨?_, (Multiset.mem_filter.1 hz).2⟩))
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_filter.1 hz).1)
  have hQZ : ∀ z ∈ Q.roots.filter (fun z => ‖b.j (z - c.1)‖ < 1), z ∈ Z := by
    intro z hz
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨?_, (Multiset.mem_filter.1 hz).2⟩))
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_filter.1 hz).1)
  rw [hcnt P hPZ, hcnt Q hQZ, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun z _ => h z]
  unfold Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R hRs => ?_
  show (if pr R then E R else 0) = ∑ x ∈ Z, (if ArtinSchreierPicard.Val R t x then E R else 0)
  by_cases hR : pr R
  · rw [if_pos hR]
    have hz0 : ch R ∈ Z := Finset.mem_union_left _ (Finset.mem_image.2 ⟨R, Finset.mem_filter.2 ⟨hRs, hR⟩, rfl⟩)
    rw [Finset.sum_eq_single (ch R)]
    · rw [if_pos (hchs R hR).1]
    · intro z _ hne
      rw [if_neg]
      intro hv
      exact hne (place_val_unique hv (hchs R hR).1)
    · intro hn; exact absurd hz0 hn
  · rw [if_neg hR]
    refine (Finset.sum_eq_zero fun z hz => ?_).symm
    rw [if_neg]
    intro hv
    obtain ⟨hzO, hzr⟩ := (norm_sub_lt_one_iff_residue_eq_key b z c).1 (hZd z hz)
    exact hR ⟨⟨z, hzO⟩, hv, hzr⟩

end ApproximationNormBounds
end PadicSections.G.LocalCurveModels

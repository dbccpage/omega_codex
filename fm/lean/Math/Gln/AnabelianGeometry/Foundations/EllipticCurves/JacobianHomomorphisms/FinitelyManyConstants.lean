import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.JacobianFinitelyManyConstants
open PadicSections.B PadicSections.G.LocalCurveModels

section Pole
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem unique_pole [IsAlgClosed κ] (hBase : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField κ F) (Q : HPlace κ F) :
    ∃ z : F, 1 < Q.1.valuation z ∧ ∀ V : HPlace κ F, V ≠ Q → V.1.valuation z ≤ 1 := by
  obtain ⟨⟨g, hg⟩, hunif, -, hL0, -, hdeg, -⟩ := hBase κ F hF
  set D : HDiv κ F := ((g : ℤ) + 1) • Finsupp.single Q 1
  have hD : ∀ V, V ≠ Q → D V = 0 := fun V hV => by simp [D, Finsupp.single_apply, Ne.symm hV]
  have hDQ : D Q = (g : ℤ) + 1 := by simp [D]
  have hdegD : HDiv.deg D = (g : ℤ) + 1 := by
    simp only [D, HDiv.deg]
    rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp), hdeg]; simp
  obtain ⟨hfd, hle⟩ := hg.1 D
  rw [hdegD] at hle
  have hex : ∃ z, InL D z ∧ z ∉ Set.range (algebraMap κ F) := by
    by_contra hno
    push_neg at hno
    have hsub : LSp D ≤ Submodule.span κ {(1 : F)} := by
      rw [LSp, Submodule.span_le]
      intro z hz
      obtain ⟨c, rfl⟩ := hno z hz
      change algebraMap κ F c ∈ Submodule.span κ {(1 : F)}
      rw [Submodule.mem_span_singleton]; exact ⟨c, by simp [Algebra.smul_def]⟩
    have h1 := Submodule.finrank_mono hsub
    rw [finrank_span_singleton one_ne_zero] at h1
    omega
  obtain ⟨z, hzD, hzc⟩ := hex
  have hle1 : ∀ V : HPlace κ F, V ≠ Q → V.1.valuation z ≤ 1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    have := hzD V t ht
    rwa [hD V hV, neg_zero, zpow_zero] at this
  refine ⟨z, ?_, hle1⟩
  by_contra hnot
  push_neg at hnot
  have hz0 : z ∈ LSp (0 : HDiv κ F) := by
    apply Submodule.subset_span
    intro V t ht
    rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    by_cases hV : V = Q
    · rw [hV]; exact hnot
    · exact hle1 V hV
  have h10 : (1 : F) ∈ LSp (0 : HDiv κ F) := by
    apply Submodule.subset_span
    intro V t ht; simp
  have hne : (⟨1, h10⟩ : LSp (0 : HDiv κ F)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨z, hz0⟩
  apply hzc
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Algebra.smul_def] using this

theorem push_eq_of_agree (Q : HPlace κ F) (z : F) (hz : 1 < Q.1.valuation z)
    (hz' : ∀ V : HPlace κ F, V ≠ Q → V.1.valuation z ≤ 1) (s1 s2 : ConstantPreservingAut₃ κ F) (h : s1.σ z = s2.σ z) :
    HPlace.push s1 Q = HPlace.push s2 Q := by
  by_contra hne
  have h1 : 1 < (HPlace.push s1 Q).1.valuation (s1.σ z) := by
    have := (HPlace.push_lt_iff s1 Q 1 (s1.σ z)).2 (by simpa using hz)
    simpa using this
  obtain ⟨V, hV⟩ : ∃ V, HPlace.push s2 V = HPlace.push s1 Q := ⟨_, HPlace.push_inv s2 _⟩
  have hVQ : V ≠ Q := fun e => hne (by rw [← hV, e])
  have h2 : (HPlace.push s2 V).1.valuation (s2.σ z) ≤ (HPlace.push s2 V).1.valuation 1 := by
    rw [HPlace.push_le_iff]; simpa using hz' V hVQ
  rw [hV, ← h, map_one] at h2
  exact absurd h1 (not_lt.2 h2)

end Pole

section Push
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem divisor_push_congr_on_support (s1 s2 : ConstantPreservingAut₃ κ F) (D : HDiv κ F) (h : ∀ Q ∈ D.support, HPlace.push s1 Q = HPlace.push s2 Q) :
    HDiv.push s1 D = HDiv.push s2 D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_congr h

theorem pic_push_congr (s1 s2 : ConstantPreservingAut₃ κ F) (D : HDiv κ F) (h : ∀ Q ∈ D.support, HPlace.push s1 Q = HPlace.push s2 Q) :
    Pic.push s1 (QuotientAddGroup.mk D) = Pic.push s2 (QuotientAddGroup.mk D) := by
  change QuotientAddGroup.mk (HDiv.push s1 D) = QuotientAddGroup.mk (HDiv.push s2 D)
  rw [divisor_push_congr_on_support s1 s2 D h]

theorem agree_closure (f g : F →+* F) (T : Set F) (h : ∀ x ∈ T, f x = g x) :
    ∀ x ∈ Subfield.closure T, f x = g x := by
  intro x hx
  have hle : Subfield.closure T ≤ f.eqLocusField g := by
    rw [Subfield.closure_le]; exact h
  exact hle hx

theorem fin_consts (F₀ : Subfield F) (htop : Subfield.closure (Set.range (algebraMap κ F) ∪ (F₀ : Set F)) = ⊤) (z : F) :
    ∃ C : Finset κ, z ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap κ F '' (C : Set κ)) := by
  have hz : z ∈ Subfield.closure (Set.range (algebraMap κ F) ∪ (F₀ : Set F)) := by rw [htop]; trivial
  have mono : ∀ C C' : Finset κ, C ⊆ C' → Subfield.closure ((F₀ : Set F) ∪ algebraMap κ F '' (C : Set κ)) ≤
      Subfield.closure ((F₀ : Set F) ∪ algebraMap κ F '' (C' : Set κ)) := fun C C' h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (by exact_mod_cast h)))
  induction hz using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | hx
    · exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · exact ⟨∅, Subfield.subset_closure (Or.inl hx)⟩
  | one => exact ⟨∅, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨C1, h1⟩ := hx; obtain ⟨C2, h2⟩ := hy
    exact ⟨C1 ∪ C2, add_mem (mono _ _ Finset.subset_union_left h1) (mono _ _ Finset.subset_union_right h2)⟩
  | neg x _ hx => obtain ⟨C, h⟩ := hx; exact ⟨C, neg_mem h⟩
  | inv x _ hx => obtain ⟨C, h⟩ := hx; exact ⟨C, inv_mem h⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C1, h1⟩ := hx; obtain ⟨C2, h2⟩ := hy
    exact ⟨C1 ∪ C2, mul_mem (mono _ _ Finset.subset_union_left h1) (mono _ _ Finset.subset_union_right h2)⟩

end Push

end PadicSections.G.JacobianFinitelyManyConstants

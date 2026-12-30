import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.LinearDisjointness₂

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ConstantFieldDescentStatement

variable {K k Fk : Type} [Field K] [Field k] [Algebra K k] [Field Fk] [Algebra k Fk]

def LDj (L : IntermediateField K k) (F₀ : Subfield Fk) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fk) (c : Fin n → k), (∀ i, x i ∈ fK L F₀) → c ≠ 0 →
    ∑ i, c i • x i = 0 → ∃ c' : Fin n → k, (∀ i, c' i ∈ L) ∧ c' ≠ 0 ∧ ∑ i, c' i • x i = 0

def IsPlaceDefinedOver (L : IntermediateField K k) (F₀ : Subfield Fk) (v : HPlace k Fk) : Prop :=
  ((∃ t ∈ fK L F₀, IsUnif v t) ∧
    ∀ f ∈ fK L F₀, f ∈ v.1 → ∃ c ∈ L, v.1.valuation (f - algebraMap k Fk c) < 1) ∧
  ∀ N : ℕ, LSp ((N : ℤ) • Finsupp.single v 1) =
    Submodule.span k ((LSp ((N : ℤ) • Finsupp.single v 1) : Set Fk) ∩ fK L F₀)

end PadicSections.G.LinearDisjointness₂

namespace PadicSections.G.LinearDisjointness₂

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ConstantFieldDescentStatement

def ConstantFieldDescentOnePlace : Prop :=
  ∀ (p : ℕ) (K k : Type) [Field K] [Field k] [Algebra K k], p.Prime → CharP K p →
    IsAlgClosure K k →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk] (F₀ : Subfield Fk) (g : ℕ), IsFunField k Fk →
    IsGenus k Fk (g : ℤ) → Kf (k := k) K F₀ → ∀ v : HPlace k Fk,
    ∃ K' : IntermediateField K k, FiniteDimensional K K' ∧
      ∀ K'' : IntermediateField K k, K' ≤ K'' → FiniteDimensional K K'' → LDj K'' F₀ ∧ IsPlaceDefinedOver K'' F₀ v

theorem place_nonempty {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] {g : ℤ}
    (hff : IsFunField k Fk) (hgen : IsGenus k Fk g) : Nonempty (HPlace k Fk) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have htop : LSp (0 : HDiv k Fk) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    exact Submodule.subset_span (fun V => (IsEmpty.false V).elim)
  have hfd : FiniteDimensional k (LSp (0 : HDiv k Fk)) := (hgen.1 0).1
  rw [htop] at hfd
  have : FiniteDimensional k Fk := Module.Finite.equiv (Submodule.topEquiv)
  obtain ⟨x, hx, -⟩ := hff.2.1
  exact hx (Algebra.IsIntegral.isIntegral x).isAlgebraic

end PadicSections.G.LinearDisjointness₂

namespace PadicSections.G.LinearDisjointness₂

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.ConstantFieldDescentStatement

theorem constant_field_descent_of_onePlace (hKp : PadicSections.G.ThetaVarieties.PlaceDivisorFunctionFieldClause) (h1 : ConstantFieldDescentOnePlace) : GxD := by
  intro p K k _ _ _ hp hc ha Fk _ _ F₀ g hff hgen hg1 hkf
  have key : ∀ S : Finset (HPlace k Fk), ∃ K' : IntermediateField K k, FiniteDimensional K K' ∧
      ∀ K'' : IntermediateField K k, K' ≤ K'' → FiniteDimensional K K'' →
        ∀ v ∈ S, IsPlaceDefinedOver K'' F₀ v := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · exact ⟨⊥, inferInstance, fun _ _ _ v hv => absurd hv (Finset.notMem_empty v)⟩
    · intro a S _ ih
      obtain ⟨K₁, h₁, hK₁⟩ := ih
      obtain ⟨K₂, h₂, hK₂⟩ := h1 p K k hp hc ha Fk F₀ g hff hgen hkf a
      refine ⟨K₁ ⊔ K₂, inferInstance, fun K'' hle hfd v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact (hK₂ K'' (le_sup_right.trans hle) hfd).2
      · exact hK₁ K'' (le_sup_left.trans hle) hfd v hv
  obtain ⟨κ₀, hdeg, hrk⟩ := hKp p k Fk g hp ha.isAlgClosed
    (charP_of_injective_algebraMap (algebraMap K k).injective p) hff hgen
  obtain ⟨v₀⟩ := place_nonempty hff hgen
  obtain ⟨K₁, h₁, hK₁⟩ := key (insert v₀ κ₀.support)
  obtain ⟨K₂, h₂, hK₂⟩ := h1 p K k hp hc ha Fk F₀ g hff hgen hkf v₀
  refine ⟨K₁ ⊔ K₂, inferInstance, fun K'' hle hfd => ?_⟩
  have hQ := hK₁ K'' (le_sup_left.trans hle) hfd
  refine ⟨(hK₂ K'' (le_sup_right.trans hle) hfd).1, v₀, κ₀, hdeg, hrk, ?_,
    (hQ v₀ (Finset.mem_insert_self _ _)).2⟩
  intro v hv
  have hv' : v ∈ insert v₀ κ₀.support := by
    rcases hv with rfl | hv
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hv
  exact (hQ v hv').1

end PadicSections.G.LinearDisjointness₂

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem genus_eq_finrank_formSubspace_zero : gen k F = Module.finrank k (FormSubspaceOfDivisor (0 : Dv k F)) := rfl

theorem exists_spanning_family_regular_forms (h : 2 ≤ gen k F) : ∃ r : ℕ, 1 ≤ r ∧ r + 1 = gen k F ∧ ∃ f : Fin (r + 1) → F,
    LinearIndependent k f ∧ (∀ i, f i ∈ WW (0 : Dv k F)) ∧
    ∀ z ∈ FormSubspaceOfDivisor (0 : Dv k F), ∃ c : Fin (r + 1) → k, z = ∑ i, c i • f i := by
  have := finiteDimensional_WS (0 : Dv k F)
  have hg : Module.finrank k (FormSubspaceOfDivisor (0 : Dv k F)) = (gen k F - 1) + 1 := by
    rw [← genus_eq_finrank_formSubspace_zero]; omega
  let b := Module.finBasisOfFinrankEq k (FormSubspaceOfDivisor (0 : Dv k F)) hg
  refine ⟨gen k F - 1, by omega, by omega, fun i => (b i : F), ?_, fun i => ?_, fun z hz => ?_⟩
  · exact b.linearIndependent.map' (FormSubspaceOfDivisor (0 : Dv k F)).subtype (Submodule.ker_subtype _)
  · exact (mem_formSubspaceOfDivisor_iff _ _).mp (b i).2
  · refine ⟨fun i => b.repr ⟨z, hz⟩ i, ?_⟩
    have e := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    exact e.symm

theorem canonical_subfield_eq_adjoin_ratios {r : ℕ} (f : Fin (r + 1) → F) (h0 : f 0 ≠ 0) (hW : ∀ i, f i ∈ WW (0 : Dv k F))
    (hs : ∀ z ∈ FormSubspaceOfDivisor (0 : Dv k F), ∃ c : Fin (r + 1) → k, z = ∑ i, c i • f i) :
    can k F = IntermediateField.adjoin k {z | ∃ i j : Fin (r + 1), z = f i / f j} := by
  apply le_antisymm
  · show IntermediateField.adjoin k (rat k F) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨p, hp, q, hq, rfl⟩
    have hE : ∀ y ∈ FormSubspaceOfDivisor (0 : Dv k F),
        y / f 0 ∈ IntermediateField.adjoin k {z | ∃ i j : Fin (r + 1), z = f i / f j} := by
      intro y hy
      obtain ⟨c, rfl⟩ := hs y hy
      rw [Finset.sum_div]
      refine IntermediateField.sum_mem _ fun i _ => ?_
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin k {z | ∃ i j : Fin (r + 1), z = f i / f j}
        (show f i / f 0 ∈ {z | ∃ i j : Fin (r + 1), z = f i / f j} from ⟨i, 0, rfl⟩))
    rw [← div_div_div_cancel_right₀ h0 p q]
    exact div_mem (hE p (Submodule.subset_span hp)) (hE q (Submodule.subset_span hq))
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨i, j, rfl⟩
    show f i / f j ∈ IntermediateField.adjoin k (rat k F)
    exact IntermediateField.subset_adjoin k (rat k F) (show f i / f j ∈ rat k F from ⟨f i, hW i, f j, hW j, rfl⟩)

theorem sysDeg_le_two_genus_sub_two {r : ℕ} (f : Fin (r + 1) → F) (h0 : ∀ i, f i ≠ 0) (hW : ∀ i, f i ∈ WW (0 : Dv k F)) :
    sysDeg k f ≤ 2 * (gen k F : ℤ) - 2 := by
  rw [← deg_linearSystemDivisor, ← deg_form_divisor_eq_two_genus_sub_two (one_ne_zero : (1 : F) ≠ 0)]
  apply deg_mono
  refine Finsupp.le_def.mpr fun V => ?_
  rw [baseDivisor_apply_eq_neg_iInf_ord, form_divisor_apply_eq_formOrder]
  obtain ⟨i, hi⟩ := exists_ord_eq_iInf V f
  rw [← hi]
  have h1 := ((hW i).resolve_left (h0 i)) V
  rw [ordw_eq_ord_add_ordw_one V (h0 i)] at h1
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
  omega

theorem canonicalSubfield_eq_top_or_finrank_eq_two (h : 2 ≤ gen k F) :
    can k F = ⊤ ∨ (Module.finrank (can k F) F = 2 ∧ ∃ u : F, can k F = k⟮u⟯) := by
  obtain ⟨r, hr, hrg, f, hf, hW, hs⟩ := exists_spanning_family_regular_forms h
  have h0 : ∀ i, f i ≠ 0 := hf.ne_zero
  have hE := canonical_subfield_eq_adjoin_ratios f (h0 0) hW hs
  obtain ⟨hfin, -, h2, h3⟩ := degs r f (can k F) hr hf hE
  have h4 := sysDeg_le_two_genus_sub_two f h0 hW
  have h5 : (0 : ℤ) < Module.finrank (can k F) F := by exact_mod_cast Module.finrank_pos
  have hrg' : (r : ℤ) + 1 = gen k F := by exact_mod_cast hrg
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have h6 : (Module.finrank (can k F) F : ℤ) ≤ 2 := by nlinarith
  rcases (show (Module.finrank (can k F) F : ℤ) = 1 ∨ (Module.finrank (can k F) F : ℤ) = 2 by omega)
    with h7 | h7
  · left
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast h7)
  · right
    refine ⟨by exact_mod_cast h7, h3 ?_⟩
    rw [h7] at h2 ⊢
    omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

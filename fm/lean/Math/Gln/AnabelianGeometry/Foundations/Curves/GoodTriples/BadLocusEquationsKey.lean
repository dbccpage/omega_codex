import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Polynomials.BihomogeneousZeroSetUnion
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.LinearConditionsOnMembers

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial PadicSections.B PadicSections.O

theorem key_bad_locus_equations_iff {k F : Type} [Field k] [Field F] [Algebra k F] (p l n : ℕ) (hp : 0 < p) (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (hJ0 : ExactFormBihomogeneousLocus k F p)
    (Ga Gb : HDiv k F) (ra rb : ℕ) (fa : Fin ra → F) (fb : Fin rb → F)
    (Za Zb DZ : HDiv k F) :
    ∃ Q : Set (MvPolynomial (Fin ra ⊕ Fin rb) k), (∀ q ∈ Q, JBiHom q) ∧
      ∀ (si : Fin ra → k) (si' : Fin rb → k) (Da Db : HDiv k F),
        LinearSystemMember fa si ≠ 0 → IsDivOf k F (LinearSystemMember fa si) Da → 0 ≤ Da + Ga →
        LinearSystemMember fb si' ≠ 0 → IsDivOf k F (LinearSystemMember fb si') Db → 0 ≤ Db + Gb →
        ((∀ q ∈ Q, eval (Sum.elim si si') q = 0) ↔
          ((∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0 ∨ DZ V ≠ 0) →
              (Da + Ga) V = 0 ∧ (Db + Gb) V = 0 ∧ V ∉ (∅ : Finset (HPlace k F))) →
            ¬ NoExactFormTriple p l n (Da + Ga + Za) (Db + Gb + Zb) DZ)) := by
  classical
  let WA : HPlace k F → Submodule k (Fin ra → k) := fun V =>
    (LSp (Ga - Finsupp.single V 1)).comap (LinearCombinationLinearMap fa)
  let WB : HPlace k F → Submodule k (Fin rb → k) := fun V =>
    (LSp (Gb - Finsupp.single V 1)).comap (LinearCombinationLinearMap fb)
  have h1 : ∀ V : HPlace k F, ∃ Q : Set (MvPolynomial (Fin ra ⊕ Fin rb) k),
      (∀ q ∈ Q, JBiHom q) ∧ ∀ (si : Fin ra → k) (si' : Fin rb → k),
        (∀ q ∈ Q, eval (Sum.elim si si') q = 0) ↔ (si ∈ WA V ∨ si' ∈ WB V) := by
    intro V
    obtain ⟨Q, hQ, hE⟩ := bihomogeneous_zeroSet_union _ _ (bihomogeneous_vanishingLinearPolynomials_inl (r' := rb) (WA V)) (bihomogeneous_vanishingLinearPolynomials_inr (r := ra) (WB V))
    refine ⟨Q, hQ, fun si si' => ?_⟩
    rw [hE, forall_eval_eq_zero_iff_comp_mem, forall_eval_eq_zero_iff_comp_mem, Sum.elim_comp_inl, Sum.elim_comp_inr]
  choose QV hQVb hQVe using h1
  let S : Finset (HPlace k F) := Za.support ∪ Zb.support ∪ DZ.support
  obtain ⟨Q1, hQ1b, hQ1e⟩ := bihomogeneous_zeroSet_finite_union S QV (fun V _ => hQVb V)
  have helt : ∀ i : Fin n, p * (i : ℕ) / n < p := fun i =>
    Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)
  have h2 := fun i : Fin n => hJ0
    (((p * (i : ℕ) : ℕ) : ℤ) • DZ + ((p * (i : ℕ) / n : ℕ) : ℤ) • (Ga + Za) -
      ((p * (i : ℕ) / n + 1 : ℕ) : ℤ) • (Gb + Zb)) _ (helt i) ra rb fa fb
  choose HH hHb hHe using h2
  obtain ⟨Q2, hQ2b, hQ2e⟩ := bihomogeneous_zeroSet_finite_union
    (Finset.univ.filter (fun i : Fin n => 0 < (i : ℕ) ∧ ¬ l ∣ (i : ℕ)))
    (fun i => (HH i : Set (MvPolynomial (Fin ra ⊕ Fin rb) k))) (fun i _ h hh => hHb i h hh)
  obtain ⟨Q, hQb, hQe⟩ := bihomogeneous_zeroSet_union Q1 Q2 hQ1b hQ2b
  refine ⟨Q, hQb, ?_⟩
  intro si si' Da Db ha hDa h0a hb hDb h0b
  have e1 : ∀ V, (si ∈ WA V ∨ si' ∈ WB V) ↔ ((Da + Ga) V ≠ 0 ∨ (Db + Gb) V ≠ 0) := by
    intro V
    simp only [WA, WB, Submodule.mem_comap, linearCombinationLinearMap_apply]
    rw [add_apply_ne_zero_iff_mem_riemannRochSpace hu hDa h0a V, add_apply_ne_zero_iff_mem_riemannRochSpace hu hDb h0b V]
  have e3 : ∀ i : Fin n, (∀ h ∈ (HH i : Set (MvPolynomial (Fin ra ⊕ Fin rb) k)),
      eval (Sum.elim si si') h = 0) ↔
      HasExactFormDivisorGe (((p * (i : ℕ) : ℕ) : ℤ) • DZ + ((p * (i : ℕ) / n : ℕ) : ℤ) • (Da + Ga + Za) -
        ((p * (i : ℕ) / n + 1 : ℕ) : ℤ) • (Db + Gb + Zb)) := by
    intro i
    simp only [Finset.mem_coe]
    rw [← hHe i si si' Da Db ha hb hDa hDb]
    simp only [smul_add]
    abel
  rw [hQe, hQ1e, hQ2e]
  simp only [hQVe, e1, e3]
  constructor
  · rintro (⟨V, hV, hV'⟩ | ⟨i, hi, hE⟩) hoff hgood
    · have hm : Za V ≠ 0 ∨ Zb V ≠ 0 ∨ DZ V ≠ 0 := by
        simp only [S, Finset.mem_union, Finsupp.mem_support_iff] at hV
        tauto
      obtain ⟨hA, hB, -⟩ := hoff V hm
      tauto
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hgood i hi.1 i.2 hi.2 hE
  · intro h
    by_cases hoff : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0 ∨ DZ V ≠ 0) →
        (Da + Ga) V = 0 ∧ (Db + Gb) V = 0 ∧ V ∉ (∅ : Finset (HPlace k F))
    · have hng := h hoff
      unfold NoExactFormTriple at hng
      push Not at hng
      obtain ⟨i, hi0, hin, hil, hE⟩ := hng
      exact Or.inr ⟨⟨i, hin⟩, by simp [hi0, hil], hE⟩
    · push Not at hoff
      obtain ⟨V, hV, hV'⟩ := hoff
      left
      refine ⟨V, ?_, ?_⟩
      · simp only [S, Finset.mem_union, Finsupp.mem_support_iff]
        tauto
      · by_contra hc
        push Not at hc
        exact Finset.notMem_empty V (hV' hc.1 hc.2)

end G
end PadicSections

end

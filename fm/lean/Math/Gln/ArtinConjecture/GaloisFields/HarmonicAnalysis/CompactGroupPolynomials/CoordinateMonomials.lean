import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW

variable {n : ℕ} {sp : Prop}

abbrev EntryConjugateIndex (n : ℕ) := Fin (2 * n + 1) × Fin (2 * n + 1) × Bool

def cf (g : grp n sp) (x : EntryConjugateIndex n) : ℂ := if x.2.2 then conj (g.val.val x.1 x.2.1) else g.val.val x.1 x.2.1

def entryMonomial (s : Multiset (EntryConjugateIndex n)) : grp n sp → ℂ := fun g => (s.map (cf g)).prod

def Mon (n : ℕ) (sp : Prop) (j : ℕ) : Set (grp n sp → ℂ) :=
  {F | ∃ s : Multiset (EntryConjugateIndex n), Multiset.card s ≤ j ∧ F = entryMonomial s}

def PS (n : ℕ) (sp : Prop) (j : ℕ) : Submodule ℂ (grp n sp → ℂ) := Submodule.span ℂ (Mon n sp j)

lemma Mon_mono {j j' : ℕ} (h : j ≤ j') : Mon n sp j ⊆ Mon n sp j' := fun _ ⟨s, hs, e⟩ => ⟨s, hs.trans h, e⟩

lemma polynomialSpace_monotone : Monotone (PS n sp) := fun _ _ h => Submodule.span_mono (Mon_mono h)

lemma one_mem_polynomialSpace (j : ℕ) : (1 : grp n sp → ℂ) ∈ PS n sp j :=
  Submodule.subset_span ⟨0, by simp, by funext g; simp [entryMonomial]⟩

lemma entryCoordinate_mem_polynomialSpace (x : EntryConjugateIndex n) : (fun g : grp n sp => cf g x) ∈ PS n sp 1 :=
  Submodule.subset_span ⟨{x}, by simp, by funext g; simp [entryMonomial]⟩

lemma Mon_mul {j j' : ℕ} {F F' : grp n sp → ℂ} (hF : F ∈ Mon n sp j) (hF' : F' ∈ Mon n sp j') :
    F * F' ∈ Mon n sp (j + j') := by
  obtain ⟨s, hs, rfl⟩ := hF
  obtain ⟨s', hs', rfl⟩ := hF'
  exact ⟨s + s', by simp; omega, by funext g; simp [entryMonomial]⟩

lemma mul_mem_polynomialSpace {j j' : ℕ} {f f' : grp n sp → ℂ} (hf : f ∈ PS n sp j) (hf' : f' ∈ PS n sp j') :
    f * f' ∈ PS n sp (j + j') := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    induction hf' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Mon_mul hx hy)
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add x y _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

lemma degreeFiltration_le_polynomialSpace : ∀ j, ArtinGalois.BalanceStatements.Deg n sp j ≤ PS n sp j
  | 0 => by
      show Submodule.span ℂ {1} ≤ _
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_polynomialSpace 0
  | j + 1 => by
      show ArtinGalois.BalanceStatements.Deg n sp j ⊔ _ ≤ _
      refine sup_le ((degreeFiltration_le_polynomialSpace j).trans (polynomialSpace_monotone (Nat.le_succ j))) ?_
      rw [Submodule.span_le]
      rintro F ⟨f, hf, a, b, h | h⟩ <;> subst h
      · exact mul_mem_polynomialSpace (degreeFiltration_le_polynomialSpace j hf) (entryCoordinate_mem_polynomialSpace (n := n) (sp := sp) (a, b, false))
      · exact mul_mem_polynomialSpace (degreeFiltration_le_polynomialSpace j hf) (entryCoordinate_mem_polynomialSpace (n := n) (sp := sp) (a, b, true))

lemma Deg_mono : Monotone (ArtinGalois.BalanceStatements.Deg n sp) := monotone_nat_of_le_succ fun j => by
  show ArtinGalois.BalanceStatements.Deg n sp j ≤ ArtinGalois.BalanceStatements.Deg n sp j ⊔ _
  exact le_sup_left

lemma entryMonomial_mem_degreeFiltration (s : Multiset (EntryConjugateIndex n)) : (entryMonomial s : grp n sp → ℂ) ∈ ArtinGalois.BalanceStatements.Deg n sp (Multiset.card s) := by
  induction s using Multiset.induction with
  | empty =>
    show _ ∈ Submodule.span ℂ {1}
    exact Submodule.subset_span (by funext g; simp [entryMonomial])
  | cons x s ih =>
    rw [Multiset.card_cons]
    show _ ∈ ArtinGalois.BalanceStatements.Deg n sp _ ⊔ _
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨entryMonomial s, ih, x.1, x.2.1, ?_⟩)
    rcases x with ⟨a, b, c⟩
    cases c
    · left; funext g; simp [entryMonomial, cf, mul_comm]
    · right; funext g; simp [entryMonomial, cf, mul_comm]

lemma polynomialSpace_le_degreeFiltration (j : ℕ) : PS n sp j ≤ ArtinGalois.BalanceStatements.Deg n sp j := by
  rw [PS, Submodule.span_le]
  rintro F ⟨s, hs, rfl⟩
  exact Deg_mono hs (entryMonomial_mem_degreeFiltration s)

theorem Deg_eq (j : ℕ) : ArtinGalois.BalanceStatements.Deg n sp j = PS n sp j := le_antisymm (degreeFiltration_le_polynomialSpace j) (polynomialSpace_le_degreeFiltration j)

end ArtinGaloisProofs.CompactGroupHaarGrading

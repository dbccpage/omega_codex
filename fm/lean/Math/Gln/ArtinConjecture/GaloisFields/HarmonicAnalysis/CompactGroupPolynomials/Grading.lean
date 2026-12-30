import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.Continuity
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.Main
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW

variable {n : ℕ} {sp : Prop}

lemma ofCnt_count (s : Multiset (EntryConjugateIndex n)) : (∑ x, Multiset.replicate (s.count x) x) = s := by
  ext y
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

def BoundedExponentMonomials (n : ℕ) (sp : Prop) (j : ℕ) : Finset (grp n sp → ℂ) :=
  (Finset.univ : Finset (EntryConjugateIndex n → Fin (j + 1))).image fun c => entryMonomial (∑ x, Multiset.replicate (c x : ℕ) x)

lemma Mon_sub (j : ℕ) : Mon n sp j ⊆ (BoundedExponentMonomials n sp j : Set (grp n sp → ℂ)) := by
  rintro F ⟨s, hs, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨fun x => ⟨s.count x, by
    have := Multiset.count_le_card x s; omega⟩, Finset.mem_univ _, ?_⟩)
  show entryMonomial (∑ x, Multiset.replicate (s.count x) x) = entryMonomial s
  rw [ofCnt_count]

lemma polynomialSpace_le_span_boundedExponentMonomials (j : ℕ) : PS n sp j ≤ Submodule.span ℂ (BoundedExponentMonomials n sp j : Set (grp n sp → ℂ)) :=
  Submodule.span_mono (Mon_sub j)

instance PS_fin (j : ℕ) : FiniteDimensional ℂ (PS n sp j) := Submodule.finiteDimensional_of_le (polynomialSpace_le_span_boundedExponentMonomials j)

lemma finrank_polynomialSpace_le (j : ℕ) : Module.finrank ℂ (PS n sp j) ≤ (j + 1) ^ Fintype.card (EntryConjugateIndex n) := by
  calc Module.finrank ℂ (PS n sp j) ≤ Module.finrank ℂ (Submodule.span ℂ (BoundedExponentMonomials n sp j : Set (grp n sp → ℂ))) :=
        Submodule.finrank_mono (polynomialSpace_le_span_boundedExponentMonomials j)
    _ ≤ (BoundedExponentMonomials n sp j).card := finrank_span_finset_le_card _
    _ ≤ (Finset.univ : Finset (EntryConjugateIndex n → Fin (j + 1))).card := Finset.card_image_le
    _ = _ := by simp

lemma Deg_fin (j : ℕ) : FiniteDimensional ℂ (ArtinGalois.BalanceStatements.Deg n sp j) := by
  rw [Deg_eq]; infer_instance

lemma Deg_rank (j : ℕ) : Module.finrank ℂ (ArtinGalois.BalanceStatements.Deg n sp j) ≤ (j + 1) ^ Fintype.card (EntryConjugateIndex n) := by
  rw [Deg_eq]; exact finrank_polynomialSpace_le j

lemma one_le_card_entryConjugateIndex : 1 ≤ Fintype.card (EntryConjugateIndex n) := Fintype.card_pos

theorem graded (q : ℕ) (hq : 2 ≤ q) :
    ArtinGalois.BalanceStatements.Graded (V := Unit) (G := fun _ => grp n sp) (fun _ => q) (fun _ => ArtinGalois.BalanceStatements.Deg n sp)
      (Fintype.card (EntryConjugateIndex n)) (fun _ => 1) where
  two := fun _ => hq
  cardFilterLe := fun _ => by
    calc _ ≤ (Finset.univ : Finset Unit).card := Finset.card_filter_le _ _
      _ = 1 := rfl
  cont := fun _ j f hf => continuous_of_mem_polynomialSpace ((Deg_eq j).le hf)
  zero := fun _ => rfl
  mono := fun _ => Deg_mono
  mul := fun _ j j' f hf f' hf' => (Deg_eq _).ge (mul_mem_polynomialSpace ((Deg_eq j).le hf) ((Deg_eq j').le hf'))
  cj := fun _ j f hf => (Deg_eq j).ge (star_mem_polynomialSpace ((Deg_eq j).le hf))
  inv := fun _ j f hf => ⟨fun a b => (Deg_eq j).ge (comp_mem_polynomialSpace (fun g => a * g * b) (twoSided a b) ((Deg_eq j).le hf)),
    (Deg_eq j).ge (comp_mem_polynomialSpace (fun g => g⁻¹) invSided ((Deg_eq j).le hf))⟩
  dim := fun _ j => ⟨Deg_fin j, by
    have h1 := Deg_rank (n := n) (sp := sp) j
    have h2 : (j + 1) ^ Fintype.card (EntryConjugateIndex n) ≤ Fintype.card (EntryConjugateIndex n) * (1 + j) ^ Fintype.card (EntryConjugateIndex n) := by
      rw [Nat.add_comm j 1]; exact Nat.le_mul_of_pos_left _ one_le_card_entryConjugateIndex
    exact h1.trans h2⟩

end ArtinGaloisProofs.CompactGroupHaarGrading

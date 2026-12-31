import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.CoordinateMonomials
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW

variable {n : ℕ} {sp : Prop}

def conjugateEntryIndex (x : EntryConjugateIndex n) : EntryConjugateIndex n := (x.1, x.2.1, !x.2.2)

lemma star_entryMonomial (s : Multiset (EntryConjugateIndex n)) : star (entryMonomial s : grp n sp → ℂ) = entryMonomial (s.map conjugateEntryIndex) := by
  funext g
  simp only [entryMonomial, Pi.star_apply, Complex.star_def, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rcases x with ⟨a, b, c⟩
  cases c <;> simp [cf, conjugateEntryIndex]

lemma star_mem_polynomialSpace {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ PS n sp j) : star f ∈ PS n sp j := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [star_entryMonomial]
    exact Submodule.subset_span ⟨_, by simpa using hs, rfl⟩
  | zero => simp
  | add x y _ _ h1 h2 => rw [star_add]; exact add_mem h1 h2
  | smul c x _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

lemma comp_mem (φ : grp n sp → grp n sp) (hφ : ∀ x, (fun g => cf (φ g) x) ∈ PS n sp 1)
    (s : Multiset (EntryConjugateIndex n)) : (fun g => entryMonomial s (φ g)) ∈ PS n sp (Multiset.card s) := by
  induction s using Multiset.induction with
  | empty =>
    convert one_mem_polynomialSpace (n := n) (sp := sp) 0 using 1
    all_goals first | simp | (funext g; simp [entryMonomial])
  | cons x s ih =>
    have := mul_mem_polynomialSpace (hφ x) ih
    rw [Multiset.card_cons, Nat.add_comm (Multiset.card s) 1]
    convert this using 1
    funext g; simp [entryMonomial]

lemma comp_mem_polynomialSpace (φ : grp n sp → grp n sp) (hφ : ∀ x, (fun g => cf (φ g) x) ∈ PS n sp 1) {j : ℕ}
    {f : grp n sp → ℂ} (hf : f ∈ PS n sp j) : (fun g => f (φ g)) ∈ PS n sp j := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact polynomialSpace_monotone hs (comp_mem φ hφ s)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul c x _ h => exact Submodule.smul_mem _ c h

lemma entry_mul (a g b : grp n sp) (x y : Fin (2 * n + 1)) :
    (a * g * b).val.val x y = ∑ k, ∑ l, a.val.val x k * b.val.val l y * g.val.val k l := by
  show (a.val.val * g.val.val * b.val.val) x y = _
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma twoSided (a b : grp n sp) (x : EntryConjugateIndex n) : (fun g => cf (a * g * b) x) ∈ PS n sp 1 := by
  rcases x with ⟨x, y, c⟩
  cases c
  · have : (fun g => cf (a * g * b) (x, y, false)) = ∑ k, ∑ l,
        (a.val.val x k * b.val.val l y) • (fun g : grp n sp => cf g (k, l, false)) := by
      funext g
      simp only [cf, Bool.false_eq_true, if_false, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [entry_mul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (entryCoordinate_mem_polynomialSpace _)
  · have : (fun g => cf (a * g * b) (x, y, true)) = ∑ k, ∑ l,
        (conj (a.val.val x k * b.val.val l y)) • (fun g : grp n sp => cf g (k, l, true)) := by
      funext g
      simp only [cf, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [entry_mul]
      simp only [map_sum, map_mul]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (entryCoordinate_mem_polynomialSpace _)

lemma inv_entry (g : grp n sp) (x y : Fin (2 * n + 1)) : (g⁻¹).val.val x y = conj (g.val.val y x) := by
  show (star g.val.val) x y = _
  rw [Matrix.star_apply]; rfl

lemma invSided (x : EntryConjugateIndex n) : (fun g : grp n sp => cf g⁻¹ x) ∈ PS n sp 1 := by
  rcases x with ⟨x, y, c⟩
  cases c
  · have : (fun g : grp n sp => cf g⁻¹ (x, y, false)) = fun g => cf g (y, x, true) := by
      funext g
      simp only [cf, Bool.false_eq_true, if_false, if_true]
      rw [inv_entry]
    rw [this]; exact entryCoordinate_mem_polynomialSpace _
  · have : (fun g : grp n sp => cf g⁻¹ (x, y, true)) = fun g => cf g (y, x, false) := by
      funext g
      simp only [cf, Bool.false_eq_true, if_false, if_true]
      rw [inv_entry, Complex.conj_conj]
    rw [this]; exact entryCoordinate_mem_polynomialSpace _

lemma continuous_entryCoordinate (x : EntryConjugateIndex n) : Continuous fun g : grp n sp => cf g x := by
  have h1 : Continuous fun g : grp n sp => ((g : OddUnitaryGroup n) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h : Continuous fun g : grp n sp => g.val.val x.1 x.2.1 :=
    (continuous_apply x.2.1).comp ((continuous_apply x.1).comp h1)
  unfold cf
  by_cases hc : x.2.2 = true
  · simp only [hc, if_true]; exact Complex.continuous_conj.comp h
  · simp only [hc]; exact h

lemma continuous_of_mem_polynomialSpace {j : ℕ} {f : grp n sp → ℂ} (hf : f ∈ PS n sp j) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, -, rfl⟩ := hx
    exact continuous_multiset_prod (f := fun x g => cf g x) s fun x _ => continuous_entryCoordinate x
  | zero => exact continuous_const
  | add x y _ _ h1 h2 => exact h1.add h2
  | smul c x _ h => exact h.const_smul c

end ArtinGaloisProofs.CompactGroupHaarGrading

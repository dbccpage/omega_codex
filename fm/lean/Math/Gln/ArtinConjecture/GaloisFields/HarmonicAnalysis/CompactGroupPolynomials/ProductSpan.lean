import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.LocalCoordinate
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.ProductBasisSupBound
set_option autoImplicit false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW ArtinGalois.AW.Places

section ProductSpan₂
variable {V : Type} [Fintype V] {G : V → Type} {d : V → ℕ} (e : ∀ v, Fin (d v) → G v → ℂ)

theorem prod_span (S : ∀ v, Set (Fin (d v))) (H : ∀ v, G v → ℂ) (hH : ∀ v, H v ∈ Submodule.span ℂ (e v '' S v))
    (A : Finset (∀ v, Fin (d v))) (hA : ∀ a : ∀ v, Fin (d v), (∀ v, a v ∈ S v) → a ∈ A) :
    (fun y => ∏ v, H v (y v)) ∈ Submodule.span ℂ (Set.range fun a : A => ProductBasisFunction e a.1) := by
  have h1 := fun v => (Submodule.mem_span_set'.1 (hH v))
  choose m c g hg using h1
  have hb : ∀ v (t : Fin (m v)), ∃ b ∈ S v, e v b = (g v t : G v → ℂ) := fun v t => (g v t).2
  choose b hbS hbe using hb
  have hexp : (fun y => ∏ v, H v (y v)) = ∑ x : (∀ v, Fin (m v)), (∏ v, c v (x v)) • ProductBasisFunction e (fun v => b v (x v)) := by
    funext y
    have : ∀ v, H v (y v) = ∑ t, c v t * e v (b v t) (y v) := fun v => by
      rw [← hg v]; simp [Finset.sum_apply, hbe]
    simp only [this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ProductBasisFunction]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr (by simp) fun x _ => ?_
    rw [Finset.prod_mul_distrib]
  rw [hexp]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨fun v => b v (x v), hA _ fun v => hbS v (x v)⟩, rfl⟩
end ProductSpan₂

variable {n : ℕ}

lemma pow_mem_polynomialSpace {sp : Prop} {m : ℕ} {φ : grp n sp → ℂ} (h : φ ∈ PS n sp m) (k : ℕ) :
    φ ^ k ∈ PS n sp (k * m) := by
  induction k with
  | zero => simpa using one_mem_polynomialSpace (n := n) (sp := sp) 0
  | succ k ih =>
    rw [pow_succ, show (k + 1) * m = k * m + m from Nat.succ_mul k m]
    exact mul_mem_polynomialSpace ih h

lemma prod_mem_polynomialSpace {sp : Prop} {ι : Type} (s : Finset ι) (m : ι → ℕ) (φ : ι → grp n sp → ℂ)
    (h : ∀ i ∈ s, φ i ∈ PS n sp (m i)) : (∏ i ∈ s, φ i) ∈ PS n sp (∑ i ∈ s, m i) := by
  induction s using Finset.induction with
  | empty => simpa using one_mem_polynomialSpace (n := n) (sp := sp) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_polynomialSpace (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma cast_mem_polynomialSpace {B : Base} {a b : B.V} (hab : a = b) {k : ℕ} {φ : grp n (B.split a) → ℂ}
    (h : φ ∈ PS n (B.split a) k) : (fun z : grp n (B.split b) => φ (hab ▸ z)) ∈ PS n (B.split b) k := by
  subst hab; exact h

lemma cast_eval {B : Base} {a b : B.V} (hab : a = b) (g : ∀ v : B.V, grp n (B.split v)) :
    (hab ▸ g b : grp n (B.split a)) = g a := by
  subst hab; rfl

end ArtinGaloisProofs.CompactGroupHaarGrading

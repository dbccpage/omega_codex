import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.LeftIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem ex_d2 : ∃ d2 : Q.y.K, Q.e.f d2 = Q.δv * Q.δv := by
  have : Q.σ (Q.δv * Q.δv) = Q.δv * Q.δv := by rw [map_mul, sig_delta]; ring
  obtain ⟨d, hd⟩ := (Q.fix _).1 this
  exact ⟨d, hd⟩

def d2 : Q.y.K := Classical.choose (ex_d2 Q)
theorem embedding_eq_delta_mul_delta : Q.e.f (d2 Q) = Q.δv * Q.δv := Classical.choose_spec (ex_d2 Q)

theorem re_eq_and_im_eq {z : Q.x.K} {a b : Q.y.K} (h : Q.e.f a + Q.δv * Q.e.f b = z) : re Q z = a ∧ im Q z = b := by
  subst h; exact ⟨re_ab Q a b, im_ab Q a b⟩

theorem re_add (z w : Q.x.K) : re Q (z + w) = re Q z + re Q w :=
  (re_eq_and_im_eq Q (a := re Q z + re Q w) (b := im Q z + im Q w) (by
    rw [map_add, map_add, ← re_im Q z, ← re_im Q w, re_ab, re_ab, im_ab, im_ab]; ring)).1
theorem im_add (z w : Q.x.K) : im Q (z + w) = im Q z + im Q w :=
  (re_eq_and_im_eq Q (a := re Q z + re Q w) (b := im Q z + im Q w) (by
    rw [map_add, map_add, ← re_im Q z, ← re_im Q w, re_ab, re_ab, im_ab, im_ab]; ring)).2
theorem re_mul (z w : Q.x.K) : re Q (z * w) = re Q z * re Q w + d2 Q * (im Q z * im Q w) :=
  (re_eq_and_im_eq Q (a := re Q z * re Q w + d2 Q * (im Q z * im Q w)) (b := re Q z * im Q w + im Q z * re Q w) (by
    simp only [map_add, map_mul, embedding_eq_delta_mul_delta]
    rw [← re_im Q z, ← re_im Q w, re_ab, re_ab, im_ab, im_ab]; ring)).1
theorem im_mul (z w : Q.x.K) : im Q (z * w) = re Q z * im Q w + im Q z * re Q w :=
  (re_eq_and_im_eq Q (a := re Q z * re Q w + d2 Q * (im Q z * im Q w)) (b := re Q z * im Q w + im Q z * re Q w) (by
    simp only [map_add, map_mul, embedding_eq_delta_mul_delta]
    rw [← re_im Q z, ← re_im Q w, re_ab, re_ab, im_ab, im_ab]; ring)).2
theorem re_e (a : Q.y.K) : re Q (Q.e.f a) = a := (re_eq_and_im_eq Q (a := a) (b := 0) (by simp)).1
theorem im_e (a : Q.y.K) : im Q (Q.e.f a) = 0 := (re_eq_and_im_eq Q (a := a) (b := 0) (by simp)).2
theorem re_delta_mul_embedding (b : Q.y.K) : re Q (Q.δv * Q.e.f b) = 0 := (re_eq_and_im_eq Q (a := 0) (b := b) (by simp)).1
theorem im_delta_mul_embedding (b : Q.y.K) : im Q (Q.δv * Q.e.f b) = b := (re_eq_and_im_eq Q (a := 0) (b := b) (by simp)).2
theorem re_zero : re Q 0 = 0 := by simpa using re_e Q 0
theorem im_zero : im Q 0 = 0 := by simpa using im_e Q 0
theorem re_one : re Q 1 = 1 := by simpa using re_e Q 1
theorem im_one : im Q 1 = 0 := by simpa using im_e Q 1
theorem re_neg (z : Q.x.K) : re Q (-z) = -re Q z := by
  have := re_add Q z (-z); rw [add_neg_cancel, re_zero] at this; linear_combination -this
theorem im_neg (z : Q.x.K) : im Q (-z) = -im Q z := by
  have := im_add Q z (-z); rw [add_neg_cancel, im_zero] at this; linear_combination -this
theorem re_sub (z w : Q.x.K) : re Q (z - w) = re Q z - re Q w := by rw [sub_eq_add_neg, re_add, re_neg]; ring
theorem im_sub (z w : Q.x.K) : im Q (z - w) = im Q z - im Q w := by rw [sub_eq_add_neg, im_add, im_neg]; ring
theorem re_sum {ι : Type} (s : Finset ι) (f : ι → Q.x.K) : re Q (∑ i ∈ s, f i) = ∑ i ∈ s, re Q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [re_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, re_add, ih]
theorem im_sum {ι : Type} (s : Finset ι) (f : ι → Q.x.K) : im Q (∑ i ∈ s, f i) = ∑ i ∈ s, im Q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [im_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, im_add, ih]
theorem re_embedding_mul (a : Q.y.K) (z : Q.x.K) : re Q (Q.e.f a * z) = a * re Q z := by
  rw [re_mul, re_e, im_e]; ring
theorem im_embedding_mul (a : Q.y.K) (z : Q.x.K) : im Q (Q.e.f a * z) = a * im Q z := by
  rw [im_mul, re_e, im_e]; ring
theorem re_delta_mul (z : Q.x.K) : re Q (Q.δv * z) = d2 Q * im Q z := by
  have h : Q.δv = Q.e.f 0 + Q.δv * Q.e.f 1 := by simp
  rw [re_mul, h, re_ab, im_ab]; ring
theorem im_delta_mul (z : Q.x.K) : im Q (Q.δv * z) = re Q z := by
  have h : Q.δv = Q.e.f 0 + Q.δv * Q.e.f 1 := by simp
  rw [im_mul, h, re_ab, im_ab]; ring
theorem sub_re (z : Q.x.K) : z - Q.e.f (re Q z) = Q.δv * Q.e.f (im Q z) := by
  nth_rewrite 1 [← re_im Q z]; ring

end ArtinGaloisProofs.QuadraticExtensionCoordinates

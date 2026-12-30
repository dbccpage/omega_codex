import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial
open CategoryTheory Polynomial HomologicalComplex
open MonoidAlgebra (single)
variable {P B : Type*} [Monoid P] {U R k : Type} [CommRing U] [CommRing R] [Field k] [Ring B] [Algebra R B]

def Eig (v : P → R) (g : P) : Prop := ∀ T, v (g * T) = v g * v T ∧ v (T * g) = v g * v T
def Like (v : P → R) (z f : P) (s : R) : Prop := ∀ T, v (z * T) = s * v (f * T) ∧ v (T * z) = s * v (T * f)

theorem Like.val {v : P → R} {z f s} (h : Like v z f s) : v z = s * v f := by simpa using (h 1).1
theorem Like.eig {v : P → R} {z f s} (h : Like v z f s) (u : IsUnit s) : Eig v z ↔ Eig v f :=
  forall_congr' fun T => by rw [(h T).1, (h T).2, h.val, mul_assoc, u.mul_right_inj, u.mul_right_inj]

theorem eig_single {v : P → R} {f} : Eig (ev v) (MonoidAlgebra.single f 1) ↔ Eig v f := by
  refine ⟨fun h T => by simpa using h (.single T 1), fun h F => ?_⟩
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [mul_add, add_mul, map_add, a, b, and_self]
  | single T a => simp [h T, mul_left_comm]

theorem like_sum {ι : Type*} {s : Finset ι} {v : P → R} {f} {z : ι → P} {t : ι → U} {y : U →+* R} (c : ι → U) (h : ∀ i ∈ s, Like v (z i) f (y (t i))) :
    Like (ev v) (mp y (∑ i ∈ s, .single (z i) (c i))) (.single f 1) (y (∑ i ∈ s, c i * t i)) := fun F => by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [mul_add, add_mul, map_add, a, b, and_self]
  | single T a =>
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    constructor <;> refine Finset.sum_congr rfl fun i m => ?_ <;> simp [h i m T] <;> ring

section
variable {v : B →ₗ[R] R} {z : B}
theorem Eig.aeval (h : Eig v z) (o : v 1 = 1) (Q : R[X]) : Eig v (aeval z Q) := by
  suffices k : Like v (Polynomial.aeval z Q) 1 (Q.eval (v z)) from fun T => by simpa [k.val, o] using k T
  induction Q using Polynomial.induction_on with
  | C a => simp [Like, Algebra.algebraMap_eq_smul_one]
  | add _ _ a b => intro T; simp only [mul_add, add_mul, map_add, eval_add, a T, b T, and_self]
  | monomial n a i =>
    intro T
    rw [pow_succ, ← mul_assoc]
    generalize C a * Polynomial.X ^ n = Q at i
    rw [aeval_mul, aeval_X, mul_assoc, ← mul_assoc T, (i _).1, (h _).2, (i _).2, one_mul, (h _).1]
    simp [mul_assoc, mul_left_comm]

theorem Eig.form (h : Eig v z) (u : IsUnit (v z)) (T) : form v z T = v T := by
  rw [ThinPolynomials.form, (h _).2, (h _).1, (h _).1, ← mul_assoc, mul_comm _ (v T), Ring.mul_inverse_cancel_right _ _ (u.mul u)]

theorem eig_of_proj (o : v 1 = 1) {Q : R[X]} (h : ∀ F F', v (F * aeval z Q * F') = v F * v F') : Eig v z := fun T => by
  have c : Commute (aeval z Q) z := by simpa using (Commute.all Q X).map (aeval z)
  constructor
  · simpa [← mul_assoc, c.eq, h, o] using (h 1 (z * T)).symm
  · rw [mul_comm (v z), ← h]; simpa [mul_assoc, c.eq, o] using (h (T * z) 1).symm
end

theorem exists_isRankOneElement_aeval {v : P → R} (o : ev v 1 = 1) {y : U →+* R} (fr : ∀ t, ∃ a c, IsUnit (y c) ∧ y c * t = y a) {z} {Q : R[X]}
    (h : ∀ F F', ev v (F * aeval (mp y z) Q * F') = ev v F * ev v F') : ∃ Q : U[X], IsRankOneElement (ev v) (mp y (aeval z Q)) := by
  obtain ⟨Q', c, u, e⟩ : ∃ (Q' : U[X]) (c : U), IsUnit (y c) ∧ Q'.map y = y c • Q := by
    clear h
    induction Q using Polynomial.induction_on' with
    | add _ _ i j =>
      obtain ⟨⟨a, c, u, e⟩, a', c', u', e'⟩ := And.intro i j
      exact ⟨c' • a + c • a', c * c', by simp [u, u'], by simp [e, e', smul_smul, mul_comm]⟩
    | monomial n t =>
      obtain ⟨a, c, u, e⟩ := fr t
      exact ⟨monomial n a, c, u, by simp [smul_monomial, e]⟩
  refine ⟨Q', ?_⟩
  rw [mp_aeval, e, map_smul]
  generalize aeval (mp y z) Q = E at h
  generalize ev v = v at h o
  have a := h 1 1; have b := h 1; have d := (h · 1)
  simp only [one_mul, mul_one, o] at a b d
  exact ⟨by simpa [a], fun F F' => by simp only [mul_smul_comm, smul_mul_assoc, map_smul, h, a, b, d, smul_eq_mul]; ring⟩

theorem exists_common {ι : Type*} {y : U →+* k} (fr : ∀ t, ∃ a c, y c ≠ 0 ∧ y c * t = y a) (s : Finset ι) (e : ι → k) :
    ∃ (d : U) (c : ι → U), y d ≠ 0 ∧ ∀ i ∈ s, y (c i) = y d * e i := by
  classical
  choose a c n h using fun i => fr (e i)
  refine ⟨∏ i ∈ s, c i, fun i => (∏ j ∈ s.erase i, c j) * a i, by simp [Finset.prod_eq_zero_iff, n], fun i m => ?_⟩
  rw [← Finset.prod_erase_mul s c m, map_mul, map_mul, mul_assoc, h]

theorem exists_inv {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) : ∃ g : N →ₗ[k] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨g, h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  exact ⟨g, fun x => congr(($h ⟨f x, x, rfl⟩).1)⟩

open _root_.ArtinAllFields.OperatorCalculus.OperatorSummand
open ArtinAllFields.OperatorCalculus (RankAt)
variable {Y Y₁ Y₃ : ArtinAllFields.OperatorCalculus.Cx k} {j : ℤ}

theorem rank_of {w : Y ⟶ Y} {r} (t : Fin r → Y.homology j) (h : ∀ x, ∃ c : Fin r → k, H w j x = ∑ l, c l • t l) : RankAt (.id k) w j r := by
  choose v m using fun l => exists_cls (t l)
  obtain ⟨g, hg⟩ := exists_inv ((Y.d (j - 1) j).hom.coprod (Fintype.linearCombination k v))
  obtain ⟨s, hs⟩ := exists_inv (Y.d j (j + 1)).hom
  obtain ⟨G, hG⟩ : ∃ G : Y.X j →ₗ[k] _, ∀ x, G x = g ((w.f j).hom (x - s ((Y.d j (j + 1)).hom x))) :=
    ⟨g ∘ₗ (w.f j).hom ∘ₗ (.id - s ∘ₗ (Y.d j (j + 1)).hom), fun _ => rfl⟩
  refine ParallelLoci.RegularCompressions.rank_iff.2 ⟨fun l => LinearMap.proj l ∘ₗ LinearMap.snd k _ _ ∘ₗ G, v, ParallelLoci.RegularCompressions.mem_triv.2 ⟨LinearMap.fst k _ _ ∘ₗ G, (w.f j).hom ∘ₗ s, LinearMap.ext fun x => ?_⟩⟩
  obtain ⟨a, cl⟩ := cls_of_d (Z := Y) (y := x - s ((Y.d j (j + 1)).hom x)) (by rw [map_sub, hs, sub_self])
  obtain ⟨c, e⟩ := h a
  have z := (cl.map w).sub (Cls.sum fun l => (m l).smul (c l))
  rw [e, sub_self] at z
  obtain ⟨b, e⟩ := z.exists_d (sub_add_cancel j 1)
  have := hg (b, c)
  simp only [LinearMap.coprod_apply, Fintype.linearCombination_apply, e, sub_add_cancel, ← hG] at this
  rw [map_sub, eq_sub_iff_add_eq] at this
  rw [LinearMap.sub_apply, show deg j w x = _ from this.symm]
  simp; abel

theorem rank_tri {Ω : Type*} [Ring Ω] {P : Subring Ω} {a : Ω → (Y₁ ⟶ Y₁)} {b : Ω → (Y ⟶ Y)} {d : Ω → (Y₃ ⟶ Y₃)} (t : RankInduction₂.InductionComplexes.Tri a b d)
    (mul : ∀ T U, b (T * U) = b U ≫ b T) {f : P} (z : ∀ i, homologyMap (d f.1) i = 0) {e : Ω →₀ R} {φ : R →+* k} {v : RankInduction₂.Vec Y₁ j}
    (pr : v.IsProj (Finsupp.linearCombination k a (e.mapRange φ φ.map_zero))) {ι : Ω → P} (hι : ∀ T ∈ e.support, (ι T).1 = T) {y : U →+* k} {c : Ω → U} {r}
    (hc : ∀ T ∈ e.support, y (c T) = r * φ (e T)) {w} (hw : w = (∑ T ∈ e.support, MonoidAlgebra.single (ι T * f) (c T)).coeff.sum fun T a => y a • b T.1) :
    RankAt (.id k) w j 1 ∧ ∀ i, j < i → RankAt (.id k) w i 0 := by
  obtain rfl : w = r • (b f.1 ≫ ∑ T ∈ e.support, φ (e T) • b T) := by
    rw [hw, MonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul]), Preadditive.comp_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun T m => by simp [hc T m, hι T m, mul, smul_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum] at pr
  obtain ⟨g, -, li⟩ := ParallelLoci.RegularCompressions.tri_lift t z e.support fun T => φ (e T)
  obtain ⟨h, cl⟩ := cls_of_d v.cyc
  refine ⟨rank_of (fun _ => H g j h) fun x => ?_, fun i l => rank_of 0 fun x => ⟨0, ?_⟩⟩ <;> obtain ⟨x', eq⟩ := li _ x
  · obtain ⟨s, m⟩ := exists_cls x'
    exact ⟨fun _ => r * v.ℓ s, by rw [H_smul, H_comp, eq, ParallelLoci.RegularCompressions.proj_H pr cl m]; simp [smul_smul]⟩
  · rw [H_smul, H_comp, eq]; simp [H, ArtinAllFields.OperatorCalculus.Mod.homologyMap_null (pr.above i l)]

end ArtinAllFields.EF.Rat.ThinPolynomials.SelectingPolynomial

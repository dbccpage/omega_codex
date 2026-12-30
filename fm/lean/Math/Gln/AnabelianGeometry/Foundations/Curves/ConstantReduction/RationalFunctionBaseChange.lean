import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField03
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace BasisBaseChange
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
  (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (t : F')
include hc
theorem aeval_map (r : k[X]) : aeval (algebraMap F' L t) (r.map (algebraMap k K)) = algebraMap F' L (aeval t r) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a => simp [hc]
theorem mem_img {c : F'} (h : c ∈ k⟮t⟯) : algebraMap F' L c ∈ K⟮algebraMap F' L t⟯ := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k c).1 h
  rw [map_div₀, ← aeval_map hc, ← aeval_map hc]
  exact (mem_adjoin_simple_iff K _).2 ⟨_, _, rfl⟩
def iota : k⟮t⟯ →+* K⟮algebraMap F' L t⟯ :=
  ((algebraMap F' L).comp (k⟮t⟯).val.toRingHom).codRestrict (K⟮algebraMap F' L t⟯).toSubalgebra.toSubring
    (fun c => mem_img hc t c.2)
theorem iota_val (c : k⟮t⟯) : ((iota hc t c : K⟮algebraMap F' L t⟯) : L) = algebraMap F' L c := rfl
end BasisBaseChange

namespace BasisBaseChange
variable {k F' : Type} [Field k] [Field F'] [Algebra k F']
theorem linearIndependent_pow_mul_basis {ι : Type} [Fintype ι] (t : F') (ht : Transcendental k t) (b : Module.Basis ι k⟮t⟯ F') (N : ℕ) :
    LinearIndependent k (fun p : ι × Fin N => t ^ (p.2 : ℕ) * b p.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hm : ∀ i, (∑ j : Fin N, g (i, j) • t ^ (j : ℕ)) ∈ k⟮t⟯ := fun i =>
    sum_mem fun j _ => smul_mem _ (pow_mem (mem_adjoin_simple_self k t) _)
  have hsum : ∑ i, (⟨_, hm i⟩ : k⟮t⟯) • b i = 0 := by
    rw [← hg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    change (∑ j : Fin N, g (i, j) • t ^ (j : ℕ)) * b i = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _
  have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent _ hsum p.1
  have h2 : (∑ j : Fin N, g (p.1, j) • t ^ (j : ℕ)) = 0 := congrArg Subtype.val h1
  exact Fintype.linearIndependent_iff.1 (PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_pow_of_transcendental₁₄ t ht N) (fun j => g (p.1, j)) h2 p.2
end BasisBaseChange

namespace BasisBaseChange
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem rep {u : L} (hu : Transcendental K u) {x : L} (hx : x ∈ K⟮u⟯) : ∃ r s : K[X], s ≠ 0 ∧ x * aeval u s = aeval u r := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  by_cases hs : s = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hs]⟩
  · have : aeval u s ≠ 0 := fun h => hu ⟨s, hs, h⟩
    exact ⟨r, s, hs, div_mul_cancel₀ _ this⟩
theorem linearIndependent_algebraMap_basis₂ (hE : PadicSections.V.IsConstantFieldExtension k F' K L) {ι : Type} [Fintype ι] (t : F') (ht : Transcendental k t)
    (b : Module.Basis ι k⟮t⟯ F') : LinearIndependent K⟮algebraMap F' L t⟯ (fun i => algebraMap F' L (b i)) := by
  set u := algebraMap F' L t
  have hu : Transcendental K u := PadicSections.G.ConstantExtensionFunctionField₂.trans_map hE t ht
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  choose r s hs hrs using fun i => rep hu (g i).2
  set P := ∏ j, s j
  set R : ι → K[X] := fun i => r i * ∏ j ∈ Finset.univ.erase i, s j
  have hP : aeval u P ≠ 0 := fun h => hu ⟨P, Finset.prod_ne_zero_iff.2 fun j _ => hs j, h⟩
  have hR : ∀ i, (g i : L) * aeval u P = aeval u (R i) := by
    intro i
    simp only [P, R, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), map_mul, ← mul_assoc, hrs i]
  have hsum : ∑ i, aeval u (R i) * algebraMap F' L (b i) = 0 := by
    have := congrArg (· * aeval u P) hg
    simp only [zero_mul, Finset.sum_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hR, Algebra.smul_def]; simp only [IntermediateField.algebraMap_apply]; ring
  set N := (Finset.univ.sup fun i => (R i).natDegree) + 1
  have hN : ∀ i, (R i).natDegree < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (R i).natDegree) (Finset.mem_univ i))
  have hli := PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_constantFieldExtension hE _ (linearIndependent_pow_mul_basis t ht b N)
  have h2 : ∑ p : ι × Fin N, (R p.1).coeff p.2 • algebraMap F' L (t ^ (p.2 : ℕ) * b p.1) = 0 := by
    rw [← hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_eq_sum_range' (hN i), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, Algebra.smul_def]; ring
  have h3 := Fintype.linearIndependent_iff.1 hli _ h2
  have hR0 : R i0 = 0 := by
    ext j
    by_cases hj : j < N
    · exact h3 (i0, ⟨j, hj⟩)
    · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN i0) (not_lt.1 hj))
  have h4 := hR i0
  rw [hR0, map_zero] at h4
  exact Subtype.ext (by simpa [hP] using h4)
end BasisBaseChange

namespace BasisBaseChange
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
  (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (t : F')
include hc
theorem aeval_iota (p : (k⟮t⟯)[X]) (z : F') : aeval (algebraMap F' L z) (p.map (iota hc t)) = algebraMap F' L (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow]
    rfl
theorem alg_up {z : F'} (hz : IsAlgebraic k⟮t⟯ z) : IsAlgebraic K⟮algebraMap F' L t⟯ (algebraMap F' L z) := by
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p.map (iota hc t), (Polynomial.map_ne_zero_iff (iota hc t).injective).2 hp, ?_⟩
  rw [aeval_iota, hpz, map_zero]
theorem span_up (hE : PadicSections.V.IsConstantFieldExtension k F' K L) {ι : Type} [Fintype ι] (b : Module.Basis ι k⟮t⟯ F')
    [FiniteDimensional k⟮t⟯ F'] : ⊤ ≤ Submodule.span K⟮algebraMap F' L t⟯ (Set.range fun i => algebraMap F' L (b i)) := by
  set Sp := Submodule.span K⟮algebraMap F' L t⟯ (Set.range fun i => algebraMap F' L (b i))
  have himg : ∀ z : F', algebraMap F' L z ∈ Sp := by
    intro z
    rw [← b.sum_repr z, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : algebraMap F' L (b.repr z i • b i) = (iota hc t (b.repr z i)) • algebraMap F' L (b i) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmul : ∀ x ∈ Sp, ∀ y ∈ Sp, x * y ∈ Sp := by
    intro x hx y hy
    have h1 : x * y ∈ Sp * Sp := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h1
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    show algebraMap F' L (b i) * algebraMap F' L (b j) ∈ Sp
    rw [← map_mul]; exact himg _
  have hA : ∀ x ∈ Algebra.adjoin K⟮algebraMap F' L t⟯ (Set.range (algebraMap F' L)), x ∈ Sp := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨z, rfl⟩ := hx; exact himg z
    | algebraMap c =>
      have e : algebraMap _ L c = c • algebraMap F' L 1 := by rw [map_one, Algebra.smul_def, mul_one]
      rw [e]; exact Submodule.smul_mem _ _ (himg 1)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy => exact hmul x hx y hy
  have halg : ∀ x ∈ Set.range (algebraMap F' L), IsAlgebraic K⟮algebraMap F' L t⟯ x := by
    rintro _ ⟨z, rfl⟩; exact alg_up hc t (Algebra.IsAlgebraic.isAlgebraic z)
  have hEt : IntermediateField.adjoin K⟮algebraMap F' L t⟯ (Set.range (algebraMap F' L)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin K (Set.range (algebraMap F' L)) ≤
        (IntermediateField.adjoin K⟮algebraMap F' L t⟯ (Set.range (algebraMap F' L))).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin K⟮algebraMap F' L t⟯ _ hy
    have hx := hle (hE.1 ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin K (Set.range (algebraMap F' L)))
    exact (IntermediateField.mem_restrictScalars _).1 hx
  intro x _
  apply hA
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, hEt]
  exact Algebra.mem_top
end BasisBaseChange

namespace BasisBaseChange
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
  (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (hE : PadicSections.V.IsConstantFieldExtension k F' K L)
  (t : F') (ht : Transcendental k t) {ι : Type} [Fintype ι] (b : Module.Basis ι k⟮t⟯ F') [FiniteDimensional k⟮t⟯ F']
def bup : Module.Basis ι K⟮algebraMap F' L t⟯ L := Module.Basis.mk (linearIndependent_algebraMap_basis₂ hE t ht b) (span_up hc t hE b)
theorem basisBaseChange_apply (i : ι) : bup hc hE t ht b i = algebraMap F' L (b i) := Module.Basis.mk_apply _ _ _
theorem img_eq (z : F') : algebraMap F' L z = ∑ i, iota hc t (b.repr z i) • bup hc hE t ht b i := by
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basisBaseChange_apply, Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
theorem repr_up (z : F') (i : ι) : (bup hc hE t ht b).repr (algebraMap F' L z) i = iota hc t (b.repr z i) := by
  rw [img_eq hc hE t ht b z, Module.Basis.repr_sum_self]
theorem leftMulMatrix_bup_algebraMap (g : F') : Algebra.leftMulMatrix (bup hc hE t ht b) (algebraMap F' L g) = (Algebra.leftMulMatrix b g).map (iota hc t) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, basisBaseChange_apply, ← map_mul, repr_up]
end BasisBaseChange
end PadicSections.G.LocalCurveModels

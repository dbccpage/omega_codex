import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Relations
open Matrix

def hull (S : Set ℂ) : Subfield ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ S) ℂ).toSubfield

variable {S T : Set ℂ} {c : ℂ} {K K' : Subfield ℂ}

theorem mem_hull : c ∈ hull S ↔ c ∈ algebraicOver S := mem_algebraicClosure_iff

theorem subset_hull (h : c ∈ S) : c ∈ hull S :=
  mem_hull.2 (isAlgebraic_algebraMap
    (⟨c, IntermediateField.subset_adjoin ℚ S h⟩ : IntermediateField.adjoin ℚ S))

theorem mem_hull_of_isAlgebraic {B : Type} [CommRing B] [Algebra B ℂ] [FaithfulSMul B ℂ]
    (hc : IsAlgebraic B c) (h : ∀ b, algebraMap B ℂ b ∈ hull S) : c ∈ hull S := by
  let L := algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  have : IsAlgebraic L c := hc.ringHom_of_comp_eq ((algebraMap B ℂ).codRestrict L h) (RingHom.id ℂ)
    (fun _ _ e => FaithfulSMul.algebraMap_injective B ℂ (congrArg Subtype.val e)) rfl
  exact mem_hull.2 (this.restrictScalars _)

theorem hull_mono (h : S ⊆ T) : hull S ≤ hull T := fun _ hc =>
  mem_hull_of_isAlgebraic (mem_hull.1 hc) fun b => mem_hull.2 (isAlgebraic_algebraMap
    (IntermediateField.inclusion (IntermediateField.adjoin.mono ℚ S T h) b))

theorem exists_card_lt {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ¬AlgebraicIndependent (hull S) x) :
    ∃ T : Finset ℂ, T.card < Fintype.card ι ∧ ∀ i, x i ∈ hull (S ∪ T) := by
  classical
  obtain ⟨t, i, hi, alg⟩ : ∃ t : Set ι, ∃ i ∉ t, IsAlgebraic (Algebra.adjoin (hull S) (x '' t)) (x i) := by
    contrapose! h
    exact algebraicIndependent_of_finite_type' (RingHom.injective _) fun t _ _ => h t
  have other {j} (hj : j ≠ i) : x j ∈ hull (S ∪ (Finset.univ.erase i).image x) :=
    subset_hull (.inr (Finset.mem_image_of_mem x (by simpa)))
  refine ⟨(Finset.univ.erase i).image x,
    Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ i)), fun j => ?_⟩
  obtain hj | rfl := ne_or_eq j i
  · exact other hj
  refine mem_hull_of_isAlgebraic alg fun b => Algebra.adjoin_induction (p := fun z _ => z ∈ hull _) ?_
    (fun z => hull_mono Set.subset_union_left z.2) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) b.2
  rintro _ ⟨i, h, rfl⟩
  exact other (ne_of_mem_of_not_mem h hi)

open MvPolynomial in
theorem exists_card_add_two_le {ι : Type} [Fintype ι] {Q : MvPolynomial ι (hull S)} (hQ : Q ≠ 0)
    (cone : ∀ (z : ℂ) (y : ι → ℂ), aeval y Q = 0 → aeval (z • y) Q = 0) {x : ι → ℂ} (hx : x ≠ 0)
    (zero : aeval x Q = 0) :
    ∃ T : Finset ℂ, T.card + 2 ≤ Fintype.card ι ∧ ∃ z ≠ 0, ∀ i, z * x i ∈ hull (S ∪ T) := by
  classical
  obtain ⟨i, hi : x i ≠ 0⟩ := Function.ne_iff.1 hx
  let affine : MvPolynomial {j // j ≠ i} (hull S) :=
    bind₁ (fun j => if h : j = i then 1 else X ⟨j, h⟩) Q
  have value {y : ι → ℂ} (hy : y i ≠ 0) :
      aeval (fun j : {j // j ≠ i} => (y i)⁻¹ * y j) affine = aeval ((y i)⁻¹ • y) Q := by
    rw [aeval_bind₁]
    refine congrArg (fun y : ι → ℂ => aeval y Q) (_root_.funext fun j => ?_)
    by_cases h : j = i <;> simp [h, hy]
  obtain ⟨T, card, hT⟩ := exists_card_lt (S := S) (x := fun j : {j // j ≠ i} => (x i)⁻¹ * x j) fun h => by
    have vanishes : affine = 0 := h.eq_zero_of_aeval_eq_zero _ ((value hi).trans (cone _ _ zero))
    refine mul_ne_zero (X_ne_zero i) hQ (MvPolynomial.map_injective _ (algebraMap _ ℂ).injective
      (MvPolynomial.funext fun y => ?_))
    rw [eval_map, ← aeval_def, map_mul, aeval_X, map_zero, map_zero, mul_eq_zero]
    by_cases hy : y i = 0
    · exact .inl hy
    · right
      rw [← smul_inv_smul₀ hy y]
      exact cone (y i) ((y i)⁻¹ • y) (by rw [← value hy, vanishes, map_zero])
  refine ⟨T, ?_, (x i)⁻¹, inv_ne_zero hi, fun j => ?_⟩
  · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at card
    omega
  · by_cases h : j = i
    · simp [h, hi]
    · exact hT ⟨j, h⟩

variable {m n o : Type} {A : Matrix m n ℂ} {B : Matrix n o ℂ}

def IsOver (K : Subfield ℂ) (A : Matrix m n ℂ) : Prop := ∀ a b, A a b ∈ K

def IsProjOver (K : Subfield ℂ) (A : Matrix m n ℂ) : Prop := ∃ z : ℂ, z ≠ 0 ∧ IsOver K (z • A)

theorem isOver_map (A : Matrix m n K) : IsOver K (A.map (algebraMap K ℂ)) := fun a b => (A a b).2

theorem isOver_one [DecidableEq n] : IsOver K (1 : Matrix n n ℂ) := by
  simpa using isOver_map (1 : Matrix n n K)

namespace IsOver

theorem exists_map (h : IsOver K A) : ∃ A' : Matrix m n K, A'.map (algebraMap K ℂ) = A :=
  ⟨of fun a b => ⟨A a b, h a b⟩, rfl⟩

theorem mono (h : IsOver K A) (le : K ≤ K') : IsOver K' A := fun a b => le (h a b)

theorem mul [Fintype n] (hA : IsOver K A) (hB : IsOver K B) : IsOver K (A * B) :=
  fun a b => sum_mem fun c _ => mul_mem (hA a c) (hB c b)

theorem inv [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : IsOver K A) : IsOver K A⁻¹ := by
  obtain ⟨A, rfl⟩ := h.exists_map
  rw [inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate,
    Ring.inverse_eq_inv]
  exact fun a b => K.mul_mem (inv_mem A.det.2) (A.adjugate a b).2

theorem isProjOver (h : IsOver K A) : IsProjOver K A := ⟨1, one_ne_zero, by simpa⟩

theorem linear {r : ℕ} {X : Mat r ℂ} (h : IsOver K X) {u : Mat r ℂ ≃ₗ[ℂ] Mat r ℂ}
    (hu : ∀ a b, IsOver K (u (single a b 1))) : IsOver K (u X) := by
  have : X = ∑ a, ∑ b, X a b • single a b 1 := by simpa using matrix_eq_sum_single X
  intro x y
  rw [this]
  simp only [map_sum, map_smul, Matrix.sum_apply]
  exact sum_mem fun a _ => sum_mem fun b _ => K.mul_mem (h a b) (hu a b x y)

end IsOver

theorem IsProjOver.mono (h : IsProjOver K A) (le : K ≤ K') : IsProjOver K' A :=
  h.imp fun _ h => ⟨h.1, h.2.mono le⟩

theorem IsProjOver.mul [Fintype n] (hA : IsProjOver K A) (hB : IsProjOver K B) :
    IsProjOver K (A * B) := by
  obtain ⟨z, hz, hA⟩ := hA
  obtain ⟨w, hw, hB⟩ := hB
  exact ⟨w * z, mul_ne_zero hw hz, by simpa [smul_smul] using hA.mul hB⟩

theorem exists_isOver {ι : Type} {r : ℕ} (s : Finset ι) (A : ι → Mat r ℂ) :
    ∃ T : Finset ℂ, T.card ≤ s.card * r ^ 2 ∧ ∀ i ∈ s, IsOver (hull T) (A i) := by
  classical
  exact ⟨(s ×ˢ .univ).image fun x : ι × Fin r × Fin r => A x.1 x.2.1 x.2.2,
    Finset.card_image_le.trans (by simp [sq]),
    fun i hi a b => subset_hull (Finset.mem_image.2 ⟨(i, a, b), by simpa, rfl⟩)⟩

theorem exists_isProjOver {r : ℕ} (A : Mat r ℂ) :
    ∃ T : Finset ℂ, T.card ≤ r ^ 2 - 1 ∧ IsProjOver (hull T) A := by
  classical
  by_cases! h : ∀ a b, A a b = 0
  · exact ⟨∅, by simp, IsOver.isProjOver fun a b => by simp [h]⟩
  obtain ⟨a, b, h⟩ := h
  refine ⟨(Finset.univ.erase (a, b)).image fun x => (A a b)⁻¹ * A x.1 x.2,
    Finset.card_image_le.trans (by simp [sq]), _, inv_ne_zero h, fun x y => ?_⟩
  by_cases e : (x, y) = (a, b)
  · cases e
    simp [h]
  · exact subset_hull (Finset.mem_image.2 ⟨(x, y), Finset.mem_erase.2 ⟨e, Finset.mem_univ _⟩, rfl⟩)

end MainClauses.AnabelianReciprocity.ProP.Count.Relations

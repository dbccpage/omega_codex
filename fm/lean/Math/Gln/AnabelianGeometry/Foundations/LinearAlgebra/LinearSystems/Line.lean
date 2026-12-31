import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField

open Classical

namespace PadicSections.G.LocalCurveModels.Q

theorem sum_mul_smul_sub_smul₂ {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I]
    (e : I → Rg) (c d : L) (y z : I → L) :
    ∑ i, φ (e i) * ((c • z - d • y) i) = c * (∑ i, φ (e i) * z i) - d * (∑ i, φ (e i) * y i) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem smul_mem_systemKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I]
    {E : Set (I → Rg)} {y : I → L} (hy : y ∈ SystemKernel₂ φ E) (a : L) : a • y ∈ SystemKernel₂ φ E := by
  intro e he
  have h := hy e he
  calc ∑ i, φ (e i) * (a • y) i = a * ∑ i, φ (e i) * y i := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = 0 := by rw [h, mul_zero]

theorem zero_mem_systemKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I]
    (E : Set (I → Rg)) : (0 : I → L) ∈ SystemKernel₂ φ E := by
  intro e _; simp

theorem exists_smul_eq_of_mem_systemKernel {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {I : Type} [Fintype I]
    {E : Set (I → Rg)} {lf : I → Rg} (h1 : SystemKernel₂ φ (insert lf E) = {0})
    {y : I → L} (hy : y ∈ SystemKernel₂ φ E) (hyne : y ≠ 0) {z : I → L} (hz : z ∈ SystemKernel₂ φ E) :
    ∃ a : L, z = a • y := by
  set fy := ∑ i, φ (lf i) * y i with hfy
  set fz := ∑ i, φ (lf i) * z i with hfz
  have hfy0 : fy ≠ 0 := by
    intro h0
    have : y ∈ SystemKernel₂ φ (insert lf E) := by
      intro e he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact h0
      · exact hy e he
    rw [h1] at this
    exact hyne this
  have hw : fy • z - fz • y ∈ SystemKernel₂ φ (insert lf E) := by
    intro e he
    rw [sum_mul_smul_sub_smul₂]
    rcases Set.mem_insert_iff.mp he with rfl | he
    · rw [← hfy, ← hfz]; ring
    · rw [hy e he, hz e he]; ring
  rw [h1] at hw
  have hw' : fy • z = fz • y := sub_eq_zero.mp hw
  refine ⟨fz / fy, ?_⟩
  funext i
  have := congrFun hw' i
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  field_simp
  linear_combination this

theorem SyP_4L_holds : MaximalOrderKernelLine := by
  intro R1 _ _ IN _ E1 hstep hne0 hfin
  obtain ⟨y0, hy0, hyp525⟩ := hne0
  have ho0 : SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 (Nat.find hfin)) = {0} := Nat.find_spec hfin
  have hfindNeZero₂ : Nat.find hfin ≠ 0 := by
    intro h
    rw [h] at ho0
    rw [ho0] at hy0
    exact hyp525 hy0
  obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hfindNeZero₂
  have hk1 : SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 (o + 1)) = {0} := by
    have h := ho0
    rw [ho] at h
    exact h
  have hk0 : SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 o) ≠ {0} := Nat.find_min hfin (by omega)
  obtain ⟨y, hy, hyne⟩ : ∃ y ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 o), y ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hk0
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · exact hc v
    · rintro rfl; exact zero_mem_systemKernel _ _
  obtain ⟨lf, hlf⟩ := hstep o
  have hk1' := hk1
  rw [hlf] at hk1'
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R1) Finset.univ y
  choose s₁ hs₁ using fun i => RingHom.mem_rangeS.mp (hb i (Finset.mem_univ i))
  have hbne : algebraMap R1 (FractionRing R1) (b : R1) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hv : (fun i => algebraMap R1 (FractionRing R1) (s₁ i)) = algebraMap R1 (FractionRing R1) (b : R1) • y := by
    funext i
    rw [hs₁ i, Algebra.smul_def]
    rfl
  have hvK : (fun i => algebraMap R1 (FractionRing R1) (s₁ i)) ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) (E1 o) := by
    rw [hv]; exact smul_mem_systemKernel _ hy _
  have hvne : (fun i => algebraMap R1 (FractionRing R1) (s₁ i)) ≠ 0 := by
    rw [hv]; exact smul_ne_zero hbne hyne
  refine ⟨o, s₁, ?_, ?_, hk1⟩
  · rintro rfl
    apply hvne
    funext i; simp
  · ext z
    constructor
    · intro hz
      exact exists_smul_eq_of_mem_systemKernel _ hk1' hvK hvne hz
    · rintro ⟨a, rfl⟩
      exact smul_mem_systemKernel _ hvK a

end PadicSections.G.LocalCurveModels.Q

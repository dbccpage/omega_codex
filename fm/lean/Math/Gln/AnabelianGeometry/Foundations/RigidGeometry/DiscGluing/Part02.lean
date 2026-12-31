import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

theorem exists_ne_zero_mem_ker_fractionRing {Ph : Type} [Field Ph] {R1 : Type} [CommRing R1] [IsDomain R1] (ι : R1 →+* Ph)
    (hι : Function.Injective ι) {IN : Type} [Fintype IN] (E : Set (IN → R1)) (w : IN → Ph)
    (hw : w ∈ SystemKernel₂ ι E) (h0 : w ≠ 0) :
    ∃ y ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) E, y ≠ 0 := by
  let g : FractionRing R1 →+* Ph := IsFractionRing.lift hι
  letI : Algebra (FractionRing R1) Ph := g.toAlgebra
  have hg : ∀ r : R1, algebraMap (FractionRing R1) Ph (algebraMap R1 (FractionRing R1) r) = ι r :=
    fun r => IsFractionRing.lift_algebraMap hι r
  obtain ⟨i0, hi0⟩ : ∃ i0, w i0 ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (funext h)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (FractionRing R1) hi0
  refine ⟨fun i => φ (w i), ?_, fun h => hφ (congrFun h i0)⟩
  simp only [SystemKernel₂, Set.mem_setOf_eq] at hw ⊢
  intro e he
  have h2 : φ (∑ i, ι (e i) * w i) = 0 := by rw [hw e he, map_zero]
  rw [map_sum] at h2
  have h3 : ∀ i, φ (ι (e i) * w i) = algebraMap R1 (FractionRing R1) (e i) * φ (w i) := by
    intro i; rw [← hg, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => h3 i)] at h2
  exact h2

theorem SyA_B2_holds : NonzeroKernelOverFractionField := by
  intro Ph _ R1 _ _ ι hι IN _ E ⟨w, hw, h0⟩
  exact exists_ne_zero_mem_ker_fractionRing ι hι E w hw h0

theorem SyA_B3_holds : TrivialKernelOverFractionField := by
  intro R1 _ _ IN _ E hE
  ext y
  simp only [SystemKernel₂, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hy
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R1) Finset.univ y
    have hv : ∀ i, ∃ r : R1, algebraMap R1 (FractionRing R1) r = (b : R1) • y i :=
      fun i => hb i (Finset.mem_univ i)
    choose v hv using hv
    have hv0 : v = 0 := by
      apply hE v
      intro e he
      apply IsFractionRing.injective R1 (FractionRing R1)
      rw [map_sum, map_zero]
      have : ∀ i, algebraMap R1 (FractionRing R1) (e i * v i)
          = (b : R1) • (algebraMap R1 (FractionRing R1) (e i) * y i) := by
        intro i; rw [map_mul, hv i, mul_smul_comm]
      rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.smul_sum, hy e he, smul_zero]
    funext i
    have h1 : (b : R1) • y i = 0 := by rw [← hv i, hv0, Pi.zero_apply, map_zero]
    rw [Algebra.smul_def] at h1
    have hb0 : algebraMap R1 (FractionRing R1) (b : R1) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    simpa [hb0] using h1
  · rintro rfl e _
    simp

theorem SyA_B1_holds : KernelLineBaseChange := by
  intro Ph _ R1 _ _ ι hι IN _ E s₁ hK
  have hs : ∀ e ∈ E, ∑ i, e i * s₁ i = 0 := by
    intro e he
    have hm : (fun i => algebraMap R1 (FractionRing R1) (s₁ i)) ∈
        SystemKernel₂ (algebraMap R1 (FractionRing R1)) E := by rw [hK]; exact ⟨1, by simp⟩
    have := hm e he
    apply IsFractionRing.injective R1 (FractionRing R1)
    rw [map_sum, map_zero]
    simpa [map_mul] using this
  ext w
  simp only [SystemKernel₂, Set.mem_setOf_eq]
  constructor
  · intro hw
    by_cases hs0 : s₁ = 0
    · refine ⟨0, ?_⟩
      by_contra hne
      have hne' : w ≠ 0 := by intro h; apply hne; rw [h]; simp
      obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_ker_fractionRing ι hι E w hw hne'
      rw [hK] at hy
      obtain ⟨a, rfl⟩ := hy
      apply hy0; funext i; simp [hs0]
    · obtain ⟨i0, hi0⟩ : ∃ i0, s₁ i0 ≠ 0 := by
        by_contra h; push_neg at h; exact hs0 (funext h)
      have hι0 : ι (s₁ i0) ≠ 0 := by
        intro h; apply hi0; apply hι; rw [h, map_zero]
      refine ⟨w i0 / ι (s₁ i0), ?_⟩
      by_contra hne
      set w' : IN → Ph := w - (w i0 / ι (s₁ i0)) • fun i => ι (s₁ i) with hw'
      have hw'0 : w' ≠ 0 := by intro h; apply hne; rw [← sub_eq_zero]; exact h
      have hw'i : w' i0 = 0 := by
        simp only [hw', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
      have hmem : w' ∈ SystemKernel₂ ι (insert (Pi.single i0 1) E) := by
        simp only [SystemKernel₂, Set.mem_setOf_eq]
        intro e he
        rcases he with rfl | he
        · rw [Finset.sum_eq_single i0]
          · simp [hw'i]
          · intro b _ hb; simp [Pi.single_apply, hb]
          · simp
        · have h1 := hw e he
          have h2 : ∑ i, ι (e i) * ι (s₁ i) = 0 := by
            rw [← map_zero ι, ← hs e he, map_sum]; simp [map_mul]
          simp only [hw', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, h1]
          rw [show ∑ i, ι (e i) * (w i0 / ι (s₁ i0) * ι (s₁ i))
              = (w i0 / ι (s₁ i0)) * ∑ i, ι (e i) * ι (s₁ i) by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), h2]
          ring
      obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_ker_fractionRing ι hι _ w' hmem hw'0
      have hyE : y ∈ SystemKernel₂ (algebraMap R1 (FractionRing R1)) E := fun e he => hy e (Or.inr he)
      have hyi : y i0 = 0 := by
        have := hy _ (Or.inl rfl)
        rw [Finset.sum_eq_single i0] at this
        · simpa using this
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
      rw [hK] at hyE
      obtain ⟨a, rfl⟩ := hyE
      have ha : a = 0 := by
        have hn : algebraMap R1 (FractionRing R1) (s₁ i0) ≠ 0 := by
          intro h; apply hi0
          exact IsFractionRing.injective R1 (FractionRing R1) (by rw [h, map_zero])
        simp only [Pi.smul_apply, smul_eq_mul] at hyi
        exact (mul_eq_zero.mp hyi).resolve_right hn
      apply hy0; rw [ha, zero_smul]
  · rintro ⟨a, rfl⟩ e he
    have h2 : ∑ i, ι (e i) * ι (s₁ i) = 0 := by
      rw [← map_zero ι, ← hs e he, map_sum]; simp [map_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, ι (e i) * (a * ι (s₁ i)) = a * ∑ i, ι (e i) * ι (s₁ i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring), h2, mul_zero]

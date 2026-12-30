import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.WellDefined
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
def IsClassLift (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ) (g : C.toCe.Q) (g' : C'.toCe.Q) : Prop :=
  ∀ u u', U1 u → C.toCe.cl u = g → IsCoeffLift C C' s ρ u u' → C'.toCe.cl u' - g' ∈ C'.toCe.G ρ
end

theorem exists_oneUnit_class_eq (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {g : C.Q} (hg : g ∈ C.G 1) :
    ∃ u, U1 u ∧ C.cl u = g := by
  obtain ⟨z, -, hz, -, rfl⟩ := (((hN1 K C).2.2 1 zero_le_one).1 g).1 hg
  exact ⟨1 + z, by show ‖1 + z - 1‖ < 1; rwa [add_sub_cancel_left], rfl⟩

section
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
  {C : PolarGapLaurentChart D S K} {C' : PolarGapLaurentChart D S' K'} {s : S → S'} {ρ : ℝ}

theorem isClassLift_of_isCoeffLift (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} {g' : C'.toCe.Q} {u0 : K} {u0' : K'}
    (h0 : U1 u0) (hc : C.toCe.cl u0 = g) (ha : IsCoeffLift C C' s ρ u0 u0')
    (hd : C'.toCe.cl u0' - g' ∈ C'.toCe.G ρ) : IsClassLift C C' s ρ g g' := by
  intro u u' hu hcu hau
  have := class_lift_sub_mem_of_class_eq hN1 hy hu h0 (hcu.trans hc.symm) hau ha
  have e : C'.toCe.cl u' - g' = (C'.toCe.cl u' - C'.toCe.cl u0') + (C'.toCe.cl u0' - g') := by abel
  rw [e]; exact add_mem this hd

theorem exists_isClassLift (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} (hg : g ∈ C.toCe.G 1) :
    ∃ g', IsClassLift C C' s ρ g g' ∧ g' ∈ C'.toCe.G 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg
  obtain ⟨u', hu', -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy u (oneUnit_norm_le_one C.toCe hu)
  have U' := oneUnit_of_isCoeffLift hy hu hu'
  exact ⟨C'.toCe.cl u', isClassLift_of_isCoeffLift hN1 hy hu rfl hu' (by rw [sub_self]; exact zero_mem _),
    class_mem_of_norm_sub_one_le C'.toCe U' (le_of_lt U')⟩

theorem liftRelation_add (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g1 g2 : C.toCe.Q} {g1' g2' : C'.toCe.Q}
    (hg1 : g1 ∈ C.toCe.G 1) (hg2 : g2 ∈ C.toCe.G 1) (r1 : IsClassLift C C' s ρ g1 g1')
    (r2 : IsClassLift C C' s ρ g2 g2') : IsClassLift C C' s ρ (g1 + g2) (g1' + g2') := by
  obtain ⟨u1, hu1, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg1
  obtain ⟨u2, hu2, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg2
  obtain ⟨u1', a1, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy u1 (oneUnit_norm_le_one C.toCe hu1)
  obtain ⟨u2', a2, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy u2 (oneUnit_norm_le_one C.toCe hu2)
  have hm := oneUnit_mul_oneUnit C.toCe hu1 hu2
  obtain ⟨w', aw, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy (u1 * u2) (oneUnit_norm_le_one C.toCe hm)
  refine isClassLift_of_isCoeffLift hN1 hy hm ((hN1 K C.toCe).2.1 u1 u2 (isUnit_and_exists_inv_of_oneUnit hN1 C.toCe hu1).1
    (isUnit_and_exists_inv_of_oneUnit hN1 C.toCe hu2).1).1 aw ?_
  have h1 := r1 u1 u1' hu1 rfl a1
  have h2 := r2 u2 u2' hu2 rfl a2
  have h3 := class_lift_mul_sub_add_mem hN1 hy hu1 hu2 a1 a2 aw
  have e : C'.toCe.cl w' - (g1' + g2') = (C'.toCe.cl w' - (C'.toCe.cl u1' + C'.toCe.cl u2')) +
      (C'.toCe.cl u1' - g1') + (C'.toCe.cl u2' - g2') := by abel
  rw [e]; exact add_mem (add_mem h3 h1) h2

theorem sub_mem_of_isClassLift (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} {g1' g2' : C'.toCe.Q}
    (hg : g ∈ C.toCe.G 1) (r1 : IsClassLift C C' s ρ g g1') (r2 : IsClassLift C C' s ρ g g2') :
    g1' - g2' ∈ C'.toCe.G ρ := by
  obtain ⟨u, hu, rfl⟩ := exists_oneUnit_class_eq hN1 C.toCe hg
  obtain ⟨u', a, -⟩ := existsCoeffLift_holds r O S K S' K' D C C' s ρ hy u (oneUnit_norm_le_one C.toCe hu)
  have h1 := r1 u u' hu rfl a
  have h2 := r2 u u' hu rfl a
  have e : g1' - g2' = (C'.toCe.cl u' - g2') - (C'.toCe.cl u' - g1') := by abel
  rw [e]; exact sub_mem h2 h1

theorem isClassLift_zero (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) : IsClassLift C C' s ρ 0 0 := by
  have h1 : U1 (1 : K) := by show ‖(1 : K) - 1‖ < 1; simp
  have h1' : U1 (1 : K') := by show ‖(1 : K') - 1‖ < 1; simp
  refine isClassLift_of_isCoeffLift hN1 hy h1 (class_eq_zero_of_mem_A_or_B hN1 C.toCe h1 (Or.inl C.A.one_mem)) (isCoeffLift_one hy) ?_
  rw [class_eq_zero_of_mem_A_or_B hN1 C'.toCe h1' (Or.inl C'.A.one_mem), sub_zero]; exact zero_mem _

theorem isClassLift_of_sub_mem {g : C.toCe.Q} {g' g'' : C'.toCe.Q} (r0 : IsClassLift C C' s ρ g g')
    (h : g' - g'' ∈ C'.toCe.G ρ) : IsClassLift C C' s ρ g g'' := by
  intro u u' hu hc ha
  have e : C'.toCe.cl u' - g'' = (C'.toCe.cl u' - g') + (g' - g'') := by abel
  rw [e]; exact add_mem (r0 u u' hu hc ha) h

theorem isClassLift_nsmul (hN1 : N1) (hy : IsCompatibleApproximateHom C C' s ρ) {g : C.toCe.Q} {g' : C'.toCe.Q}
    (hg : g ∈ C.toCe.G 1) (r0 : IsClassLift C C' s ρ g g') : ∀ k : ℕ, IsClassLift C C' s ρ (k • g) (k • g') := by
  intro k
  induction k with
  | zero => simpa using isClassLift_zero hN1 hy
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact liftRelation_add hN1 hy (AddSubgroup.nsmul_mem _ hg k) hg ih r0

theorem lift_iff_forall_isClassLift {l : ℕ} (ψ : C.toCe.Z l →+ C'.toCe.Z l) :
    C.LiftsCoefficientMap C' s ρ ψ ↔ ∀ x n, IsClassLift C C' s ρ (C.toCe.at x n) (C'.toCe.at (ψ x) n) := by
  constructor
  · intro h x n u u' hu hc ha
    have := h x n u u' hu hc.symm ha
    rw [← neg_sub]; exact neg_mem this
  · intro h x n u u' hu hc ha
    have := h x n u u' hu hc.symm ha
    rw [← neg_sub]; exact neg_mem this
end
end PadicSections.G.LocalCurveModels

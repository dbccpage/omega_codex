import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford.GenusZero

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem cl_min (A : Dv k F) (hA : 0 < dm k (LL A)) :
    ∃ D : Dv k F, D ≤ A ∧ RiemannRochSubspace₄ D = RiemannRochSubspace₄ A ∧ ∀ P : Place k F, RiemannRochSubspace₄ (D - Finsupp.single P 1) ≠ RiemannRochSubspace₄ A := by
  suffices H : ∀ n : ℕ, ∀ D : Dv k F, deg D ≤ n → D ≤ A → RiemannRochSubspace₄ D = RiemannRochSubspace₄ A →
      ∃ D' : Dv k F, D' ≤ A ∧ RiemannRochSubspace₄ D' = RiemannRochSubspace₄ A ∧ ∀ P : Place k F, RiemannRochSubspace₄ (D' - Finsupp.single P 1) ≠ RiemannRochSubspace₄ A from
    H (deg A).toNat A (Int.self_le_toNat _) le_rfl rfl
  intro n
  induction n with
  | zero =>
    intro D hd hDA hDL
    refine ⟨D, hDA, hDL, fun P hP => ?_⟩
    have h1 : deg (D - Finsupp.single P 1) < 0 := by rw [deg_sub, deg_single]; push_cast at hd; omega
    have := dim_riemannRoch_eq_zero_of_deg_neg h1
    rw [dim_eq_finrank_riemannRochSpace, hP, ← dim_eq_finrank_riemannRochSpace] at this; omega
  | succ n ih =>
    intro D hd hDA hDL
    by_cases hP : ∃ P, RiemannRochSubspace₄ (D - Finsupp.single P 1) = RiemannRochSubspace₄ A
    · obtain ⟨P, hP⟩ := hP
      exact ih (D - Finsupp.single P 1) (by rw [deg_sub, deg_single]; push_cast at hd; omega)
        (le_trans (sub_le_self _ (cl_single_nonneg P)) hDA) hP
    · push_neg at hP
      exact ⟨D, hDA, hDL, hP⟩

theorem cl_avoid (D0 A : Dv k F) (hDL : RiemannRochSubspace₄ D0 = RiemannRochSubspace₄ A)
    (hDP : ∀ P : Place k F, RiemannRochSubspace₄ (D0 - Finsupp.single P 1) ≠ RiemannRochSubspace₄ A)
    (S : Finset (Place k F)) : ∃ z ∈ RiemannRochSubspace₄ D0, ∀ P ∈ S, z ∉ RiemannRochSubspace₄ (D0 - Finsupp.single P 1) := by
  classical
  let p : Place k F → Submodule k (RiemannRochSubspace₄ A) := fun P => (RiemannRochSubspace₄ (D0 - Finsupp.single P 1)).comap (RiemannRochSubspace₄ A).subtype
  have htop : (⊤ : Submodule k (RiemannRochSubspace₄ A)) ∉ S.image p := by
    intro h
    obtain ⟨P, -, hP⟩ := Finset.mem_image.mp h
    apply hDP P
    refine le_antisymm ?_ ?_
    · rw [← hDL]; exact riemannRochSpace_mono₁₁ (sub_le_self _ (cl_single_nonneg P))
    · intro y hy
      have : (⟨y, hy⟩ : RiemannRochSubspace₄ A) ∈ p P := by rw [hP]; exact Submodule.mem_top
      exact this
  have H := Subspace.biUnion_ne_univ_of_top_notMem htop
  obtain ⟨x, hx⟩ : ∃ x : RiemannRochSubspace₄ A, x ∉ ⋃ q ∈ S.image p, (q : Set (RiemannRochSubspace₄ A)) := by
    by_contra hc; push_neg at hc; exact H (Set.eq_univ_of_forall hc)
  refine ⟨x.1, by rw [hDL]; exact x.2, fun P hP h => hx ?_⟩
  exact Set.mem_iUnion₂.mpr ⟨p P, Finset.mem_image_of_mem p hP, (show x ∈ p P from h)⟩

theorem cl_add_eff {A B : Dv k F} (hB : 0 ≤ B) (hA : 0 < dm k (LL A)) :
    dm k (LL A) + dm k (LL B) ≤ 1 + dm k (LL (A + B)) := by
  classical
  obtain ⟨D0, hDA, hDL, hDP⟩ := cl_min A hA
  obtain ⟨P0⟩ := exists_place (k := k) (F := F)
  obtain ⟨z, hzD, hzS⟩ := cl_avoid D0 A hDL hDP (insert P0 B.support)
  have hz0 : z ≠ 0 := fun h => hzS P0 (Finset.mem_insert_self _ _) (h ▸ Submodule.zero_mem _)
  have hzD' : ∀ V, -D0 V ≤ ord V z := cl_ord_of_mem hzD hz0
  have hzP : ∀ P ∈ insert P0 B.support, ord P z ≤ -D0 P := by
    intro P hP
    by_contra hc
    apply hzS P hP
    rw [mem_riemannRochSpace_iff₆]; right; intro V
    by_cases hV : V = P
    · subst hV; simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]; omega
    · have h1 : (Finsupp.single P (1 : ℤ)) V = 0 := by simp [Finsupp.single_apply, Ne.symm hV]
      simp only [Finsupp.coe_sub, Pi.sub_apply, h1]
      have := hzD' V; omega
  haveI := riemannRochSpace_finiteDimensional A; haveI := riemannRochSpace_finiteDimensional B; haveI := riemannRochSpace_finiteDimensional (A + B)
  set W := (RiemannRochSubspace₄ B).map (LinearMap.mulLeft k z) with hW
  have hinj : Function.Injective (LinearMap.mulLeft k z) := fun x y h =>
    mul_left_cancel₀ hz0 (by simpa using h)
  have hWdim : Module.finrank k W = Module.finrank k (RiemannRochSubspace₄ B) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (RiemannRochSubspace₄ B))).symm
  have hWle : W ≤ RiemannRochSubspace₄ (A + B) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_riemannRochSpace_iff₆]
    by_cases hx0 : x = 0
    · left; simp [hx0]
    right; intro V
    simp only [LinearMap.mulLeft_apply, Finsupp.coe_add, Pi.add_apply]
    rw [ord_mul V hz0 hx0]
    have := hzD' V; have := cl_ord_of_mem hx hx0 V; have := cl_le_apply hDA V; omega
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWle
  have hAle : RiemannRochSubspace₄ A ≤ RiemannRochSubspace₄ (A + B) := riemannRochSpace_mono₁₁ (le_add_of_nonneg_right hB)
  have hinf : RiemannRochSubspace₄ A ⊓ W ≤ Submodule.span k {z} := by
    rintro y ⟨hyA, ⟨x, hx, rfl⟩⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨c, rfl⟩ : ∃ c : k, x = algebraMap k F c := by
      apply const_of_regular; intro V
      by_cases hV : V ∈ insert P0 B.support
      · have h1 := hzP V hV
        rw [← hDL] at hyA
        have h2 := cl_ord_of_mem hyA (by simpa using mul_ne_zero hz0 hx0) V
        simp only [LinearMap.mulLeft_apply] at h2
        rw [ord_mul V hz0 hx0] at h2; omega
      · have h3 : B V = 0 := by
          rw [Finset.mem_insert, not_or, Finsupp.mem_support_iff, not_not] at hV; exact hV.2
        have := cl_ord_of_mem hx hx0 V; omega
    rw [LinearMap.mulLeft_apply, ← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z)
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (RiemannRochSubspace₄ A) W
  have e2 : Module.finrank k ↥(RiemannRochSubspace₄ A ⊓ W) ≤ 1 :=
    (Submodule.finrank_mono hinf).trans (finrank_span_singleton hz0).le
  have e3 : Module.finrank k ↥(RiemannRochSubspace₄ A ⊔ W) ≤ Module.finrank k (RiemannRochSubspace₄ (A + B)) :=
    Submodule.finrank_mono (sup_le hAle hWle)
  rw [dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace]; omega

theorem cl_add {A B : Dv k F} (hA : 0 < dm k (LL A)) (hB : 0 < dm k (LL B)) :
    dm k (LL A) + dm k (LL B) ≤ 1 + dm k (LL (A + B)) := by
  obtain ⟨g, hg0, hg⟩ := (dim_riemannRoch_pos_iff B).mp hB
  have hB' : 0 ≤ B + dv k g := cl_le fun V => by
    simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply]
    have := hg V; omega
  have := cl_add_eff (A := A) hB' hA
  rwa [dim_riemannRoch_add_principal B hg0, ← add_assoc, dim_riemannRoch_add_principal (A + B) hg0] at this

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

import Mathlib

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix
variable {A σ W : Type} [CommRing A] (b : σ → A)
section
variable {N P : Type} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
def wedgeMinorFamily (Z : σ → σ → N) (j : σ × σ × σ) : N := b j.2.1 • Z j.1 j.2.2 - b j.1 • Z j.2.1 j.2.2
def scalarCriterionFamily [Fintype σ] (M : W → Matrix σ σ A) (Z : σ → σ → N) : Option W → σ → σ → N
  | none => fun k _ => ∑ l, b l • Z k l
  | some w => fun k m => ∑ l, M w l m • Z k l - ∑ l, M w k l • Z l m
theorem wedgeMinorFamily_map (f : N →ₗ[A] P) (Z : σ → σ → N) (j) : wedgeMinorFamily b (fun k l => f (Z k l)) j = f (wedgeMinorFamily b Z j) := by simp [wedgeMinorFamily]
theorem wedgeMinorFamily_vrch_map [Fintype σ] (M : W → Matrix σ σ A) (f : N →ₗ[A] P) (Z : σ → σ → N) (w j) : wedgeMinorFamily b (scalarCriterionFamily b M (fun k l => f (Z k l)) w) j = f (wedgeMinorFamily b (scalarCriterionFamily b M Z w) j) := by
  cases w <;> simp [wedgeMinorFamily, scalarCriterionFamily]
end
variable [Fintype σ] [DecidableEq σ] (M : W → Matrix σ σ A)
def wedgeSolutionsProportional (R : Type) [CommRing R] [Algebra A R] : Prop := ∀ Z : σ → σ → R, (∀ w j, wedgeMinorFamily b (scalarCriterionFamily b M Z w) j = 0) →
  ∃ s t, s ≠ 0 ∧ ∀ j, s * wedgeMinorFamily b Z j = t * algebraMap A R (wedgeMinorFamily b (1 : Matrix σ σ A) j)
theorem wedgeSolutionsProportional_transfer (R S : Type) [CommRing R] [Algebra A R] [CommRing S] [Algebra A S] [IsDomain R] [IsDomain S] [FaithfulSMul A R] [FaithfulSMul A S] (h : wedgeSolutionsProportional b M R) : wedgeSolutionsProportional b M S := by
  have i := FaithfulSMul.algebraMap_injective A R
  have : IsDomain A := i.isDomain _
  intro Z z
  set v := wedgeMinorFamily b (1 : Matrix σ σ A)
  have k : ∀ f : S →ₗ[A] FractionRing A, ∀ j, (v = 0 → f (wedgeMinorFamily b Z j) = 0) ∧ ∀ m, f (v m • wedgeMinorFamily b Z j - v j • wedgeMinorFamily b Z m) = 0 := fun f j => by
    obtain ⟨u, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun x : σ × σ => f (Z x.1 x.2)
    choose Y e using e
    have u0 : ∀ x : FractionRing A, u.1 • x = 0 → x = 0 := fun x a => (smul_eq_zero.1 a).resolve_left (nonZeroDivisors.ne_zero u.2)
    have e : (fun k l => Algebra.linearMap A _ (Y (k, l))) = fun k l => (u.1 • f) (Z k l) := funext₂ fun k l => e _
    obtain ⟨s, t, s0, a⟩ := h (fun k l => Algebra.linearMap A R (Y (k, l))) fun w j => by
      rw [wedgeMinorFamily_vrch_map, IsFractionRing.injective A (FractionRing A) (a₂ := 0) (a₁ := wedgeMinorFamily b (scalarCriterionFamily b M (fun k l => Y (k, l)) w) j) ((wedgeMinorFamily_vrch_map b M (Algebra.linearMap A (FractionRing A)) _ w j).symm.trans (by rw [e, wedgeMinorFamily_vrch_map, z, map_zero, map_zero])), map_zero]
    have e : ∀ j, u.1 • f (wedgeMinorFamily b Z j) = algebraMap A _ (wedgeMinorFamily b (fun k l => Y (k, l)) j) := fun j => (wedgeMinorFamily_map b (u.1 • f) Z j).symm.trans (by rw [← e, wedgeMinorFamily_map]; rfl)
    simp only [wedgeMinorFamily_map] at a
    simp only [Algebra.linearMap_apply] at a
    refine ⟨fun o => u0 _ ?_, fun m => u0 _ ?_⟩
    · rw [e, i (mul_left_cancel₀ s0 ((a j).trans (show t * algebraMap A R (v j) = s * algebraMap A R 0 by simp [o]))), map_zero]
    · rw [map_sub, map_smul, map_smul, smul_sub, smul_comm, smul_comm u.1 (v j), e, e, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, sub_eq_zero]
      refine congrArg _ (i (mul_left_cancel₀ s0 ?_))
      rw [map_mul, map_mul, mul_left_comm, a, mul_left_comm s, a]; ring
  have d : ∀ x : S, (∀ f : S →ₗ[A] FractionRing A, f x = 0) → x = 0 := fun x a => by
    let _ := FractionRing.liftAlgebra A (FractionRing S)
    have := FractionRing.isScalarTower_liftAlgebra A (FractionRing S)
    exact IsFractionRing.injective S (FractionRing S) (((Module.forall_dual_apply_eq_zero_iff (FractionRing A) (algebraMap S (FractionRing S) x)).1 fun g =>
      a ((g.restrictScalars A).comp (IsScalarTower.toAlgHom A S _).toLinearMap)).trans (map_zero _).symm)
  by_cases o : v = 0
  · exact ⟨1, 0, one_ne_zero, fun j => by rw [d _ fun f => (k f j).1 o]; simp⟩
  obtain ⟨m, o⟩ := Function.ne_iff.1 o
  exact ⟨algebraMap A S (v m), wedgeMinorFamily b Z m, by simpa using o, fun j => by simpa only [sub_eq_zero, Algebra.smul_def, mul_comm (wedgeMinorFamily b Z m)] using d _ fun f => (k f j).2 m⟩
theorem exists_smul_sub_scalar_of_commutators (R : Type) [CommRing R] [Algebra A R] (β : σ → R) (B : Matrix σ σ R → Prop) (e : ∀ l, algebraMap A R (b l) = β l) (h : ∀ Z, B Z ↔ ∀ k l m, Z k m * β l = Z l m * β k) :
    wedgeSolutionsProportional b M R ↔ ∀ Z : Matrix σ σ R, B (of fun k _ => (Z *ᵥ β) k) → (∀ w, B (Z * (M w).map (algebraMap A R) - (M w).map (algebraMap A R) * Z)) → ∃ s t : R, s ≠ 0 ∧ B (s • Z - scalar σ t) := by
  have h' : ∀ Z, B Z ↔ ∀ j, wedgeMinorFamily b Z j = 0 := fun Z => by simp only [h, wedgeMinorFamily, Prod.forall, Algebra.smul_def, e, sub_eq_zero, mul_comm]
  refine forall_congr' fun Z : Matrix σ σ R => ?_
  rw [Option.forall, and_imp]
  refine imp_congr ((h' _).symm.trans (iff_of_eq (congrArg B ?_))) (imp_congr (forall_congr' fun w => (h' _).symm.trans (iff_of_eq (congrArg B ?_))) (exists₂_congr fun s t => and_congr_right fun _ => .trans (forall_congr' fun j => ?_) (h' _).symm))
  · ext; simp [scalarCriterionFamily, mulVec, dotProduct, Algebra.smul_def, e, mul_comm]
  · ext; simp [scalarCriterionFamily, mul_apply, Algebra.smul_def, mul_comm]
  · rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [wedgeMinorFamily, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, diagonal_apply, one_apply]
    split_ifs <;> simp [Algebra.smul_def] <;> ring
end ProPGrothendieck.SurfaceGroupOuterActions.K

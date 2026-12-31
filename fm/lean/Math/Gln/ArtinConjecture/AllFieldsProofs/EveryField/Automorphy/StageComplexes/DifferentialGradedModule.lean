import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open CategoryTheory
namespace ArtinAllFieldsProofs.EfAuto.StageDecomposition

section DGHomotopyOperators
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M]

theorem differentialGraded_mem_term_iff (h : ArtinAllFields.Ch.IsDifferentialGraded R M) (i : ℤ) (x : M) :
    x ∈ h.term i ↔ x ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) (-i) := Iff.rfl

theorem differentialGraded_block_eq_restrict (h : ArtinAllFields.Ch.IsDifferentialGraded R M) (f : M →ₗ[R] M) (i j : ℤ)
    (m : ∀ x ∈ h.term i, f x ∈ h.term j) : h.block h f i j = f.restrict m := by
  unfold ArtinAllFields.Ch.IsDifferentialGraded.block
  exact dif_pos m

theorem differentialGraded_toEnd_apply (h : ArtinAllFields.Ch.IsDifferentialGraded R M) (f : M →ₗ[R] M) (hf : ArtinAllFields.Ch.IsHom 0 f) (n : ℤ)
    (x : h.cx.X n) : Subtype.val (((toEnd h f).f n).hom x) = f (Subtype.val x) := by
  have m : ∀ y ∈ h.term n, f y ∈ h.term n := by
    intro y hy
    have := hf.deg ((differentialGraded_mem_term_iff h n y).1 hy)
    rw [add_zero] at this
    exact (differentialGraded_mem_term_iff h n (f y)).2 this
  simp only [toEnd, ArtinAllFields.Ch.IsDifferentialGraded.toHom, dif_pos hf, ArtinAllFields.Ch.IsDifferentialGraded.entry]
  rw [differentialGraded_block_eq_restrict h f n n m]
  rfl

theorem differentialGraded_freeAlgebra_lift_apply (h : ArtinAllFields.Ch.IsDifferentialGraded R M) {I : Type} (a : I → Module.End R M)
    (ha : ∀ i, ArtinAllFields.Ch.IsHom 0 (a i)) (u : FreeAlgebra R I) :
    ∀ (n : ℤ) (x : h.cx.X n),
      Subtype.val (((FreeAlgebra.lift R (fun i => toEnd h (a i)) u).f n).hom x) =
        FreeAlgebra.lift R a u (Subtype.val x) := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    intro n x
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [End.one_def]
    rfl
  | grade1 i =>
    intro n x
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact differentialGraded_toEnd_apply h (a i) (ha i) n x
  | mul u v hu hv =>
    intro n x
    rw [map_mul, map_mul, End.mul_def, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      hu, hv, Module.End.mul_apply]
  | add u v hu hv =>
    intro n x
    rw [map_add, map_add, HomologicalComplex.add_f_apply, ModuleCat.hom_add, LinearMap.add_apply,
      LinearMap.add_apply, ← hu n x, ← hv n x]
    rfl

end DGHomotopyOperators

theorem dgHomotopyOnComplex_holds : DGHomotopyOnComplex := by
  intro R M _ _ _ _ h I a ha u k hnull
  obtain ⟨hh, hdeg, hid⟩ := hnull
  have m1 : ∀ x ∈ h.term (-k), hh x ∈ h.term (-k - 1) := by
    intro x hx
    have e : -(-k - 1) = -(-k) + 1 := by ring
    rw [differentialGraded_mem_term_iff, e]
    exact hdeg _ x ((differentialGraded_mem_term_iff h (-k) x).1 hx)
  have m2 : ∀ x ∈ h.term (-k + 1), hh x ∈ h.term (-k) := by
    intro x hx
    have e : -(-k) = -(-k + 1) + 1 := by ring
    rw [differentialGraded_mem_term_iff, e]
    exact hdeg _ x ((differentialGraded_mem_term_iff h (-k + 1) x).1 hx)
  have md1 : ∀ x ∈ h.term (-k), h.dLin x ∈ h.term (-k + 1) := by
    intro x hx
    have e : -(-k + 1) = -(-k) - 1 := by ring
    rw [differentialGraded_mem_term_iff, e]
    exact h.d_mem ((differentialGraded_mem_term_iff h (-k) x).1 hx)
  have md2 : ∀ x ∈ h.term (-k - 1), h.dLin x ∈ h.term (-k) := by
    intro x hx
    have e : -(-k) = -(-k - 1) - 1 := by ring
    rw [differentialGraded_mem_term_iff, e]
    exact h.d_mem ((differentialGraded_mem_term_iff h (-k - 1) x).1 hx)
  refine ⟨ModuleCat.ofHom (h.block h hh (-k) (-k - 1)), ModuleCat.ofHom (h.block h hh (-k + 1) (-k)), ?_⟩
  have d1 : h.cx.d (-k) (-k + 1) = ModuleCat.ofHom (h.block h h.dLin (-k) (-k + 1)) := by
    simp only [ArtinAllFields.Ch.IsDifferentialGraded.cx]
    rw [if_pos (by first | trivial | ring)]
  have d2 : h.cx.d (-k - 1) (-k) = ModuleCat.ofHom (h.block h h.dLin (-k - 1) (-k)) := by
    simp only [ArtinAllFields.Ch.IsDifferentialGraded.cx]
    rw [if_pos (by first | trivial | ring)]
  rw [d1, d2, differentialGraded_block_eq_restrict h hh _ _ m1, differentialGraded_block_eq_restrict h hh _ _ m2, differentialGraded_block_eq_restrict h h.dLin _ _ md1,
    differentialGraded_block_eq_restrict h h.dLin _ _ md2]
  ext x
  apply Subtype.ext
  rw [differentialGraded_freeAlgebra_lift_apply h a ha u (-k) x]
  have hx : Subtype.val x ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) k := by
    have := Subtype.property x
    rw [differentialGraded_mem_term_iff, neg_neg] at this
    exact this
  rw [hid _ hx, add_comm]
  rfl

end ArtinAllFieldsProofs.EfAuto.StageDecomposition

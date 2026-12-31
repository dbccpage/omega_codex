import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderSplitting
open IsLocalRing Polynomial

variable {n : ℕ} {R Ω Γ : Type} [CommRing R] [IsLocalRing R] [Field Ω] [Algebra R Ω] [Group Γ]

abbrev SquareMatrixEntries (n : ℕ) (Ω : Type) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) Ω

structure Diag (ρ : Γ →* SquareMatrixEntries n Ω) (T : Γ → R) (χ : Fin (n + 1) → Γ →* ResidueField R) : Prop where
  inj : Function.Injective (algebraMap R Ω)
  spans : Submodule.span Ω (Set.range ρ) = ⊤
  trace : ∀ g, (ρ g).trace = algebraMap R Ω (T g)
  res : ∀ g, residue R (T g) = ∑ i, χ i g
  split : ∃ (g : Γ) (δ : Fin (n + 1) → R), (Function.Injective fun i => χ i g) ∧ (∀ i, residue R (δ i) = χ i g) ∧
    ρ g = Matrix.diagonal fun i => algebraMap R Ω (δ i)

variable (R) in
noncomputable def ord (ρ : Γ →* SquareMatrixEntries n Ω) : Subalgebra R (SquareMatrixEntries n Ω) := (MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ).range

variable (R) in
noncomputable def ent (ρ : Γ →* SquareMatrixEntries n Ω) (i k : Fin (n + 1)) : Submodule R Ω :=
  (ord R ρ).toSubmodule.map (Matrix.entryLinearMap R Ω i k)

variable (ρ : Γ →* SquareMatrixEntries n Ω)

theorem rho_mem_ord (g : Γ) : ρ g ∈ ord R ρ :=
  ⟨MonoidAlgebra.of R Γ g, by simp [MonoidAlgebra.of_apply]⟩

theorem ord_eq_span : (ord R ρ).toSubmodule = Submodule.span R (Set.range ρ) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    change MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ z ∈ _
    induction z using MonoidAlgebra.induction_on with
    | of g => exact Submodule.subset_span ⟨g, by simp [MonoidAlgebra.of_apply]⟩
    | add x y hx hy => simpa using add_mem hx hy
    | smul r x hx => simpa using Submodule.smul_mem _ r hx
  · rintro _ ⟨g, rfl⟩; exact rho_mem_ord ρ g

theorem ent_eq_span (i k) : ent R ρ i k = Submodule.span R (Set.range fun g => ρ g i k) := by
  rw [ent, ord_eq_span, Submodule.map_span, ← Set.range_comp]
  congr 2

theorem entry_mem {y : SquareMatrixEntries n Ω} (hy : y ∈ ord R ρ) (i k) : y i k ∈ ent R ρ i k := ⟨y, hy, rfl⟩

variable {ρ} {T : Γ → R} {χ : Fin (n + 1) → Γ →* ResidueField R}

namespace Diag
variable (h : Diag ρ T χ)
include h

theorem exists_idem (i : Fin (n + 1)) : ∃ e : MonoidAlgebra R Γ,
    MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ e = Matrix.single i i 1 ∧
    ∀ l, MonoidAlgebra.lift R (ResidueField R) Γ (χ l) e = if l = i then 1 else 0 := by
  obtain ⟨g, δ, hχ, hδ, hg⟩ := h.split
  have hu (l : Fin (n + 1)) : l ≠ i → IsUnit (δ i - δ l) := fun hl => by
    rw [← residue_ne_zero_iff_isUnit, map_sub, hδ, hδ, sub_ne_zero]
    exact hχ.ne hl.symm
  choose u hu' using fun l (hl : l ≠ i) => (hu l hl).exists_right_inv
  let p : R[X] := ∏ l : {l // l ≠ i}, C (u l.1 l.2) * (X - C (δ l.1))
  have hp (l) : p.eval (δ l) = if l = i then 1 else 0 := by
    rw [eval_prod]
    split_ifs with hl
    · subst hl
      refine Finset.prod_eq_one fun m _ => ?_
      simp only [eval_mul, eval_C, eval_sub, eval_X]
      rw [mul_comm, hu']
    · exact Finset.prod_eq_zero (Finset.mem_univ ⟨l, hl⟩) (by simp)
  refine ⟨aeval (MonoidAlgebra.of R Γ g) p, ?_, fun l => ?_⟩
  · rw [← aeval_algHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul, hg,
      ← Matrix.diagonalAlgHom_apply (R := R) (fun l => algebraMap R Ω (δ l)), aeval_algHom_apply,
      Matrix.diagonalAlgHom_apply]
    rw [← Matrix.diagonal_single]
    refine congrArg _ (funext fun l => ?_)
    rw [show aeval (fun l => algebraMap R Ω (δ l)) p l = aeval (algebraMap R Ω (δ l)) p from
      (aeval_algHom_apply (Pi.evalAlgHom R (fun _ => Ω) l) _ p).symm, aeval_algebraMap_apply,
      coe_aeval_eq_eval, hp, Pi.single_apply]
    split_ifs <;> simp
  · rw [← aeval_algHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul, ← hδ,
      ← ResidueField.algebraMap_eq, aeval_algebraMap_apply, coe_aeval_eq_eval, hp]
    split_ifs <;> simp

theorem idem_mem (i) : Matrix.single i i (1 : Ω) ∈ ord R ρ :=
  let ⟨e, he, _⟩ := h.exists_idem i; ⟨e, he⟩

theorem trace_ord (z : MonoidAlgebra R Γ) : ∃ r, (MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ z).trace = algebraMap R Ω r ∧
    residue R r = ∑ l, MonoidAlgebra.lift R (ResidueField R) Γ (χ l) z := by
  induction z using MonoidAlgebra.induction_on with
  | of g => exact ⟨T g, by simp [MonoidAlgebra.of_apply, h.trace], by simp [MonoidAlgebra.of_apply, h.res]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, ha'⟩ := hx; obtain ⟨b, hb, hb'⟩ := hy
    exact ⟨a + b, by simp [ha, hb], by simp [ha', hb', Finset.sum_add_distrib]⟩
  | smul c x hx =>
    obtain ⟨a, ha, ha'⟩ := hx
    refine ⟨c * a, by rw [map_smul, Matrix.trace_smul, ha, Algebra.smul_def, map_mul], ?_⟩
    simp [ha', Algebra.smul_def, Finset.mul_sum, ResidueField.algebraMap_eq]

theorem diag_eq (z : MonoidAlgebra R Γ) (i) : ∃ r, MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ z i i = algebraMap R Ω r ∧
    residue R r = MonoidAlgebra.lift R (ResidueField R) Γ (χ i) z := by
  obtain ⟨e, he, he'⟩ := h.exists_idem i
  obtain ⟨r, hr, hr'⟩ := h.trace_ord (e * z)
  refine ⟨r, ?_, ?_⟩
  · rw [← hr, map_mul, he, Matrix.trace_single_mul, one_smul]
  · simp [hr', he']

theorem diag_rho (g : Γ) (i) : ∃ r, ρ g i i = algebraMap R Ω r ∧ residue R r = χ i g := by
  simpa [MonoidAlgebra.of_apply] using h.diag_eq (MonoidAlgebra.of R Γ g) i

theorem single_mem {i k} {a : Ω} (ha : a ∈ ent R ρ i k) : Matrix.single i k a ∈ ord R ρ := by
  obtain ⟨y, hy, rfl⟩ := ha
  replace hy : y ∈ ord R ρ := hy
  have := mul_mem (mul_mem (h.idem_mem i) hy) (h.idem_mem k)
  simpa using this

theorem ent_mul {i j k} {a b : Ω} (ha : a ∈ ent R ρ i j) (hb : b ∈ ent R ρ j k) : a * b ∈ ent R ρ i k :=
  ⟨_, (mul_mem (h.single_mem ha) (h.single_mem hb) : _ ∈ ord R ρ), by simp⟩

theorem loop_mem {i j} (hij : i ≠ j) {a b : Ω} (ha : a ∈ ent R ρ i j) (hb : b ∈ ent R ρ j i) :
    ∃ r ∈ maximalIdeal R, a * b = algebraMap R Ω r := by
  obtain ⟨u, hu⟩ := h.single_mem ha
  obtain ⟨v, hv⟩ := h.single_mem hb
  replace hu : MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ u = Matrix.single i j a := hu
  replace hv : MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ v = Matrix.single j i b := hv
  obtain ⟨r, hr, hr'⟩ := h.diag_eq (u * v) i
  obtain ⟨s, hs, hs'⟩ := h.diag_eq u i
  rw [map_mul, hu, hv, Matrix.single_mul_single_same, Matrix.single_apply_same] at hr
  rw [hu, show Matrix.single i j a i i = (0 : Ω) by simp [Matrix.single, hij.symm],
    ← map_zero (algebraMap R Ω)] at hs
  rw [map_mul, ← hs', ← h.inj hs, map_zero, zero_mul, residue_eq_zero_iff] at hr'
  exact ⟨r, hr', hr⟩

theorem exists_ne (i k) : ∃ g, ρ g i k ≠ 0 := by
  by_contra hc
  push Not at hc
  have : Submodule.span Ω (Set.range ρ) ≤ LinearMap.ker (Matrix.entryLinearMap Ω Ω i k) :=
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hc g)
  rw [h.spans] at this
  simpa using this (Submodule.mem_top (x := Matrix.single i k 1))

theorem fg_ent [IsNoetherianRing R] (i k) : (ent R ρ i k).FG := by
  obtain ⟨g, hg⟩ := h.exists_ne k i
  have hb : ρ g k i ∈ ent R ρ k i := entry_mem ρ (rho_mem_ord ρ g) k i
  refine Submodule.fg_of_fg_map_injective (LinearMap.mulRight R (ρ g k i)) (fun x y hxy => ?_) ?_
  · simpa [hg] using hxy
  · refine Submodule.FG.of_le (T := LinearMap.range (Algebra.linearMap R Ω)) ?_ ?_
    · rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h.single_mem (h.ent_mul ha hb)
      obtain ⟨r, hr, -⟩ := h.diag_eq z i
      replace hz : MonoidAlgebra.lift R (SquareMatrixEntries n Ω) Γ ρ z = Matrix.single i i (a * ρ g k i) := hz
      rw [hz, Matrix.single_apply_same] at hr
      exact ⟨r, hr.symm⟩

omit h in
theorem ord_le : (ord R ρ).toSubmodule ≤
    ⨆ i, ⨆ k, (ent R ρ i k).map (Matrix.singleLinearMap R i k) := by
  intro y hy
  rw [Matrix.matrix_eq_sum_single y]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k ⟨_, entry_mem ρ hy i k, rfl⟩)

theorem fg_ord [IsNoetherianRing R] : (ord R ρ).toSubmodule.FG :=
  Submodule.FG.of_le (Submodule.fg_iSup _ fun i => Submodule.fg_iSup _ fun k => (h.fg_ent i k).map _) ord_le

end Diag
end ArtinAllFieldsProofs.MatrixOrderSplitting

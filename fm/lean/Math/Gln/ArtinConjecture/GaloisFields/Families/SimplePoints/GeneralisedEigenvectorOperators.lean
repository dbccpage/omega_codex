import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.ExtensionOfVectors
set_option autoImplicit false
open Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnobstructedDescent
open ArtinGalois.Fam ArtinGaloisProofs.f7_74 ArtinGaloisProofs.UnobstructedNeighbours
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {L : Type} [Field L] {y : bT D c →+* L}

abbrev gen (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) : H ⊕ {g : AbsGaloisRat // GalK D g} → DegreeSquareMatrix C y i :=
  Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i)

abbrev ev (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g}) →ₐ[L] DegreeSquareMatrix C y i :=
  FreeAlgebra.lift L (gen C y i)

theorem ev_gen (i : ℕ) (x : H ⊕ {g : AbsGaloisRat // GalK D g}) : ev C y i (FreeAlgebra.ι L x) = gen C y i x :=
  FreeAlgebra.lift_ι_apply _ x

theorem nice_ev (hR : RanksAttained y C) (i : ℕ) (P : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) : Nice C y i (ev C y i P) := by
  induction P using FreeAlgebra.induction with
  | grade0 s =>
    rw [AlgHom.commutes]
    exact nice_algebraMap s
  | grade1 x =>
    rw [ev_gen]
    cases x with
    | inl h => exact preservesCycles_of_chainMap hR (S := fun n i => C.opH n h i) (fun n => C.opHc n h) i
    | inr g => exact preservesCycles_of_chainMap hR (S := fun n i => C.opG n g.1 i) (fun n => C.opGc n g.1) i
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb
  | add a b ha hb => rw [map_add]; exact ha.add hb

theorem eqv_gY_mulVec_self (hC : C.FamilyComplexHypotheses) {i : ℕ} {g : AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal D.K)
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) : Eqv y C i (C.galoisMatrixAtPoint y g i *ᵥ x) x := by
  have e := eqv_matY_mulVec_of_chainHomotopic (pointCondition_of hC y) (hC.gK g hg) hx
  simp only [Pi.one_apply] at e
  rwa [matrixAtPoint_one y (pointCondition_of hC y i), one_mulVec] at e

theorem gY_mul_mulVec_eqv (hC : C.FamilyComplexHypotheses) {i : ℕ} {g g' : AbsGaloisRat} (hg : GalK D g) (hg' : GalK D g')
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (C.galoisMatrixAtPoint y (g * g') i *ᵥ x) (C.galoisMatrixAtPoint y g i *ᵥ (C.galoisMatrixAtPoint y g' i *ᵥ x)) := by
  have e := eqv_matY_mulVec_of_chainHomotopic (pointCondition_of hC y) (hC.gmul g g' hg hg') hx
  rw [matY_mul y (pointCondition_of hC y i)] at e
  rw [mulVec_mulVec]
  exact e

theorem ge_g (hC : C.FamilyComplexHypotheses) (hinv : ∀ g, GalK D g → InvAt g y) {i : ℕ} {g : AbsGaloisRat} (hg : GalK D g)
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) : C.galoisMatrixAtPoint y g i *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  have hR := pointCondition_of hC y
  have hgi := galK_inv hg
  have nG : ∀ g, Nice C y i (C.galoisMatrixAtPoint y g i) := fun g => preservesCycles_of_chainMap hR (S := fun n i => C.opG n g i) (fun n => C.opGc n g) i
  refine ⟨(nG g).1 x hx.1, fun t' => ?_⟩
  choose P hP using fun n => Ideal.Quotient.mk_surjective (I := heckeRelationIdeal D c n) (t'.at n)
  let t'' : bT D c := show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n => AbstractLevelHeckeAlgebra.mk D c (galoisActionFreeHeckeAlgebra n g⁻¹ (P n))
  have hrel : ActRel g⁻¹ t' t'' := fun n => ⟨P n, hP n, rfl⟩
  have hy : y t'' = y t' := hinv _ hgi t' t'' hrel
  let G : DegreeSquareMatrix C y i := C.galoisMatrixAtPoint y g i
  let G' : DegreeSquareMatrix C y i := C.galoisMatrixAtPoint y g⁻¹ i
  have h1 : ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (G *ᵥ (G' *ᵥ z)) z := fun z hz =>
    (gY_mul_mulVec_eqv hC hg hgi hz).symm.trans (eqv_gY_mulVec_self hC (by rw [mul_inv_cancel]; exact one_mem _) hz)
  have h2 : ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (G' *ᵥ (G *ᵥ z)) z := fun z hz =>
    (gY_mul_mulVec_eqv hC hgi hg hz).symm.trans (eqv_gY_mulVec_self hC (by rw [inv_mul_cancel]; exact one_mem _) hz)
  have h3 : ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (G' *ᵥ (tY C y t' i *ᵥ z)) (tY C y t'' i *ᵥ (G' *ᵥ z)) := by
    intro z hz
    have e := eqv_matY_mulVec_of_chainHomotopic hR (hC.gT g⁻¹ hgi t' t'' hrel) hz
    rw [matY_mul y (hR i), matY_mul y (hR i)] at e
    rw [mulVec_mulVec, mulVec_mulVec]
    exact e
  have hcomm : ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (tY C y t' i *ᵥ (G *ᵥ z)) (G *ᵥ (tY C y t'' i *ᵥ z)) := fun z hz =>
    (h1 _ ((preservesCycles_heckeOperator hR t' i).1 _ ((nG g).1 z hz))).symm.trans
      (((nG g).eqv (h3 _ ((nG g).1 z hz))).trans ((nG g).eqv ((preservesCycles_heckeOperator hR t'' i).eqv (h2 z hz))))
  let N : DegreeSquareMatrix C y i := tY C y t' i - y t' • 1
  let N' : DegreeSquareMatrix C y i := tY C y t'' i - y t'' • 1
  have hN : ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (N *ᵥ (G *ᵥ z)) (G *ᵥ (N' *ᵥ z)) := by
    intro z hz
    simp only [N, N', hy, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
    have e := hcomm z hz
    unfold Eqv at e ⊢
    rwa [sub_sub_sub_cancel_right]
  have nN : Nice C y i N := (preservesCycles_heckeOperator hR t' i).sub_smul_one_preserves _
  have nN' : Nice C y i N' := (preservesCycles_heckeOperator hR t'' i).sub_smul_one_preserves _
  have hpow : ∀ k : ℕ, ∀ z ∈ C.CyclesAtPoint y i, Eqv y C i (N ^ k *ᵥ (G *ᵥ z)) (G *ᵥ (N' ^ k *ᵥ z)) := by
    intro k
    induction k with
    | zero => intro z _; rw [pow_zero, pow_zero, one_mulVec, one_mulVec]; exact Eqv.refl _
    | succ k ih =>
      intro z hz
      have e := ((nN.pow k).eqv (hN z hz)).trans (ih _ (nN'.1 z hz))
      rw [mulVec_mulVec _ (N ^ k) N, mulVec_mulVec _ (N' ^ k) N'] at e
      rw [pow_succ, pow_succ]
      exact e
  obtain ⟨k, hk⟩ := hx.2 t''
  refine ⟨k, ?_⟩
  have := (C.Bc y i).add_mem (hpow k x hx.1) ((nG g).2 _ hk)
  rwa [sub_add_cancel] at this

theorem ge_ev (hC : C.FamilyComplexHypotheses) (hinv : ∀ g, GalK D g → InvAt g y) (i : ℕ)
    (P : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) :
    ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y i, ev C y i P *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  have hR := pointCondition_of hC y
  induction P using FreeAlgebra.induction with
  | grade0 s =>
    intro x hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact (gs hR i).smul_mem s hx
  | grade1 x =>
    rw [ev_gen]
    cases x with
    | inl h =>
      exact fun z hz => ge_map hR (preservesCycles_of_chainMap hR (S := fun n i => C.opH n h i) (fun n => C.opHc n h) i)
        (fun t w hw => hY_opT_comm_on_cohomology hR h t hw) hz
    | inr g => exact fun z hz => ge_g hC hinv g.2 hz
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, ← mulVec_mulVec]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add, add_mulVec]
    exact (gs hR i).add_mem (ha x hx) (hb x hx)

theorem span_ev {i : ℕ} {m : DegreeSquareMatrix C y i} (hm : m ∈ Submodule.span L (Set.range fun h : H => C.hY y h i)) :
    ∃ P, ev C y i P = m := by
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨FreeAlgebra.ι L (Sum.inl h), ev_gen i _⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x z _ _ hx hz =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hz
    exact ⟨P + Q, map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    exact ⟨a • P, map_smul _ _ _⟩

variable {L' : Type} [Field L'] [Algebra L L']

theorem exists_ev_eq_Md_ev (i j : ℕ) (P' : FreeAlgebra L' (H ⊕ {g : AbsGaloisRat // GalK D g})) (π : L' →ₗ[L] L) :
    ∃ P, ev C y i P = MatrixDescendByForm y π (ev C (ext' L' y) i P') ∧ ev C y j P = MatrixDescendByForm y π (ev C (ext' L' y) j P') := by
  let M : Set (DegreeSquareMatrix C (ext' L' y) i × DegreeSquareMatrix C (ext' L' y) j) :=
    Set.range fun P => (MatrixExtendScalars y (ev C y i P), MatrixExtendScalars y (ev C y j P))
  have hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
    rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
    refine ⟨P * Q, Prod.ext ?_ ?_⟩
    · show MatrixExtendScalars y (ev C y i (P * Q)) = _
      rw [map_mul, Mu_mul]
      rfl
    · show MatrixExtendScalars y (ev C y j (P * Q)) = _
      rw [map_mul, Mu_mul]
      rfl
  have hmem : ((ev C (ext' L' y) i P', ev C (ext' L' y) j P') : _ × _) ∈ Submodule.span L' M := by
    induction P' using FreeAlgebra.induction with
    | grade0 s =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ s (x := ((1, 1) : DegreeSquareMatrix C (ext' L' y) i × DegreeSquareMatrix C (ext' L' y) j))
        (Submodule.subset_span ⟨1, by simp only [map_one, Mu_one]⟩)
    | grade1 x =>
      refine Submodule.subset_span ⟨FreeAlgebra.ι L x, ?_⟩
      simp only [ev_gen]
      cases x <;> rfl
    | mul a b ha hb =>
      rw [map_mul, map_mul]
      have h := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact hM u hu v hv
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
  have hfin : ∀ z ∈ Submodule.span L' M, ∀ a : L',
      ∃ P, ev C y i P = MatrixDescendByForm y π (a • z.1) ∧ ev C y j P = MatrixDescendByForm y π (a • z.2) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨P, rfl⟩ := hz
      intro a
      refine ⟨π a • P, ?_, ?_⟩ <;> rw [map_smul] <;> exact (Md_smul_Mu_eq_smul y π a _).symm
    | zero => exact fun a => ⟨0, by simp [Md_map_zero], by simp [Md_map_zero]⟩
    | add u v _ _ hu hv =>
      intro a
      obtain ⟨P, h1, h2⟩ := hu a
      obtain ⟨Q, h3, h4⟩ := hv a
      refine ⟨P + Q, ?_, ?_⟩
      · rw [map_add, h1, h3, Prod.fst_add, smul_add, Md_map_add]
      · rw [map_add, h2, h4, Prod.snd_add, smul_add, Md_map_add]
    | smul b u _ hu =>
      intro a
      obtain ⟨P, h1, h2⟩ := hu (a * b)
      exact ⟨P, by rw [h1, Prod.smul_fst, smul_smul], by rw [h2, Prod.smul_snd, smul_smul]⟩
  simpa using hfin _ hmem 1

end ArtinGaloisProofs.UnobstructedDescent
end

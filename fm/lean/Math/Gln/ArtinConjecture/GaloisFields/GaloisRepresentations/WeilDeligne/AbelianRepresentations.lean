import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.BoundedSums
set_option autoImplicit false
open LocalCorrespondence Polynomial
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem diagonal_isSemisimple (g : Fin n → ℂ) : Module.End.IsSemisimple (Matrix.diagonal g).mulVecLin := by
  classical
  set S := Finset.univ.image g
  set p : ℂ[X] := ∏ c ∈ S, (X - C c)
  have hsep : p.Separable := (separable_prod_X_sub_C_iff' (f := id) (s := S)).2 (fun a _ b _ h => h)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  apply (Pi.basisFun ℂ (Fin n)).ext
  intro i
  have hv : Module.End.HasEigenvector (Matrix.diagonal g).mulVecLin (g i) (Pi.basisFun ℂ (Fin n) i) := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
    · ext j; simp [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.single_apply]
      split_ifs with h <;> simp [h]
    · simp
  rw [Module.End.aeval_apply_of_hasEigenvector hv]
  have : p.eval (g i) = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem g (Finset.mem_univ i)) (sub_self _)
  simp [this]

theorem abel_fwd (V : WD x n) (hA : ArtinGalois.Par.Abel V) : ∃ μ : Fin n → x.W →* ℂˣ,
    (∀ i, IsOpen {w | μ i w = 1 ∨ deg w ≠ 0}) ∧ V.tr = fun w => ∑ i, (μ i w : ℂ) := by
  classical
  set f : x.W → Module.End ℂ (Fin n → ℂ) := fun w => (V.ρ w).mulVecLin
  have hcomm : Pairwise fun w w' => Commute (f w) (f w') := fun w w' _ => by
    show f w * f w' = f w' * f w
    simp only [f]
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hA w w']
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f hcomm
    (fun w => Module.End.iSup_maxGenEigenspace_eq_top (f w))
  have e : ∀ w μ, (f w).maxGenEigenspace μ = (f w).eigenspace μ := fun w μ =>
    (V.ss w).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  simp only [e] at htop
  set T : Set (Fin n → ℂ) := {v | ∃ χ : x.W → ℂ, ∀ w, V.ρ w *ᵥ v = χ w • v}
  have hT : Submodule.span ℂ T = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ => ?_
    intro v hv
    refine Submodule.subset_span ⟨χ, fun w => ?_⟩
    have := (Submodule.mem_iInf _).1 hv w
    rw [Module.End.mem_eigenspace_iff] at this
    exact this
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℂ T
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, hT])
  haveI : Fintype b := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  have hcard : Fintype.card b = n := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  have hχ : ∀ v : b, ∃ χ : x.W → ℂ, ∀ w, V.ρ w *ᵥ (v : Fin n → ℂ) = χ w • (v : Fin n → ℂ) := fun v => hbT v.2
  choose χ hχ using hχ
  have hne : ∀ v : b, (v : Fin n → ℂ) ≠ 0 := fun v => hli.ne_zero v
  have hmul : ∀ v w w', χ v (w * w') = χ v w * χ v w' := by
    intro v w w'
    have h1 := hχ v (w * w')
    rw [map_mul, ← Matrix.mulVec_mulVec, hχ v w', Matrix.mulVec_smul, hχ v w, smul_smul] at h1
    have := sub_eq_zero.2 h1
    rw [← sub_smul, smul_eq_zero] at this
    rcases this with h | h
    · rw [mul_comm]; exact (sub_eq_zero.1 h).symm
    · exact absurd h (hne v)
  have hone : ∀ v, χ v 1 = 1 := by
    intro v
    have h1 := hχ v 1
    rw [map_one, Matrix.one_mulVec] at h1
    have : (χ v 1 - 1) • (v : Fin n → ℂ) = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hne v)
  let μ' : b → x.W →* ℂ := fun v => { toFun := χ v, map_one' := hone v, map_mul' := hmul v }
  let μv : b → x.W →* ℂˣ := fun v => (μ' v).toHomUnits
  have hμv : ∀ v w, (μv v w : ℂ) = χ v w := fun v w => rfl
  let eq := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => μv (eq.symm i), fun i => ?_, ?_⟩
  · have h1 : IsOpen ((μv (eq.symm i)).ker : Set x.W) := by
      refine Subgroup.isOpen_mono (H₁ := V.ρ.ker) ?_ V.smooth
      intro w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      apply Units.ext
      rw [hμv, Units.val_one]
      have h2 := hχ (eq.symm i) w
      rw [hw, Matrix.one_mulVec] at h2
      have : (χ (eq.symm i) w - 1) • ((eq.symm i : b) : Fin n → ℂ) = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
      rcases smul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h (hne _)
    exact h1.union isOpen_deg_ne_zero
  · funext w
    simp only [WD.tr, hμv]
    rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℂ B]
    rw [Matrix.trace]
    rw [← Equiv.sum_comp eq.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    have hB : B (eq.symm i) = ((eq.symm i : b) : Fin n → ℂ) := by simp [B]
    rw [hB, hχ (eq.symm i) w, ← hB, LinearEquiv.map_smul, B.repr_self]
    simp

def diagρ (μ : Fin n → x.W →* ℂˣ) : x.W →* LocalCorrespondence.Mat n where
  toFun w := Matrix.diagonal fun i => (μ i w : ℂ)
  map_one' := by simp
  map_mul' w w' := by simp [Matrix.diagonal_mul_diagonal]

def diagonalWeilDeligneOfCharacters (μ : Fin n → x.W →* ℂˣ) (hμ : ∀ i, IsOpen {w | μ i w = 1 ∨ deg w ≠ 0}) : WD x n where
  ρ := diagρ μ
  N := 0
  smooth := by
    have hH : IsOpen (((⨅ i, (μ i).ker) ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) := by
      have : (((⨅ i, (μ i).ker) ⊓ (weilDegreeHom₁₃ x).ker : Subgroup x.W) : Set x.W) =
          (⋂ i, {w | μ i w = 1 ∨ deg w ≠ 0}) ∩ {w | deg w = 0} := by
        ext w
        simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_iInf, MonoidHom.mem_ker,
          Set.mem_iInter, Set.mem_setOf_eq, deg_eq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun i => Or.inl (h1 i), by simp [h2]⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun i => (h1 i).resolve_right (not_not.2 h2), by simpa using h2⟩
      rw [this]; exact (isOpen_iInter_of_finite hμ).inter isOpen_deg0
    refine Subgroup.isOpen_mono (H₂ := (diagρ μ).ker) (fun w hw => ?_) hH
    simp only [Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker] at hw
    simp [MonoidHom.mem_ker, diagρ, hw.1]
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := diagonal_isSemisimple _

theorem abelian_of_trace_eq_sum_characters (V : WD x n) (hW : ∀ (U : WD x n), V.tr = U.tr → ∃ g : GL (Fin n) ℂ, ∀ w, V.ρ w * g.val = g.val * U.ρ w)
    (μ : Fin n → x.W →* ℂˣ) (hμ : ∀ i, IsOpen {w | μ i w = 1 ∨ deg w ≠ 0})
    (htr : V.tr = fun w => ∑ i, (μ i w : ℂ)) : ArtinGalois.Par.Abel V := by
  obtain ⟨g, hg⟩ := hW (diagonalWeilDeligneOfCharacters μ hμ) (by
    rw [htr]; funext w; simp [WD.tr, diagonalWeilDeligneOfCharacters, diagρ, Matrix.trace_diagonal])
  have e1 : ∀ w, V.ρ w = g.val * (diagonalWeilDeligneOfCharacters μ hμ).ρ w * (g⁻¹).val := fun w => by
    rw [← hg w, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  intro w w'
  rw [e1 w, e1 w']
  have hc : (diagonalWeilDeligneOfCharacters μ hμ).ρ w * (diagonalWeilDeligneOfCharacters μ hμ).ρ w' = (diagonalWeilDeligneOfCharacters μ hμ).ρ w' * (diagonalWeilDeligneOfCharacters μ hμ).ρ w := by
    simp only [diagonalWeilDeligneOfCharacters, diagρ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul_diagonal, mul_comm]
  have e2 : ∀ A B : LocalCorrespondence.Mat n, g.val * A * (g⁻¹).val * (g.val * B * (g⁻¹).val) = g.val * (A * B) * (g⁻¹).val := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g⁻¹).val g.val, Units.inv_mul, Matrix.one_mul]
  rw [e2, e2, hc]

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist

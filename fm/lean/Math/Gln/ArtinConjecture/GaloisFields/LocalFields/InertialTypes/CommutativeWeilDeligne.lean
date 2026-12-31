import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorRestrictionLower
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteCharacterSum
open LocalCorrespondence

theorem isSumOfCharacters_of_comm {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n)
    (hA : ∀ w w', V.ρ w * V.ρ w' = V.ρ w' * V.ρ w) : ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters V := by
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
  let B' := B.reindex eq
  have hB' : ∀ i, B' i = ((eq.symm i : b) : Fin n → ℂ) := fun i => by simp [B', B]
  let Xm : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix B'
  letI : Invertible Xm := (Pi.basisFun ℂ (Fin n)).invertibleToMatrix B'
  have hX : ∀ r i, Xm r i = ((eq.symm i : b) : Fin n → ℂ) r := fun r i => by
    simp only [Xm, Module.Basis.toMatrix_apply, Pi.basisFun_repr, hB']
  refine ⟨fun i => μv (eq.symm i), unitOfInvertible Xm, fun w => ?_⟩
  show V.ρ w * Xm = Xm * _
  ext r i
  rw [Matrix.mul_diagonal, Matrix.mul_apply, hX, hμv]
  have h := congrFun (hχ (eq.symm i) w) r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [hX]
  rw [h, mul_comm]

end ArtinGaloisProofs.InertiaFiniteCharacterSum

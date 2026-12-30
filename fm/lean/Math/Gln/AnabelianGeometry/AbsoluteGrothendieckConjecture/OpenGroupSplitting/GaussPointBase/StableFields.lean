import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.Frame

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (P : gaussFieldModel p d)

theorem smul_mem_embeddedPadicComplex (σ : P.Cl.F.G) : ∀ x ∈ embeddedPadicComplex P, σ • x ∈ embeddedPadicComplex P := by
  rintro x ⟨y, rfl⟩
  rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  exact ⟨_, rfl⟩

theorem F_stable (σ : P.Cl.F.G) : ∀ x ∈ gaussPointClosedField P, σ • x ∈ gaussPointClosedField P :=
  fun x hx => gaussPointClosedField_le P ((gaussPointClosedField P).comap (MulSemiringAction.toRingHom _ _ σ))
    ((Subfield.isClosed_topologicalClosure _).preimage (gaussModel_continuous_smul P σ))
    (fun y hy => by
      obtain ⟨z, rfl⟩ := hy
      show σ • P.PadicComplexEmbeddingPart.io z ∈ gaussPointClosedField P
      rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
      exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
    (fun j => by
      show σ • gaussPointHomogeneousCoords P j ∈ gaussPointClosedField P
      rw [gaussPointHomogeneousCoords_fix]
      exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))) hx

theorem smul_rootOfUnity_eq_pow_cyclotomicChar (n : ℕ) (ζ : P.Cl.F.Cp) (hζ : ζ ^ (p ^ n) = 1) (σ : P.Cl.F.G) :
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (((inertiaCyclotomicChar p).comp P.PadicComplexEmbeddingPart.res σ : ℤ_[p]ˣ) : ℤ_[p])).val) := by
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hal : IsAlgebraic (embeddedPadicComplex P) ζ :=
    ⟨Polynomial.X ^ (p ^ n) - 1, Polynomial.X_pow_sub_C_ne_zero hpn 1, by simp [hζ]⟩
  obtain ⟨z, rfl⟩ := (RingHom.mem_fieldRange).1 (embeddedPadicComplex_alg P hal)
  have hz : z ^ (p ^ n) = 1 := injective_gaussPoint_io P (by rw [map_pow, map_one, hζ])
  rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant, inertiaCyclotomicChar_cyc n z hz, map_pow]
  rfl

theorem inertiaCyclotomicChar_res_eq_one_of_fixes (σ : P.Cl.F.G) (hσ : ∀ x ∈ gaussPointClosedField P, σ • x = x) :
    (inertiaCyclotomicChar p).comp P.PadicComplexEmbeddingPart.res σ = 1 :=
  inertiaCyclotomicChar_triv _ (res_smul_eq_of_fix_gaussPointClosedField P σ hσ)

theorem exists_algebraic_near_embeddedPadicComplex : ∀ x ∈ embeddedPadicComplex P, ∀ ε : ℝ, 0 < ε →
    ∃ y : P.Cl.F.Cp, IsAlgebraic (embeddedBaseField P) y ∧ ‖x - y‖ < ε := by
  rintro x ⟨z, rfl⟩ ε hε
  obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z ε hε
  exact ⟨P.PadicComplexEmbeddingPart.io y, isAlgebraic_embeddedBaseField_io P hy, by rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm]; exact hzy⟩

theorem gaussAffineCoord_ne_zero (i : Fin (d + 0)) : gaussAffineCoord P i ≠ 0 := fun h => by
  have := norm_gauss_ta_eq_one P i
  rw [← P.Cl.iH_norm] at this
  change P.Cl.iH (P.Ga.ta i) = 0 at h
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem y_monoC (Q : MvPolynomial (Fin (d + 0)) P.Cl.F.Cp) (hQ : ∀ I, Q.coeff I ∈ embeddedPadicComplex P) :
    ‖MvPolynomial.eval (gaussAffineCoord P) Q‖ = ⨆ I, ‖Q.coeff I‖ * ∏ i, ‖gaussAffineCoord P i‖ ^ (I i) := by
  simp only [gaussAffineCoord_norm, one_pow, Finset.prod_const_one, mul_one]
  exact norm_eval_gaussAffineCoord_eq_iSup P Q hQ

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.StableLatticeBasis

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem exists_matrix_lift_unitBall {m : ℕ} (U : Matrix (Fin m) (Fin m) F) (hU : ∀ i j, ‖U i j‖ ≤ 1) :
    ∃ A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F), U = A.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype :=
  ⟨Matrix.of fun i j => ⟨U i j, hU i j⟩, by ext i j; rfl⟩

theorem norm_charpoly_coeff_sub_le_aux {m : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (δ : F →+ F)
    (hL : ∀ f g : F, δ (f * g) = δ f * g + f * δ g) (hδ : ∀ f : F, ‖δ f‖ ≤ ε * ‖f‖)
    (T : (Fin m → F) →+ (Fin m → F)) (hT : ∀ (f : F) (v : Fin m → F), T (f • v) = δ f • v + f • T v)
    (b₁ b₂ : Module.Basis (Fin m) F (Fin m → F))
    (U₁ U₂ : Matrix (Fin m) (Fin m) F) (i₁ : ∀ i j, ‖U₁ i j‖ ≤ 1) (i₂ : ∀ i j, ‖U₂ i j‖ ≤ 1)
    (e₁ : ∀ j, T (b₁ j) = ∑ i, U₁ i j • b₁ i) (e₂ : ∀ j, T (b₂ j) = ∑ i, U₂ i j • b₂ i) (k : ℕ) :
    ‖U₁.charpoly.coeff k - U₂.charpoly.coeff k‖ ≤ ε := by
  obtain ⟨A₁, rfl⟩ := exists_matrix_lift_unitBall U₁ i₁
  obtain ⟨A₂, rfl⟩ := exists_matrix_lift_unitBall U₂ i₂
  obtain ⟨ε', rfl⟩ : ∃ ε' : NNReal, (ε' : ℝ) = ε := ⟨⟨ε, hε⟩, rfl⟩
  have key := AbsoluteGrothendieck.charpoly_mod_independent_of_smith_form (fun m g g' hg => AbsoluteGrothendieck.smith_normal_form_unitBall m g g' hg) ε' δ m T hL hδ hT
    b₁ b₂ A₁ A₂ e₁ e₂
  have hk := congrArg (fun p => Polynomial.coeff p k) key
  simp only [Polynomial.coeff_map] at hk
  rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map, ← map_sub]
  have h : A₁.charpoly.coeff k - A₂.charpoly.coeff k ∈ AbsoluteGrothendieck.unitBallNormLeIdeal F ε' := Ideal.Quotient.eq.mp hk
  exact h

theorem norm_charpoly_coeff_sub_le_of_two_bases {m : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (δ : F →+ F)
    (hL : ∀ f g : F, δ (f * g) = δ f * g + f * δ g) (hδ : ∀ f : F, ‖δ f‖ ≤ ε * ‖f‖)
    {V : Type} [AddCommGroup V] [Module F V] (T : V →+ V)
    (hT : ∀ (f : F) (v : V), T (f • v) = δ f • v + f • T v)
    (b₁ b₂ : Fin m → V) (h₁ : LinearIndependent F b₁) (h₂ : LinearIndependent F b₂)
    (hsp : Submodule.span F (Set.range b₂) = Submodule.span F (Set.range b₁))
    (U₁ U₂ : Matrix (Fin m) (Fin m) F) (i₁ : ∀ i j, ‖U₁ i j‖ ≤ 1) (i₂ : ∀ i j, ‖U₂ i j‖ ≤ 1)
    (e₁ : ∀ j, T (b₁ j) = ∑ i, U₁ i j • b₁ i) (e₂ : ∀ j, T (b₂ j) = ∑ i, U₂ i j • b₂ i) (k : ℕ) :
    ‖U₁.charpoly.coeff k - U₂.charpoly.coeff k‖ ≤ ε := by
  have hTW : ∀ v ∈ Submodule.span F (Set.range b₁), T v ∈ Submodule.span F (Set.range b₁) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j, rfl⟩ := h
      rw [e₁]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a v hv' hv =>
      rw [hT]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv') (Submodule.smul_mem _ _ hv)
  let TW : Submodule.span F (Set.range b₁) →+ Submodule.span F (Set.range b₁) :=
    { toFun := fun v => ⟨T v, hTW v v.2⟩
      map_zero' := by ext1; simp
      map_add' := fun v w => by ext1; simp }
  have hTWc : ∀ v, (TW v : V) = T v := fun v => rfl
  obtain ⟨B₁, hB₁⟩ : ∃ B : Module.Basis (Fin m) F (Submodule.span F (Set.range b₁)),
      ∀ j, (B j : V) = b₁ j := ⟨Module.Basis.span h₁, fun j => by rw [Module.Basis.span_apply]⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : Module.Basis (Fin m) F (Submodule.span F (Set.range b₁)),
      ∀ j, (B j : V) = b₂ j := by
    rw [← hsp]
    exact ⟨Module.Basis.span h₂, fun j => by rw [Module.Basis.span_apply]⟩
  set φ := B₁.equivFun
  let U' : (Fin m → F) →+ (Fin m → F) :=
    (φ.toLinearMap.toAddMonoidHom.comp TW).comp φ.symm.toLinearMap.toAddMonoidHom
  have hU' : ∀ z, U' z = φ (TW (φ.symm z)) := fun z => rfl
  have hUV : ∀ (f : F) v, TW (f • v) = δ f • v + f • TW v := by
    intro f v
    ext1
    exact hT f v
  have hU : ∀ (f : F) (z : Fin m → F), U' (f • z) = δ f • z + f • U' z := by
    intro f z
    rw [hU', hU', map_smul, hUV, map_add, map_smul, map_smul, φ.apply_symm_apply]
  have hst : ∀ (b : Fin m → V) (B : Module.Basis (Fin m) F (Submodule.span F (Set.range b₁)))
      (U : Matrix (Fin m) (Fin m) F), (∀ j, (B j : V) = b j) → (∀ j, T (b j) = ∑ i, U i j • b i) →
      ∀ j, U' (B.map φ j) = ∑ i, U i j • B.map φ i := by
    intro b B U hB hb j
    simp only [Module.Basis.map_apply]
    rw [hU', φ.symm_apply_apply]
    have e1 : TW (B j) = ∑ i, U i j • B i := by
      ext1
      simp only [hTWc, Submodule.coe_sum, Submodule.coe_smul, hB]
      exact hb j
    rw [e1, map_sum]
    simp only [map_smul]
  exact norm_charpoly_coeff_sub_le_aux ε hε δ hL hδ U' hU (B₁.map φ) (B₂.map φ) U₁ U₂ i₁ i₂ (hst b₁ B₁ U₁ hB₁ e₁)
    (hst b₂ B₂ U₂ hB₂ e₂) k

end
end AbsoluteGrothendieck.DifferentialModuleFamily

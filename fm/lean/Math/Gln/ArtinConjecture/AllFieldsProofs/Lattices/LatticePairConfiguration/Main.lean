import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticePairConfiguration.SupportCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (Induces)
open ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
open scoped Classical

theorem ArtinAllFieldsProofs.Z.X.headCfg_holds : ArtinAllFieldsProofs.Z.X.HeadCfg := by
  unfold ArtinAllFieldsProofs.Z.X.HeadCfg
  intro p _ ι E _ _ ιE hs X hX K _ _ _ n _ _ B a a'
  obtain ⟨w₁, h₁, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι (ComplexEmbedding.conjugate ιE)
  obtain ⟨w₂, h₂, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι ιE
  let inc : ↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a') →* GL (Fin 1) K × GL (Fin 1) K :=
    ((MatrixCoordinates₂.stab a).subtype).prodMap ((MatrixCoordinates₂.stab a').subtype)
  let act : MulAction (↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a')) (GL (Fin 1) K × GL (Fin 1) K) := MulAction.compHom _ inc
  obtain ⟨D, D0, hD⟩ := rho_bounded B a a'
  let G : ArtinSoluble.Z.K.Config E n :=
    { Γ := ↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a')
      ρ := B.ρ.comp inc
      bounded := ⟨D, D0, fun γ => hD γ.1.1 γ.2.1 γ.1.2 γ.2.2⟩
      w₁ := w₁
      Z := sphereCompactOpen B.b ((ent a)⁻¹ * ent a') w₁
      Z_smul := fun γ => rho_mulVec_sph B γ.1.2 γ.2.2 _ _
      Z_zero := zero_not_mem_sph B.b _ (exists_over _ h₁)
      w₂ := w₂
      Y := sphereCompactOpen B.d ((ent a')⁻¹ * ent a) w₂
      Y_smul := fun γ => rho_vecMul_sph B γ.1.2 γ.2.2 _ _
      Y_zero := zero_not_mem_sph B.d _ (exists_over _ h₂)
      V := GL (Fin 1) K × GL (Fin 1) K
      act := act
      free := fun γ v h => by
        have h' : inc γ * v = v := h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst (mul_eq_right.1 h'))) (Subtype.ext (congrArg Prod.snd (mul_eq_right.1 h')))
      E := fun _ => ⊥
      E_smul := fun γ v x hx => by simp only [Submodule.mem_bot] at hx ⊢; simp [hx]
      E_miss := fun v x hx => by
        have hx0 : x ≠ 0 := fun e => zero_not_mem_sph B.b _ (exists_over _ h₁) (e ▸ hx)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
        refine ⟨Pi.single i 1, fun b hb => by simp [(Submodule.mem_bot E).1 hb], ?_⟩
        simpa [dotProduct, Pi.single_apply, apply_ite (algebraMap E (w₁.adicCompletion E))] using hi }
  refine ⟨G, Equiv.refl _, MulEquiv.refl _, ?_, ⟨fun g x => rfl, fun g => rfl, h₁, h₂, supp_iff hs h₁ h₂ B a a'⟩⟩
  obtain ⟨rfl, hΦ, -⟩ := hX
  refine ⟨?_, ?_, places_ne hs h₁ h₂⟩
  · rintro ⟨σ, hσ, h⟩
    rw [hΦ, Finset.mem_singleton] at hσ
    exact places_ne hs h₁ h₂ (induces_unique (ι := X.ι) h (hσ ▸ h₂))
  · intro σ hσ h
    rw [hΦ, Finset.mem_singleton] at hσ
    rcases emb_cases hs h₁ h₂ σ with e | e
    · exact hσ e
    · exact places_ne hs h₁ h₂ (induces_unique h₁ (e ▸ h))

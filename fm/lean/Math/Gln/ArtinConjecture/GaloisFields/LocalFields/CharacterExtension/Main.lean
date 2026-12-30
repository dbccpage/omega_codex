import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterExtension.CompositeExtension
set_option autoImplicit false
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
noncomputable section

theorem ArtinGalois.CharacterRestrictionTraces.charExtD_holds : ArtinGalois.CharacterRestrictionTraces.CharExtD := by
  unfold ArtinGalois.CharacterRestrictionTraces.CharExtD
  intro hD
  unfold ArtinGalois.CharacterRestrictionTraces.CharExt
  intro F L _ _ h hfd hgal u hu E E' _ _ hFE hEE' hE'L w w' e₁ e₂ h1 h2 α hαo hα
  obtain ⟨hw, he₁⟩ := h1
  obtain ⟨hw', he₂⟩ := h2
  have hFE' : F ≤ E' := hFE.trans hEE'
  let e₃ := ArtinGaloisProofs.charExt.ecomp e₁ e₂
  have he₃ := ArtinGaloisProofs.charExt.comp_over hFE hEE' he₁ he₂
  have hw₃ := ArtinGaloisProofs.charExt.under_comp hFE hEE' hw hw'
  obtain ⟨i', hi'⟩ := ArtinGaloisProofs.e_loc3.over_ex w'
  let i : Qb →+* (lf u).Kb := e₃.b.symm.toRingHom.comp i'
  have hii' : ∀ z, i' z = e₃.b (i z) := fun z => (e₃.b.apply_symm_apply _).symm
  have hi : RegularReciprocity.St.Over u i := fun a => by
    show e₃.b.symm (i' (a : Qb)) = _
    rw [RingEquiv.symm_apply_eq, e₃.comm, he₃ a]
    exact hi' ⟨a, hFE' a.2⟩
  have key : ∀ (g : (lf u).W) (γ : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i g γ → γ ∈ Gal E' → g ∈ ArtinGaloisProofs.charExt.WeilGroupImage e₃ :=
    fun g γ hg hγ => ArtinGalois.CharacterRestrictionTraces.lift_holds F E' hFE' u w' hw₃ i i' e₃ hi hi' he₃ hii' g γ hg hγ
  have hab : ∀ a b : (lf u).W, a * b * a⁻¹ * b⁻¹ ∈ ArtinGaloisProofs.charExt.WeilGroupImage e₃ := by
    intro a b
    obtain ⟨γ, hγ, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi a
    obtain ⟨δ, hδ, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi b
    refine key _ (γ * δ * γ⁻¹ * δ⁻¹) (ArtinGaloisProofs.charExt.img_mul (ArtinGaloisProofs.charExt.img_mul (ArtinGaloisProofs.charExt.img_mul hγ hδ)
      (ArtinGaloisProofs.charExt.img_inv hγ)) (ArtinGaloisProofs.charExt.img_inv hδ)) ?_
    have hL := hD F L h hfd hgal u hu i hi a b γ δ hγ hδ
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hL ⊢
    intro y hy
    exact hL y (hE'L hy)
  let R : Subgroup ((lf w).W × (lf u).W) :=
    { carrier := {p | e₁.Im p.1 p.2}
      mul_mem' := fun ha hb => ArtinGaloisProofs.charExt.im_mul ha hb
      one_mem' := ArtinGaloisProofs.charExt.im_one e₁
      inv_mem' := fun ha => ArtinGaloisProofs.charExt.im_inv ha }
  obtain ⟨χ, hχN, hχ⟩ := ArtinGaloisProofs.charExt.ext_char (ArtinGaloisProofs.charExt.WeilGroupImage e₃) hab ((MonoidHom.snd _ _).comp R.subtype)
    (α.comp ((MonoidHom.fst _ _).comp R.subtype)) (fun r hr => by
      obtain ⟨g'', hg''⟩ : ∃ g'', e₃.Im g'' r.1.2 := hr
      exact hα g'' r.1.1 (ArtinGaloisProofs.charExt.im_desc hg'' r.2))
  refine ⟨χ, ?_, fun g' g hg => (hχ ⟨(g', g), hg⟩).symm⟩
  obtain ⟨θ, hE'⟩ := ArtinGaloisProofs.charExt.prim E'
  let t : (lf u).Kb := i θ
  let M : IntermediateField (lf u).K (lf u).Kb := IntermediateField.adjoin (lf u).K {t}
  have : FiniteDimensional (lf u).K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral t)
  let π₀ : (lf u).W →* ((lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb) := (MonoidHom.fst _ _).comp (lf u).W.subtype
  let U : Subgroup (lf u).W := M.fixingSubgroup.comap π₀
  have hUo : IsOpen (U : Set (lf u).W) :=
    M.fixingSubgroup_isOpen.preimage (continuous_fst.comp continuous_subtype_val)
  have hUN : U ≤ χ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply hχN
    obtain ⟨γ, hγ, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi g
    apply key g γ hγ
    have ht : g.1.1 t = t :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg t (IntermediateField.mem_adjoin_simple_self _ _)
    have hθγ : γ θ = θ := i.injective (by rw [hγ]; exact ht)
    have hext := IntermediateField.algHom_ext_of_eq_adjoin ℚ hE' (φ₁ := γ.toAlgHom.comp E'.val) (φ₂ := E'.val)
      (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hθγ)
    rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact congrArg (fun φ => φ ⟨y, hy⟩) hext
  exact Subgroup.isOpen_mono hUN hUo

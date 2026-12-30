import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.ClosedComplement

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (O : Place (Qb p) T.KK)
variable {s : ℕ → T.KK}

theorem exists_section_mem_sectionComplementSet (hs : ∀ k, s k ≠ 0) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hex : ∀ σ ∈ G3, ∃ e : T.E, spP T O s e ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = σ)
    (huq : ∀ e : T.E, spP T O s e → (e : GroupCrossedProduct A).right = 1 → e = 1) :
    ∃ sec : G3 →* GroupCrossedProduct A, Continuous sec ∧ (∀ σ : G3, ((GroupCrossedProduct.rightHom (sec σ) : A.G1) : padicAbsGaloisGroup p) = σ) ∧
      ∀ σ : G3, sec σ ∈ sectionComplementSet T O s := by
  let gr : GroupCrossedProduct A → padicAbsGaloisGroup p := fun g => ((g.right : A.G1) : padicAbsGaloisGroup p)
  have hgr : Continuous gr := continuous_subtype_val.comp GroupCrossedProduct.continuous_right
  let K : Set (GroupCrossedProduct A) := sectionComplementSet T O s ∩ gr ⁻¹' (G3 : Set (padicAbsGaloisGroup p))
  have hKc : IsClosed K := (isClosed_sectionComplementSet T O).inter ((G3.isClosed_of_isOpen hG3).preimage hgr)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  let f : K → G3 := fun g => ⟨gr g.1, g.2.2⟩
  have hfc : Continuous f := (hgr.comp continuous_subtype_val).subtype_mk _
  have hinj : ∀ g g' : GroupCrossedProduct A, g ∈ sectionComplementSet T O s → g' ∈ sectionComplementSet T O s → gr g = gr g' → g = g' :=
    fun g g' hg hg' h => eq_of_right_eq_of_mem_sectionComplementSet T O hs huq hg hg' (Subtype.ext h)
  have hbij : Function.Bijective f := by
    refine ⟨fun g g' h => Subtype.ext (hinj _ _ g.2.1 g'.2.1 (congrArg (Subtype.val : G3 → padicAbsGaloisGroup p) h)), fun σ => ?_⟩
    obtain ⟨e, he, her⟩ := hex σ σ.2
    exact ⟨⟨e, ⟨e.2, he⟩, by simp only [Set.mem_preimage, gr, her]; exact σ.2⟩, Subtype.ext her⟩
  let h := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  have hr : ∀ σ : G3, gr ((h.symm σ : K) : GroupCrossedProduct A) = σ := fun σ => by
    have : f (h.symm σ) = σ := (Equiv.ofBijective f hbij).apply_symm_apply σ
    exact congrArg (Subtype.val : G3 → padicAbsGaloisGroup p) this
  have hm : ∀ σ : G3, ((h.symm σ : K) : GroupCrossedProduct A) ∈ sectionComplementSet T O s := fun σ => (h.symm σ).2.1
  let sec : G3 →* GroupCrossedProduct A :=
    { toFun := fun σ => ((h.symm σ : K) : GroupCrossedProduct A)
      map_one' := hinj _ _ (hm 1) (one_mem_sectionComplementSet T O hs) (by rw [hr]; rfl)
      map_mul' := fun σ τ => hinj _ _ (hm _) (mul_mem_sectionComplementSet T O hs (hm σ) (hm τ)) (by
        rw [hr]
        change _ = gr _ * gr _
        rw [hr, hr]; rfl) }
  exact ⟨sec, continuous_subtype_val.comp h.symm.continuous, fun σ => hr σ, hm⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection

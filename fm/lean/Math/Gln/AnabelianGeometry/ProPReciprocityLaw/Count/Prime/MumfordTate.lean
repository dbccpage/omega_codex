import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.Closure
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.ThetaPoint
import Gln.AbelianVarieties.MumfordTate.ThetaModels.MumfordTateFromCore

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Prime
open Filter Matrix Forms.Siegel Forms.Siegel.Galois Motives.Adelic

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] (κ : ℂ ≃+* ℂ_[l]) (κ' : ℂ ≃+* ℂ_[l'])

theorem IsAction.exists_ideal (core : MumfordTateTateForms.CoreGen) {Ω : Mat g ℂ} {ρ} (h : IsAction Ω ρ) (hg : 0 < g) :
    ∃ I : Set (MvPolynomial (Fin (g + g) × Fin (g + g)) ℚ), ∀ (l : ℕ) [Fact l.Prime],
      letI x σ (s : Fin (g + g) × Fin (g + g)) : ℚ_[l] := toPadic l (ofForms (ρ σ) s.1 s.2)
      (∀ Q, (∀ᶠ σ in numberGalois, MvPolynomial.eval (x σ) Q = 0) →
        Q ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ ℚ_[l]) '' I)) ∧
      ∀ᶠ σ in numberGalois, ∀ Q ∈ I, (Q.map (algebraMap ℚ ℚ_[l])).eval (x σ) = 0 := by
  obtain ⟨z, hz⟩ := h.exists_pt hg
  refine ⟨MumfordTateTateForms.MumfordTateVanishingIdeal (MumfordTateTateForms.FrameComplexStructure₅ z.k), fun l _ => ?_⟩
  obtain ⟨K, hK, group⟩ := MumfordTateTateForms.Pt.group (fun g y => y.tensorAll (MumfordTateTateForms.facts g) (MumfordTateTateForms.Pt.ratAll core)
    fun _ _ => MumfordTateTateForms.special_pt (MumfordTateTateForms.gt_pos y)) (fun _ => MumfordTateTateForms.Pt.htValue) z z.hasConj l
  simp only [hz, forall_eq] at group
  refine ⟨fun Q hQ => ?_, ?_⟩
  · obtain ⟨L, _, hL⟩ := eventually_iff_numberField.1 hQ
    exact (group (K ⊔ L) inferInstance le_sup_left Q).2 fun γ hγ =>
      hL γ.toRingEquiv fun x hx => hγ x (le_sup_right (a := K) hx)
  · filter_upwards [eventually_iff_numberField.2 ⟨K, hK, fun _ => id⟩,
      eventually_iff_numberField.2 ⟨z.K, z.fin, fun _ => id⟩] with σ hσ hσ' Q hQ
    exact (group K hK le_rfl _).1 (Ideal.subset_span ⟨Q, hQ, rfl⟩) { σ with commutes' x := hσ' x x.2 } hσ

def component : ProfiniteIntegerRing →+* ℂ :=
  (κ.symm.toRingHom.comp (algebraMap ℚ_[l] ℂ_[l])).comp (PadicInt.Coe.ringHom.comp (toPadic l))

theorem IsAction.specialises (core : MumfordTateTateForms.CoreGen) {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
    {ρ} (h : IsAction Ω ρ) :
    Specialises ℂ numberGalois (fun σ => (ρ σ).map (component κ)) fun σ => (ρ σ).map (component κ') := by
  cases isEmpty_or_nonempty n
  · exact .of_forall fun σ P _ h => (congrArg P (Subsingleton.elim _ _)).trans (apply_one_of_eventually h)
  let f := Fintype.equivFin n
  obtain ⟨I, hI⟩ := (h.reindex f).exists_ideal core Fintype.card_pos
  let L := ((reindexAlgEquiv ℂ ℂ (f.sumCongr f)).trans ofForms).toLinearEquiv ≪≫ₗ (ofLinearEquiv ℂ).symm ≪≫ₗ
    (LinearEquiv.curry ℂ ℂ _ _).symm
  have key (c : ProfiniteIntegerRing →+* ℂ) (u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing) :
      L.symm (fun s => c (ofForms (u.reindex (f.sumCongr f) (f.sumCongr f)) s.1 s.2)) = u.map c :=
    L.symm_apply_eq.2 (funext fun s => congrFun₂ (ofForms_map c _) s.1 s.2)
  exact (specialises_of_ideal (κ.symm.toRingHom.comp (algebraMap _ _))
    (κ'.symm.toRingHom.comp (algebraMap _ _)) (hI l).1 (hI l').2).map L.symm.toLinearMap
    (.of_forall fun _ => key (component κ) _) (.of_forall fun _ => key (component κ') _)

def betti : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ProfiniteIntegerRing →+* Mat (g + g) ℂ :=
  ofForms.toRingEquiv.toRingHom.comp (component κ).mapMatrix

theorem IsAction.specialises_pair (core : MumfordTateTateForms.CoreGen) {Ω Ω' : Mat g ℂ} {ρ ρ'} (h : IsAction Ω ρ)
    (h' : IsAction Ω' ρ') : Specialises ℂ numberGalois (fun σ => (betti κ (ρ σ), betti κ (ρ' σ)))
      fun σ => (betti κ' (ρ σ), betti κ' (ρ' σ)) := by
  let L (i : Fin g → Fin g ⊕ Fin g) : Matrix _ _ ℂ →ₗ[ℂ] Mat (g + g) ℂ := ofForms.toLinearMap ∘ₗ
    ⟨⟨(·.submatrix (Sum.map i i) (Sum.map i i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ((h.sum h').specialises κ κ' core).map ((L .inl).prod (L .inr)) ?_ ?_ <;>
    refine .of_forall fun σ => Prod.ext (congrArg ofForms ?_) (congrArg ofForms ?_) <;>
    ext (i | i) (j | j) <;> rfl

end MainClauses.AnabelianReciprocity.ProP.Count.Prime

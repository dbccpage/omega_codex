import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.InducedRepresentation
set_option autoImplicit false
open scoped NumberField Pointwise Matrix
open DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem irr_one (Mf : Fld) (ψ : Rep p 1) : RegularReciprocity.St.Irr Mf ψ := by
  intro V _
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have h0 : v 0 ≠ 0 := fun h => hv0 (funext fun k => by rw [Subsingleton.elim k 0]; exact h)
    rw [eq_top_iff]
    intro w _
    have : w = (w 0 / v 0) • v := by
      funext k
      rw [Subsingleton.elim k 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    rw [this]
    exact V.smul_mem _ hv

theorem gal_anti' {K L : Fld} (h : K ≤ L) {g : AbsGaloisRat} (hg : g ∈ Gal L) : g ∈ Gal K :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem unr_irr {K kf Mf : Fld} (fdK : RegularReciprocity.IsFiniteOverRat K) (fdkf : RegularReciprocity.IsFiniteOverRat kf) (fdM : RegularReciprocity.IsFiniteOverRat Mf) (hKk : K ≤ kf)
    (hkM : kf ≤ Mf) (hst : ∀ g ∈ Gal kf, ∀ x ∈ Mf, g x ∈ Mf) {r : Rep p p} (hrep : IsRep K r) {ψ : Rep p 1}
    {s : Fin p → AbsGaloisRat} (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) (hiso : RegularReciprocity.St.Iso kf r (IndRep s Mf ψ))
    (b κ : ℕ) (hp : p = 2 * b + 1) (hκ : 0 < κ) (hstep : HasStepHodgeTateWeights K b κ r) (j : Qb →+* Ql p) :
    RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r ∧ RegularReciprocity.St.Irr K r := by
  have B := RegularReciprocity.basic
  have H := RegularReciprocity.hodge
  have opsK := (B.ops p p K r fdK hrep).2.2.2.2.2 kf fdkf hKk
  have hrepkf : IsRep kf r := opsK.1
  have hIR : IsRep kf (IndRep s Mf ψ) := ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep fdM hψ cos
  have hInd := (B.ind p 1 kf Mf (Fin p) s ψ fdM hkM hψ).2 p (IndRep s Mf ψ) hIR (isInd_indRep hψ cos)
  have isoR := (B.ops p p kf r fdkf hrepkf).2.2.2.2.1 (IndRep s Mf ψ) hiso
  have isoI := (B.ops p p kf (IndRep s Mf ψ) fdkf hIR).2.2.2.2.1 r isoR.2.1
  have hu : RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r := opsK.2.2.2.mpr (isoI.2.2.2.2.2.1 (hInd.2.2.2.1.1 (character_unramified_almost_everywhere fdM hψ)))
  refine ⟨hu, opsK.2.1 (isoI.2.2.1 ((hInd.2.2.2.2.2.1 Nat.one_pos hst (irr_one Mf ψ)).2 ?_))⟩
  intro i i' htr
  by_contra hne
  set μ : RegularReciprocity.HTw p := fun _ => stepWeights b κ with hμ
  have geoK : RegularReciprocity.Geo .dR K μ r := (RegularReciprocity.regGeom_iff.1 (regGeom b κ hp hκ hrep hu hstep)).1
  have geoM : RegularReciprocity.Geo .dR Mf μ r := H.res p p .dR K Mf μ r fdM (hKk.trans hkM) geoK
  have isoM : RegularReciprocity.St.Iso Mf r (IndRep s Mf ψ) := by
    obtain ⟨X, hX⟩ := hiso
    exact ⟨X, fun g hg => hX g (gal_anti' hkM hg)⟩
  have geoI : RegularReciprocity.Geo .dR Mf μ (IndRep s Mf ψ) := H.iso p p .dR Mf μ r _ fdM isoM geoM
  have hconj : ∀ (i : Fin p), ∀ g ∈ Gal Mf, g ∈ Gal kf ∧ (s i)⁻¹ * g * s i ∈ Gal Mf := by
    intro i g hg
    refine ⟨gal_anti' hkM hg, ?_⟩
    unfold Gal at hg ⊢
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro x hx
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ (hst _ (cos.1 i) x hx)]
    simp
  have hsum := hInd.2.2.1 (Gal Mf) hconj
  obtain ⟨ν, hν⟩ := H.subD p p Mf (Fin p) (fun _ => 1) μ (IndRep s Mf ψ) (fun i => RegularReciprocity.conjugateRep (s i) ψ) fdM hsum geoI
  have geoS := H.sum p p .dR Mf (Fin p) (fun _ => 1) ν (IndRep s Mf ψ) _ fdM hsum hν
  have heq := (H.uniq p p .dR .dR Mf μ _ (IndRep s Mf ψ) fdM geoI geoS).1
  have hrepeq : ∀ g ∈ Gal Mf, RegularReciprocity.conjugateRep (s i) ψ g = RegularReciprocity.conjugateRep (s i') ψ g := by
    intro g hg
    have t := htr g hg
    simp only [RegularReciprocity.trc, Matrix.trace_fin_one] at t
    apply Units.ext
    ext a c
    rw [Subsingleton.elim a 0, Subsingleton.elim c 0]
    exact t
  have isoii : RegularReciprocity.St.Iso Mf (RegularReciprocity.conjugateRep (s i) ψ) (RegularReciprocity.conjugateRep (s i') ψ) :=
    ⟨1, fun g hg => by rw [hrepeq g hg]; simp⟩
  have g1 := H.iso p 1 .dR Mf (ν i) _ _ fdM isoii (hν i)
  have hνeq := (H.uniq p 1 .dR .dR Mf (ν i) (ν i') _ fdM g1 (hν i')).1
  have hnd : (∑ k, ν k j).Nodup := by
    have := congrFun heq j
    simp only [hμ] at this
    rw [← this]
    exact stepW_nodup b κ hκ
  have disj := RegularReciprocity.ConjugateIrreducibilityLemmas.nodup_sum_disj (fun k => ν k j) hnd i i' hne
  have hc : (ν i j).card = 1 := (hν i).card j
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hc]; exact Nat.one_pos)
  have hx' : x ∈ ν i' j := by rw [← hνeq]; exact hx
  exact Multiset.disjoint_left.1 disj hx hx'

end ArtinGaloisProofs.StepWeightsRepresentation

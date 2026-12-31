import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBoundReduction.Orbits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Xr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.PointsSpecialisationsForms.Dx Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem etaComponentsExtensionBound_of_singleField_atEveryPrime (hC : InCAtEveryPrime p) (h2 : singleFieldEtaBound p) : OldEtaComponentsExtensionBound p := by
  intro N
  obtain ⟨c, hc⟩ := h2 N
  refine ⟨c, fun g g' h h' k G G' ι φ π W W' W'' P P' hn hio hθ hπ hW hN hP hPa hW'' hle hW' hN' hP' hPa' i j => ?_⟩
  have hmul : ∀ τ τ', π (τ * τ') = π τ * π τ' := fun τ τ' => Subtype.ext (RingEquiv.ext fun a => φ.injective (by
    change _ = φ ((π τ).1 ((π τ').1 a))
    rw [hπ, hπ, hπ]; rfl))
  let π' : G'.De →* G.De := MonoidHom.mk' π hmul
  have hG := ((hC.hyn g g' h G G' 1 (fun l k => if l = ι k then 1 else 0) φ hn (fun a => (hio a).trans (congrArg G'.io (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) a).symm))
    fun k => by rw [hθ, Finset.sum_eq_single (ι k) (fun l _ hl => by simp [hl]) (by simp)]; simp).2 π hπ P hP).1
  refine hc g' h h' k G' (W.comap π') W' W'' (fun τ => P (π τ)) P'
    (gaussField_ev_comap G G' φ (map_mem_FF_of_isometric G G' ι φ hn hio hθ) π hπ hW) ?_ hG
    (fun σ hσ τ hτ => by simp only [hmul]; exact hPa _ hσ _ hτ) hW'' hle hW' hN' hP' hPa' i _
  rw [Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_right le_top (by
    rw [Subgroup.relIndex_top_right]; exact (hC.fld.1 g G W hW).1)).trans (by rwa [Subgroup.relIndex_top_right])

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Xr

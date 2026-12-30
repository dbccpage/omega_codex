import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducedIsomorphism.IrreducibleInduced
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.LocalInductionIsomorphism

theorem shift_zero {l : SymmetricPowerDeduction.Loc} (φ : l.Par) : SymmetricPowerDeduction.Loc.shift 0 φ = φ := by
  simp [SymmetricPowerDeduction.Loc.shift]

theorem local_iso (hS : ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.SmallLoc) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {k : Type} [Field k] [NumberField k] {r : ℕ} (l : UnitaryConverseTheorem.Lev r) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i)))
    (hu : ∀ i, (ρ i).Unitary) (hm : ∀ i, 0 < l.m i) (v : RamanujanSelberg.Pl k) (hg : ∀ i, ((ρ i).loc v).Good)
    (z : Fin l.β.r → ℂ) (hz : ∀ i, (z i).re = 0) (σ' : LocalCorrespondence.Irr (lf v) r) (U : ∀ i, LocalCorrespondence.WD (lf v) (l.m i))
    (hsum : LocalCorrespondence.WD.IsSum U (fun _ => 0) (rec _ r σ'))
    (hU : ∀ i (τ : LocalCorrespondence.Irr (lf v) (l.m i)), AutomorphicRepresentationsGL.IsIsomorphicRep (⟨τ.V, τ.π⟩ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (l.m i)) v))
      (((ρ i).loc v).tw (z i)) → LocalCorrespondence.WD.Iso (rec _ _ τ) (U i)) :
    ∃ Λ : (AutomorphicComparison.GLv (Fin r) v → ⨂[ℂ] i, (AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)).Y) →ₗ[ℂ] σ'.V,
      (∀ F ∈ l.I ρ z v, ∀ h : (lf v).G r, Λ (SymplecticTransfer.rt h F) = σ'.π h (Λ F)) ∧
      ∀ F ∈ l.I ρ z v, Λ F = 0 → F = 0 := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf v)
  have Wl := LocalCoefficients.wlf
  have Lp := LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  let πv : ∀ i, Rp (GLv (l.β.B i) v) := fun i => AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)
  have gv : ∀ i, (πv i).Good := fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (hg i)
  have gP : ∀ i, (AutomorphicRepresentationsGL.Ld.pull M.c (πv i)).Good := fun i => M.tp.good (gv i)
  have hrecP : ∀ i, AutomorphicRepresentationsGL.rec' M.pt (l.β.B i) ((AutomorphicRepresentationsGL.Ld.pull M.c (πv i)).tw (z i)) =
      AutomorphicRepresentationsGL.Lc.twP (z i) (AutomorphicRepresentationsGL.rec' M.pt (Fin (l.m i)) (AutomorphicRepresentationsGL.Ld.pull M.c ((ρ i).loc v))) := by
    intro i
    rw [AutomorphicRepresentationsGL.Lc.rec_tw Wl Lp (gP i)]
    show AutomorphicRepresentationsGL.Lc.twP (z i) (AutomorphicRepresentationsGL.rec' M.pt (l.β.B i) (AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (l.e i).toEquiv ((ρ i).loc v)))) = _
    rw [pull_reidx, AutomorphicRepresentationsGL.Lc.rec_reidx Lp _ (M.tp.good (hg i))]
  have hunl : SymmetricPowerDeduction.Loc.Unlinked (∑ i, AutomorphicRepresentationsGL.rec' M.pt (l.β.B i) ((AutomorphicRepresentationsGL.Ld.pull M.c (πv i)).tw (z i))) := by
    apply SolubleTowers.SmallParameters.unl
    intro b hb
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hb
    rw [hrecP i] at hi
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hi
    have := hS k (l.m i) (ρ i) v M (hm i) (hu i) b' hb'
    simpa [AutomorphicRepresentationsGL.Lc.tw1, hz i] using this
  obtain ⟨hne, hirr, hq⟩ := AutomorphicRepresentationsGL.Lc.zelevinsky Wl Lp l.β (fun i => AutomorphicRepresentationsGL.Ld.pull M.c (πv i)) z gP hunl
  have hne' : ParabolicInducedSpace l.β πv z ≠ ⊥ := ne_back M.tp hne
  have hirr' := irr_back M.tp hirr
  have hgood : (rep l.β πv z).Good := good_of hne' hirr'
  let σI : LocalCorrespondence.Irr (lf v) r := irrOf hne' hirr'
  have eqI := hq _ (M.tp.good hgood) (quo_pull M.tp)
  have hMOD := LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε rec hL (lf v) M
  have gτ : ∀ i, (((ρ i).loc v).tw (z i)).Good := fun i => by
    have := M.tp.symm.good (AutomorphicRepresentationsGL.Lc.good_tw (M.tp.good (hg i)) (z i))
    rw [← pull_tw M.tp, ArtinGaloisProofs.PrincipalSeriesConstituent.pp] at this
    exact this
  let τ : ∀ i, LocalCorrespondence.Irr (lf v) (l.m i) := fun i => irrG _ (gτ i)
  have e1 : M.par (rec _ r σI) = ∑ i, AutomorphicRepresentationsGL.Lc.twP (z i) (AutomorphicRepresentationsGL.rec' M.pt (Fin (l.m i)) (AutomorphicRepresentationsGL.Ld.pull M.c ((ρ i).loc v))) := by
    rw [hMOD.2.2 r σI]
    refine eqI.trans (Finset.sum_congr rfl fun i _ => hrecP i)
  have e2 : M.par (rec _ r σ') = ∑ i, AutomorphicRepresentationsGL.Lc.twP (z i) (AutomorphicRepresentationsGL.rec' M.pt (Fin (l.m i)) (AutomorphicRepresentationsGL.Ld.pull M.c ((ρ i).loc v))) := by
    have hs := (LocalCorrespondence.dic.sum (lf v) M (Fin l.β.r) l.m U (fun _ => 0) r (rec _ r σ')).1 (by simpa using hsum)
    rw [hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := ((LocalCorrespondence.dic.iso (lf v) M (l.m i)).1 _ _).1 (hU i (τ i) ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩)
    rw [shift_zero, ← hi, hMOD.2.2 _ (τ i)]
    show AutomorphicRepresentationsGL.rec' M.pt (Fin (l.m i)) (AutomorphicRepresentationsGL.Ld.pull M.c (((ρ i).loc v).tw (z i))) = _
    rw [pull_tw M.tp, AutomorphicRepresentationsGL.Lc.rec_tw Wl Lp (M.tp.good (hg i))]
  have hiso : (rec _ r σI).Iso (rec _ r σ') := ((LocalCorrespondence.dic.iso (lf v) M r).1 _ _).2 (e1.trans e2.symm)
  obtain ⟨e, he⟩ := (hL.2.2.inj (lf v) r σI σ').2 hiso
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ParabolicInducedSpace l.β πv z)
  let pr := Submodule.linearProjOfIsCompl _ C hC
  refine ⟨e.toLinearMap ∘ₗ pr, fun F hF h => ?_, fun F hF h0 => ?_⟩
  · have hF' : SymplecticTransfer.rt h F ∈ ParabolicInducedSpace l.β πv z := AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ h F hF
    show e (pr (SymplecticTransfer.rt h F)) = σ'.π h (e (pr F))
    rw [show pr (SymplecticTransfer.rt h F) = ⟨_, hF'⟩ from Submodule.linearProjOfIsCompl_apply_left hC ⟨_, hF'⟩,
      show pr F = ⟨_, hF⟩ from Submodule.linearProjOfIsCompl_apply_left hC ⟨_, hF⟩, he]
    simp only [Units.val_one, MonoidHom.one_apply, one_smul]
    rfl
  · have : pr F = ⟨_, hF⟩ := Submodule.linearProjOfIsCompl_apply_left hC ⟨_, hF⟩
    have h1 : e (pr F) = 0 := h0
    rw [this, LinearEquiv.map_eq_zero_iff] at h1
    exact congrArg Subtype.val h1

end ArtinGaloisProofs.LocalInductionIsomorphism

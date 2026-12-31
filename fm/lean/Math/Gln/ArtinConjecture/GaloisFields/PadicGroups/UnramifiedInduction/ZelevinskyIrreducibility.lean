import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.UnlinkedSegments
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIrreducibility

theorem det_gm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : AdelicSymplecticBasics.Pl K}
    {w : AdelicSymplecticBasics.Pl L} (c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GLv ι v) : (AutomorphicRepresentationsGL.Ld.gm c g).val.det = c g.val.det := by
  simp only [AutomorphicRepresentationsGL.Ld.gm, Matrix.GeneralLinearGroup.map]
  exact (RingHom.map_det (c : AdelicSymplecticBasics.Fv K v →+* AdelicSymplecticBasics.Fv L w) g.val).symm

theorem irr_core {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {N : ℕ} (β : SymplecticTransfer.Blocks N)
    (χ : ∀ i : Fin β.r, LocalCorrespondence.Irr (lf w) 1) (f : ∀ i, β.B i ≃ Fin 1) (s : Fin β.r → ℂ) (hs0 : ∀ i, (s i).re = 0)
    (hs : ∀ i (g : (lf w).G 1) (y : (χ i).V), (χ i).π g y = ((‖g.val.det‖ : ℂ) ^ (s i)) • y) :
    ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (χ i).rp) 0 ≠ ⊥ ∧
      ∀ W ≤ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (χ i).rp) 0, SymplecticTransfer.IsRightInvariantSpace W →
        W = ⊥ ∨ W = ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (f i) (χ i).rp) 0 := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds (lf w)
  have Wl := LocalCoefficients.wlf
  have Lp := LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have g1 : ∀ i, (AutomorphicRepresentationsGL.Ld.pull M.c (χ i).rp).Good := fun i => M.tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good (χ i))
  have gP : ∀ i, (AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f i) (χ i).rp)).Good := fun i =>
    M.tp.good (AutomorphicRepresentationsGL.Lc.good_reidx (f i) (LocalCorrespondence.GenericIrreducibleCharacters.good (χ i)))
  have hiso : ∀ i, AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.Ld.pull M.c (χ i).rp) ((AutomorphicRepresentationsGL.triv _).tw (s i)) := fun i =>
    repIso_triv_twist_of_norm_det_cpow _ (g1 i) (s i) fun g y => by
      show (χ i).π (AutomorphicRepresentationsGL.Ld.gm M.c g) y = _
      rw [hs, det_gm, M.tp.nrm]
  have hrec : ∀ i, AutomorphicRepresentationsGL.rec' M.pt (β.B i)
      ((AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f i) (χ i).rp)).tw ((0 : Fin β.r → ℂ) i)) = {AutomorphicRepresentationsGL.Lc.un M.pt (s i)} := fun i => by
    rw [Pi.zero_apply, AutomorphicComparison.tw_zero, ArtinGaloisProofs.LocalInductionIsomorphism.pull_reidx, AutomorphicRepresentationsGL.Lc.rec_reidx Lp (f i) (g1 i),
      AutomorphicRepresentationsGL.Lc.rec_iso Lp (g1 i) (hiso i), AutomorphicRepresentationsGL.Lc.rec_nu Wl Lp (by simp) (s i)]
  have unl : SymmetricPowerDeduction.Loc.Unlinked (∑ i, AutomorphicRepresentationsGL.rec' M.pt (β.B i)
      ((AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f i) (χ i).rp)).tw ((0 : Fin β.r → ℂ) i))) := by
    refine unlinked_of_exponent_eq_zero _ fun a ha => ?_
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
    rw [hrec i, Multiset.mem_singleton] at hi
    subst hi
    simp [AutomorphicRepresentationsGL.Lc.un, AutomorphicRepresentationsGL.Lc.tw1, hs0 i]
  obtain ⟨hne, hirr, -⟩ := AutomorphicRepresentationsGL.Lc.zelevinsky Wl Lp β (fun i => AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f i) (χ i).rp)) 0 gP unl
  exact ⟨ArtinGaloisProofs.LocalInductionIsomorphism.ne_back M.tp hne, ArtinGaloisProofs.LocalInductionIsomorphism.irr_back M.tp hirr⟩

end ArtinGaloisProofs.UnramifiedIrreducibility

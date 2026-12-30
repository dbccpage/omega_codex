import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.LocalWeilGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField
open ThetaMeasures.Desc.Match

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ThetaMeasures.Desc.match_holds : ThetaMeasures.Desc.Match := by
  intro p _ n ι K _ S ρ a ε r Q u hL hS hr hQ eu hp hunr hfull
  obtain ⟨r1, f, x⟩ := S
  obtain ⟨rfl : r1 = 1, sph⟩ := hS
  have hpu : (p : 𝓞 K) ∉ u.asIdeal := fun h => hp (by simpa [eu] using h)
  have smo := ((ArtinSoluble.L.Fam.LimitFormBaseChange.DiagonalParameters.ins.smo K (f 0).n (f 0).φ (f 0).pos ⟨(f 0).cusp, sph 0⟩).1 a ε r hL u)
  have at_prime : ∀ Q' : Ideal Zb, Q'.IsMaximal → u.asIdeal = Q'.under (𝓞 K) → ∃ (θ : (LocalCorrespondence.lf u).W →* AbsGaloisRat) (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) n)
      (U : LocalCorrespondence.WD (LocalCorrespondence.lf u) (f 0).n), HasFiniteLocalParameter r u (f 0).φ U ∧ U.Unr ∧ (∀ g, IsFrob K Q' g → ∃ w, LocalCorrespondence.LF.deg w = -1 ∧ θ w = g⁻¹) ∧
      ∀ w, LocalCorrespondence.LF.deg w = -1 → (ρ (θ w)).val.charpoly.map ι.toRingHom = (V.ρ w).charpoly ∧
        (V.ρ w).charpoly.roots = (U.ρ w).charpoly.roots.map (((LocalCorrespondence.lf u).q : ℂ) ^ (-(x 0 : ℂ)) * ·) := fun Q' hQ' eu' => by
    obtain ⟨i, θ, iov, img, ine, frob⟩ := exists_local K Q' u eu'
    obtain ⟨V, ⟨U, hU, sum⟩, hl, -⟩ := hfull i iov
    obtain ⟨N0, d0, d1⟩ := wd_unr ι ρ Q' (unrAt_of_same hr hQ hQ' (eu'.symm.trans eu) hunr) img ine (hl hpu)
    obtain ⟨uu, dd⟩ := one_member sum N0 d0
    exact ⟨θ, V, U 0, hU 0, uu, frob, fun w dw => ⟨d1 w dw, dd w dw⟩⟩
  obtain ⟨-, -, U, hU, uu, -, -⟩ := at_prime Q hQ eu
  obtain ⟨Φ, dΦ⟩ := ArtinSoluble.Z.Form.FC.exists_frob (LocalCorrespondence.lf u)
  have const : ∀ w, LocalCorrespondence.LF.deg w = -1 → (U.ρ w).charpoly.roots = (U.ρ Φ).charpoly.roots :=
    fun w dw => congrArg (fun A : LocalCorrespondence.Mat _ => A.charpoly.roots) (unr_const uu (dw.trans dΦ.symm))
  have sat : ArtinGalois.Fam.SatAt u (f 0).φ (U.ρ Φ).charpoly.roots := (smo.2.2 U _ hU).2 ⟨uu, const⟩
  refine ⟨(U.ρ Φ).charpoly.roots.map (fun z => z * ↑(RamanujanSelberg.q u ^ (-x 0))), ⟨fun _ => (U.ρ Φ).charpoly.roots, fun j => ?_, ?_⟩, ?_⟩
  · obtain rfl : j = (0 : Fin 1) := Fin.eq_zero j; exact sat
  · simp
  intro Q' hQ' eu' g hg
  obtain ⟨θ, V, U', hU', -, frob, cp⟩ := at_prime Q' hQ' eu'
  obtain ⟨w, dw, hw⟩ := frob g hg
  obtain ⟨e1, e2⟩ := cp w dw
  rw [hw] at e1
  rw [((smo.2.2 U' _ hU').1 sat).2 w dw] at e2
  rw [show (RamanujanSelberg.q u : ℝ) = ((LocalCorrespondence.lf u).q : ℝ) from rfl, prod_roots (Matrix.charpoly_monic _) e2, ← e1, Polynomial.map_map]
  simp

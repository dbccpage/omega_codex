import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.InducedAxis.InducedCharacter
namespace ArtinSoluble.X.J
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {Bz : Z.Base J.p} (M : G.Model Bz)
  {b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c} (S : ArtinGalois.Fam.Slice G.axis b)

theorem axis_R (hF : Main.FamilyTheorems) (hM : Main.LayerFamilies.AuxiliaryFamilyStatements) (hH : R.Hecke M.Y) {q : Marked J.p} (hw : q.w ∈ M.S.R) (hq : q.IsOver M.S.K) :
    (M.Y.Hplus q * M.Y.Hminus q).map M.Y.axis = (M.Y.ind ⟨q.φ, hq.isFrob.1⟩).charpolyRev := by
  obtain ⟨i, w, τ, Φ, ov, ⟨deg, v, t, f, ⟨g, hg, e⟩, l⟩, blk, -⟩ := M.blocks q hw hq
  replace hg := (M.fits.K g).2 hg
  replace e : g • q.w = Place.ofSeq J.p v := congrArg Marked.w e
  have := Ind.eq_charpolyRev_of_frobenius M hM.weights (G.axis.αR i w Φ _ _ ov (fun n => (deg n).2) blk) (l.mono fun _ h => h.1) (e ▸ Place.isMoving_smul.2 hq.moving)
    (⟨g, hg⟩ * ⟨q.φ, hq.isFrob.1⟩ * ⟨g, hg⟩⁻¹) (by rw [← e]; exact hq.isFrob.smul hg)
  rw [MonoidHom.map_mul, MonoidHom.map_mul, Ind.rev_conj (.refl _) (map_mul_eq_one M.Y.ind (inv_mul_cancel _)), ← Polynomial.map_mul] at this
  refine Polynomial.map_injective _ (Ind.toAxisIwasawa_injective M) (.trans ?_ this)
  rw [Polynomial.map_map, Polynomial.map_map]; exact congrArg (Polynomial.map · _) (RingHom.ext M.axis)

theorem pro_p (hM : Main.LayerFamilies.AuxiliaryFamilyStatements) (j g) (hg : g ∈ M.S.kF) (e : M.S.act g j = j) : (M.Y.ψ j g).1 - 1 ∈ IsLocalRing.maximalIdeal M.Y.O := fun u => by
  obtain ⟨a, ha⟩ := u.exists_right_inv
  refine (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (Ind.psi_small M j g hg e) (show ‖(M.eO a).1‖ ≤ 1 from (M.eO a).2.2)).ne ?_
  rw [← norm_mul, ← Subring.coe_mul, ← M.eO.map_mul, ha, M.eO.map_one, Subring.coe_one, norm_one]

end ArtinSoluble.X.J

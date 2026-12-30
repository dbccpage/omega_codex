import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)

theorem d1_of (d0 : CurvesPositiveChar.D0) (km : Z.TowerLayersStatement) : D1 := by
  intro p hp X N W L s sA md hL pt un hA
  subst hL
  obtain ⟨na, cv, dx, gd⟩ := X.gd
  obtain ⟨-, -, gn, gal, -⟩ := km p X ⊤ (fx (Qb p) X.T.af ⊤) rfl
  have ch := CurvesPositiveChar.d0_chart p X.T.KK X.v X.D (fx (Qb p) X.T.af ⊤) X.odd na cv _ X.x gn gal dx gd
  obtain ⟨y, yW, e⟩ : ∃ y ∈ W.W, y = X.x ∨ y = X.x⁻¹ := (W.W.mem_or_inv_mem X.x).elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  have H := (ch.2 y e).2 W.W pt yW
  have eL := chartLocalRing_eq_Lr ch.1 gd.1.1.1 yW e
  have eA : (W.A : Set X.T.KK) = chartLocalRing (fx (Qb p) X.T.af ⊤) y W.W := hA.trans eL.symm
  obtain ⟨A, s', φ, h1, hv, f1, f2, f3, -, f4⟩ := (d0 p X.T.KK X.v X.D (fx (Qb p) X.T.af ⊤) X.odd na cv _ X.x gn gal dx gd).2 W.W pt s un
  have un' : IsParameterAt (fx (Qb p) X.T.af ⊤) W.W s'.1 := uniformizer_of_abs_sub_lt_one H un (mem_field_of_mem_chartLocalRing (W := W.W) (y := y) (eL.ge (h1.le s'.2))) hv
  obtain ⟨A', s'', h2, dk⟩ := CurveTowers.W.exists_discRing_eq_localRing H eL ⟨A, s', φ, h1, un', f1, f2, f3, f4⟩
  obtain rfl : A' = W.A := SetLike.coe_injective (h2.trans hA.symm)
  have sm := CurveTowers.W.disc_parameter_abv_derivation_eq X.odd na cv gd.1 dk
  have dks : IsDiscParameter₂ X.v X.D (fx (Qb p) X.T.af ⊤) W s :=
    CurveTowers.T.B.disc_reparametrization_holds p _ X.v X.D _ X.odd na cv s'' (CurveTowers.T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (CurveTowers.A.P.k0_tr X.T sm.1.2.2.2.1)) sm.1.2.2.2.1 W s sA dk un
  obtain ⟨xN, ⟨B₀, n1⟩, n2, n3⟩ := md
  have n0 : ∀ c : ℚ_[p], algebraMap (Qb p) X.T.KK (algebraMap _ _ c) ∈ N := fun c => n1.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have yN : y ∈ N := by rcases e with rfl | rfl; exacts [xN, inv_mem xN]
  have AA : ∀ {σ : RingAut X.T.KK}, (∀ a ∈ N, σ a = a) → d1A p (fx (Qb p) X.T.af ⊤) y σ := fun h => d1_A n2 n0 yN h
  refine ⟨(CurveTowers.W.disc_parameter_abv_derivation_eq X.odd na cv gd.1 dks).1, dks, ?_, fun σ fN r => ?_⟩
  · obtain ⟨B, hB⟩ := exists_finset_fixing_maps_chartLocalRing H
    refine ⟨B, fun σ fB => ?_⟩
    have g1 : ∀ a ∈ N, σ.toRingEquiv a = a := fun a h => σ.commutes ⟨a, h⟩
    have g2 : ∀ a ∈ N, σ.symm.toRingEquiv a = a := fun a h => σ.symm.commutes ⟨a, h⟩
    obtain ⟨g, k⟩ := (AA g1).g
    obtain ⟨g', k'⟩ := (AA g2).g
    refine ⟨?_, fun a ha => (AA g1).eq H.todsC (AA g2) (fun a => σ.symm_apply_apply a) ha⟩
    rw [eA]
    exact d1_im (σ := σ.toRingEquiv) (τ := σ.symm.toRingEquiv) (fun a => σ.apply_symm_apply a) (hB _ g k fB) (hB _ g' k' fun a h => by
      conv_lhs => rw [← fB a h]
      exact σ.symm_apply_apply a)
  · have g2 : ∀ a ∈ N, σ.symm a = a := fun a h => by
      conv_lhs => rw [← fN a h]
      exact σ.symm_apply_apply a
    rw [eA]
    refine d1_im (τ := σ.symm) (fun a => σ.apply_symm_apply a) (map_mem_chartLocalRing_of_trivial_on_residues H (AA fN) r) (map_mem_chartLocalRing_of_trivial_on_residues H (AA g2) fun a m a1 => ?_)
    have vb : X.v (σ.symm a) ≤ 1 := ((AA g2).eq H.todsC (AA fN) (fun a => σ.apply_symm_apply a) m).trans_le a1
    have := r _ ((AA g2).L a m) vb
    rwa [σ.apply_symm_apply, X.v.map_sub] at this

end ProPGrothendieck.MotivicMarkedExtensions.T1.D

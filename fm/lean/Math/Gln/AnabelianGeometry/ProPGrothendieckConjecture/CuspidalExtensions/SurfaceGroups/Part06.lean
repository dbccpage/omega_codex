import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.SeparatingCharacter

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem isLocallyConstant_toMultiplicative_toZMod {p : ℕ} [Fact p.Prime] :
    IsLocallyConstant (AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom) := by
  refine isLocallyConstant_of_eq_one_on_nhds_one _ (toAdd ⁻¹' Metric.ball 0 1) (Metric.ball_mem_nhds (0 : ℤ_[p]) one_pos) fun x hx => ?_
  have h : toAdd x ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact mem_ball_zero_iff.1 hx
  exact h

theorem surface_group_lemma_six (hK : SurfaceGroupBasicProperties) (hO : OpenSubgroupCupFormIndex) : ClosedSurfaceGroupTorsionFree := by
  intro p _ g Q _ _ _ S w hw
  obtain ⟨hD, hU, hZ, hF, -⟩ := hK
  obtain ⟨O, hy, -, l, hl, h1, -⟩ := exists_openSubgroup_separating_character hF S.pro (w (ofAdd 1)) 1 ⊥ (by simp) (one_mem _) (by simpa using hw)
  have hO' : ∀ t, w t ∈ O := fun t => by
    have hc : IsClosed ((fun s : ℤ_[p] => w (ofAdd s)) ⁻¹' O) := O.isClosed.preimage (by fun_prop)
    refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun s => w (ofAdd s) ∈ O) (toAdd t) hc fun n => ?_
    have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
    change w (ofAdd (n : ℤ_[p])) ∈ O
    rw [this, map_pow]; exact pow_mem hy n
  obtain ⟨h, T, -⟩ := hO p g Q S O
  have := profinite_openSubgroup O
  obtain ⟨i1, i2, -⟩ := hZ p
  choose σ hσ using ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  obtain ⟨L, ⟨ha, hb, -⟩, -⟩ := hU p (h + 2) 0 O T _ i2 (fun i => ofAdd (σ (toAdd (l (T.a i))))) (fun i => ofAdd (σ (toAdd (l (T.b i)))))
    (fun _ => 1) (relator_eq_one_of_commGroup _ _ _)
  have e1 := closed_surface_locallyConstant_hom_ext hD T ((AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom).comp L.toMonoidHom) l
    (isLocallyConstant_toMultiplicative_toZMod.comp_continuous L.continuous_toFun) hl (fun i => by simp [ha, hσ]) (fun i => by simp [hb, hσ])
  have h2 : toAdd (L ⟨_, hy⟩) ≠ 0 := fun h2 => h1 (by
    rw [← e1]
    have h3 : L ⟨_, hy⟩ = 1 := h2
    simp [h3])
  let w' : Multiplicative ℤ_[p] →ₜ* O := ⟨w.toMonoidHom.codRestrict O hO', w.continuous_toFun.subtype_mk hO'⟩
  refine (injective_iff_map_eq_one w).2 fun t ht => ?_
  have h4 := map_apply_ofAdd_eq_conj_of_one w' (ContinuousMonoidHom.id _) L.toMonoidHom L.continuous_toFun (toAdd (L ⟨_, hy⟩)) 1 (by simp; rfl) (toAdd t)
  have h5 : w' (ofAdd (toAdd t)) = 1 := Subtype.ext ht
  rw [h5, map_one, one_mul, inv_one, mul_one] at h4
  have h6 : toAdd (L ⟨_, hy⟩) * toAdd t = 0 := h4.symm
  exact (mul_eq_zero.1 h6).resolve_left h2
end ProPGrothendieck.CuspidalExtension

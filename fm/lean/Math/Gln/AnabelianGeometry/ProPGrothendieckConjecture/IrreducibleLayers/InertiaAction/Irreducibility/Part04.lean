import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.FrattiniOpen

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open ProPGrothendieck.IR.J2 ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem v0_of (s0 : S0) : V0 := by
  intro p _ g X D hp fr gl
  have hG := fr.2.1
  have hs : ProPGrothendieck.IsProPSurfaceGroup p X.M.S.a X.M.S.b := by
    refine ⟨by have := X.hy; omega, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using X.M.S.one, fun P _ _ hP α β r => ?_⟩
    simpa [funext_iff] using X.M.S.univ P hP α β Fin.elim0 (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using r)
  have n1 : MulAut.conj.range ≤ D.map (KernelConj X.M) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨X.M.j q, hG.2.2.1 q, kernelConj_j_eq_conj X.M q⟩
  have kc : ∀ e, Continuous (KernelConj X.M e) := fun e => continuous_kernelConj_apply X.M continuous_const continuous_id
  have n2 : ∀ k ∈ D.map (KernelConj X.M), Continuous k ∧ ∀ l m : X.F →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ X.M.S.a) (k ∘ X.M.S.b) l m = om p X.M.S.a X.M.S.b l m := by
    rintro _ ⟨e, o, rfl⟩
    exact ⟨kc e, fun l m u v => ((X.M.mark e _ (j_kernelConj X.M e)).2 ⟨l, u⟩ ⟨m, v⟩ (fun i => i.elim0) fun i => i.elim0).trans (by rw [hG.2.2.2 e o, Units.val_one, one_mul]; rfl)⟩
  have eq : cs (D.map (KernelConj X.M)) = kernelConjSet X D := Set.image_image _ _ _
  have : CompactSpace D := isCompact_iff_compactSpace.1 hG.2.1.isCompact
  have ac : ∀ {T}, IR.ForallCompactLayerPair T → ∀ O, IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p (kernelConjSet X D) O → ∃ M h x χ, T p X.F (D.map (KernelConj X.M)) M O O h x χ := fun H O cr ir => by
    obtain ⟨h, x, χ, u⟩ := IR.universalStatement_holds p X.F g _ _ _ hp (fun N o _ => X.M.S.pro ⟨N, o⟩) hs n1 n2 O cr.1
    obtain ⟨M, hM⟩ := IR.exists_subgroup_fixing_additive_homs (p := p) (D.map (KernelConj X.M)) O
    exact ⟨M, h, x, χ, H p X.F g _ _ _ hp (fun N o _ => X.M.S.pro ⟨N, o⟩) hs n1 n2 D ((KernelConj X.M).comp D.subtype) M O O h x χ
      (continuous_kernelConj_apply X.M (continuous_subtype_val.comp continuous_fst) continuous_snd) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]) cr cr le_rfl u hM (eq ▸ ir :)⟩
  obtain ⟨P, o, ph⟩ := exists_isOpen_frattini hs
  have A : ∀ U : OpenSubgroup X.F, ∃ O ≤ U.toSubgroup, IsOpenCharacteristicSubgroup O ∧ IsOpenStableSubgroup X O ∧ LiesInFrattiniSubgroup p O ∧ KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O ∧ CommutatorCharactersIndependent X D O := fun U => by
    obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl (U.toSubgroup ⊓ P) (U.isOpen.inter o)
    have sb : IsOpenStableSubgroup X O := ⟨cr.1, fun e => cr.2 _ (kc e)⟩
    have ph' : LiesInFrattiniSubgroup p O := fun f c => (le.trans inf_le_right).trans (ph f c)
    obtain ⟨_, _, _, _, u⟩ := ac (IR.t2_of IR.completeDVRSeries_holds (IR.r1_of IR.normalSubgroupsSpanEqually_holds IR.b1_holds IR.rk_holds)) O cr ir
    have := s0 p g 0 X D O hp hs.1 hG sb rfl cr ir
    exact ⟨O, le.trans inf_le_left, cr, sb, ph', this.1, this.2 (eq ▸ u ph' :)⟩
  refine ⟨?_, fun V => (A V).imp fun O h => ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩⟩
  obtain ⟨O, -, cr, ir⟩ := exists_irreducible_layer_le gl ⊤ isOpen_univ
  obtain ⟨_, _, _, _, U, u⟩ := ac (IR.smallLayersNoCommutingPowers_of_projective projectivePGroupCommutingPowers_holds) O cr ir
  obtain ⟨O, le, cr, sb, ph, sg, -⟩ := A U
  exact ⟨O, sb, ph, sg, (eq ▸ u O le cr :)⟩
end ProPGrothendieck.IR.LogKillsPowerClasses

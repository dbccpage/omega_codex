import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.PGroupInduction
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_free_main : AbsoluteGrothendieck.ProPTreeDecomposition.FreenessStep p := by
  intro F _ _ _ _ _ _ g a b hP hS G hGc hGo hfd
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.1 hGc.isCompact
  have hPG : ProP p G := proP_subgroup p hP G
  obtain ⟨r, e, hsurj, hinj⟩ := fr_basis p (H := G)
  have hlift : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ z : P,
      (∀ q : P, q * z = z * q) → z ^ p = 1 → ∀ (_ : (Subgroup.zpowers z).Normal)
      (tb : G →* P ⧸ Subgroup.zpowers z), IsLocallyConstant tb →
      ∃ t : G →* P, IsLocallyConstant t ∧ ∀ x, ((t x : P) : P ⧸ Subgroup.zpowers z) = tb x :=
    fun P _ _ hPp z hz hzp hn tb htb => exists_central_lift_of_infinite_index p hP hS G hGc hGo hPp z hz hzp tb htb
  refine ⟨r, fun i => ⟨e i, trivial⟩, fun P _ _ hPp α => ?_⟩
  obtain ⟨t, htl, hta⟩ := fr_core p e hsurj hlift (Nat.card P) P le_rfl hPp α
  refine ⟨t.comp (⊤ : Subgroup G).subtype, ⟨htl.comp_continuous continuous_subtype_val, hta⟩, ?_⟩
  rintro t' ⟨ht'l, ht'a⟩
  have hc : Continuous fun x : G => (⟨x, trivial⟩ : (⊤ : Subgroup G)) :=
    continuous_id.subtype_mk _
  have e1 : t'.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom = t :=
    fr_gen p hPG e hinj _ _ (ht'l.comp_continuous hc) htl (fun i => (ht'a i).trans (hta i).symm)
  ext x
  have hx := DFunLike.congr_fun e1 (x : G)
  have hx' : (Subgroup.topEquiv (G := G)).symm (x : G) = x := Subtype.ext rfl
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx'] at hx
  exact hx
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup

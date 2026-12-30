import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.UniversalNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Main

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.SO.U (FrattiniTowerIntersection FrattiniTowerStep)
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover
section
variable {Φ G M : Type} [Group Φ] [Group G] [TopologicalSpace Φ] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M] (π : Φ →* G) (c : Continuous π)
  {R V : Subgroup G} {U : ℕ → Subgroup G} {χ : G → M} {β : ℕ → G → M}
include c
theorem Hm_comap (h : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn V χ) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (V.comap π) fun z => χ (π z) := ⟨h.1.comp c.continuousOn fun _ => id, fun y a z b => by simp only [map_mul, h.2 _ a _ b]⟩
theorem ext_comap₂ (h : Ext R V χ) : Ext (R.comap π) (V.comap π) fun z => χ (π z) := let ⟨_, a, b⟩ := h; ⟨_, Hm_comap π c a, fun _ m => b _ m⟩
theorem inv_comap (h : Inv R V χ) : Inv (R.comap π) (V.comap π) fun z => χ (π z) := ⟨Hm_comap π c h.1, fun u a r b => by simp only [map_mul, map_inv, h.2 _ a _ b]⟩
theorem fix_comap (f : Fix R U β) : Fix (R.comap π) (fun i => (U i).comap π) fun i z => β i (π z) := fun i y => by simpa only [map_mul, map_inv] using ext_comap₂ π c (f i (π y))
variable (s : Function.Surjective π)
include s
theorem fam_comap (n : R.Normal) (f : Fam R U β) : Fam (R.comap π) (fun i => (U i).comap π) fun i z => β i (π z) :=
  ⟨fun i => inv_comap π c (f.1 i), fun i r m => (f.2 i _ m).trans (ProPGrothendieck.SO.U.corestriction_comap π (fun a _ => s a) fun a _ k w => by
    simpa using (f.1 (i + 1)).2 k⁻¹ (inv_mem w) _ (inv_mul_mul_mem_of_normal n m a)).symm⟩
theorem ext_of_ext_comap [CompactSpace Φ] [T2Space G] (hχ : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn R χ) (h : Ext (R.comap π) (V.comap π) fun z => χ (π z)) : Ext R V χ := by
  obtain ⟨ψ, a, b⟩ := h
  have k0 : ∀ k, π k = 1 → k ∈ V.comap π ∧ ψ k = 0 := fun k e =>
    ⟨show π k ∈ V from e ▸ one_mem V, (b k (show π k ∈ R from e ▸ one_mem R)).trans (by show χ (π k) = 0; rw [e]; exact continuousHomOn_apply_one hχ)⟩
  have iv : ∀ w ∈ V.comap π, ∀ w', π w' = π w → ψ w' = ψ w := fun w m w' e => by
    have q := k0 (w⁻¹ * w') (by rw [map_mul, map_inv, e, inv_mul_cancel])
    have := a.2 w m _ q.1
    rwa [mul_inv_cancel_left, q.2, add_zero] at this
  have sv : ∀ y, π (Function.surjInv s y) = y := Function.surjInv_eq s
  refine ⟨fun y => ψ (Function.surjInv s y), ⟨?_, fun y my z mz => ?_⟩, fun r m => ?_⟩
  · have q : Topology.IsQuotientMap ((V : Set G).restrictPreimage π) := (c.isClosedMap.restrictPreimage _).isQuotientMap c.restrictPreimage
      fun y => let ⟨w, e⟩ := s y.1; ⟨⟨w, show π w ∈ V from e ▸ y.2⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict, q.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 a.1).congr fun w => (iv w.1 w.2 _ (sv _)).symm
  · have my' : Function.surjInv s y ∈ V.comap π := show π _ ∈ V from (sv y).symm ▸ my
    have mz' : Function.surjInv s z ∈ V.comap π := show π _ ∈ V from (sv z).symm ▸ mz
    exact (iv _ (mul_mem my' mz') _ (by rw [map_mul, sv, sv, sv])).trans (a.2 _ my' _ mz')
  · exact (b _ (show π _ ∈ R from (sv r).symm ▸ m)).trans (by show χ (π _) = χ r; rw [sv])
end
theorem exists_freeProP_surjective (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hP : ProP p G)
    (t : Finset G) (d : Dense (Subgroup.closure (t : Set G) : Set G)) :
    ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (_ : MeasureValuedCocycles.Pf Φ) (π : Φ →* G), ProP p Φ ∧ IsFreeProP p (⊤ : Subgroup Φ) ∧ Continuous π ∧ Function.Surjective π := by
  obtain ⟨Φ, i1, i2, i3, i4, i5, i6, xb, hP', hx⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p t.card
  have hU := universalProperty_of_freeSys_equiv p (Equiv.refl (Fin t.card)) (fun i => (xb i : Φ)) hx
  obtain ⟨π, c, e⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_lim p _ 1 hU G hP (fun i => (t.equivFin.symm i : G)) (map_one _)
  refine ⟨Φ, i1, i2, {}, π, hP', ⟨_, xb, hx⟩, c, fun y => ?_⟩
  have hc : IsClosed (π.range : Set G) := by rw [MonoidHom.coe_range]; exact (isCompact_range c).isClosed
  have le : Subgroup.closure (t : Set G) ≤ π.range := (Subgroup.closure_le _).2 fun z hz => ⟨xb (t.equivFin ⟨z, hz⟩), by rw [e]; simp⟩
  have := (d.mono le).closure_eq
  rw [hc.closure_eq] at this
  exact MonoidHom.mem_range.1 (this ▸ Set.mem_univ y : y ∈ (π.range : Set G))
theorem auxiliary_lemma_of : LL := fun p _ Y X O T o dz β fam fix i => by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  obtain ⟨s, ds⟩ := ProPGrothendieck.SO.U.exists_finset_dense_subgroup_closure Y
  obtain ⟨t, dt⟩ := ProPGrothendieck.SO.V.fg_sub ds o
  obtain ⟨Φ, _, _, _, π, h1, h2, c, sj⟩ := exists_freeProP_surjective p (ProPGrothendieck.SO.V.pro_sub (fun N o _ => Y.pro ⟨N, o⟩) O) t dt
  have D := dz Φ (O.subtype.comp π) h1 h2 (continuous_subtype_val.comp c) (by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 sj, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
  have n : ((FrattiniTowerIntersection X O).comap O.subtype).Normal := ⟨fun z m g => Subgroup.mem_iInf.2 fun j => by
    have e : O.map (MulAut.conj (g : Y.Q)).toMonoidHom = O := Subgroup.ext fun y => ⟨by rintro ⟨w, hw, rfl⟩; exact O.mul_mem (O.mul_mem g.2 hw) (O.inv_mem g.2),
      fun hy => ⟨(g : Y.Q)⁻¹ * y * g, O.mul_mem (O.mul_mem (O.inv_mem g.2) hy) g.2, by simp [mul_assoc]⟩⟩
    have q := ProPGrothendieck.SO.U.t0_mp (X := X) o (k := MulAut.conj (g : Y.Q)) (show Continuous fun z => (g : Y.Q) * z * (g : Y.Q)⁻¹ by fun_prop) (T.2 _ ⟨g, rfl⟩) e j
    exact q ▸ ⟨z, Subgroup.mem_iInf.1 m j, rfl⟩⟩
  exact ext_of_ext_comap π c sj (fam.1 i).1 (D _ (fam_comap π c sj n fam) (fix_comap π c fix) i)
end ProPGrothendieck.SO.A

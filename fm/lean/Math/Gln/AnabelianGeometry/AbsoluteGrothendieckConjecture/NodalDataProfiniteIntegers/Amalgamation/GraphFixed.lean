import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.Stabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CurveIsomorphisms.CurveGroupDescriptions

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj Cv FlagAtVertex yAt as_NE as_NE_cyc)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Nod Onto)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape grd conjNormal_map_eq_map_conjNormal fix_ne imageGraph_flagGenerator_eq continuous_ofInjective_vertex)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem am_fix (hCu : Cusp_Cut p) (hCo : Con_Cut) (hCv : Cov_Cut) (hCp : Cpl_Cut p) : Fix_Cut p := by
  intro hR hGd hp Γ k n S B _ _ _ _ _ _ pr y Q E _ _ _ _ _ _ π i t J α β g α' β' x ε h C hS hε hL hG hi hM hc hx
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hG.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hL v).2.2.1
  have hJ := hG.2.2.2.1
  have hic := hG.2.2.1.1
  have hs : ∀ v, Function.Surjective (pr v) := fun v => (hL v).2.2.2.1
  obtain ⟨h1, h2⟩ := hGd k n S (fun v => (pr v).ker) y α β π.ker i t x hS (fun v => (hL v).2.2.2.2.2.2.1)
    hG.2.2.1 hi hx
  obtain ⟨h3, h4, -⟩ := hR hCu hCo hCv hCp hp π.ker k n _ x hS.1 h1 h2
  have key : ∀ (e : E) (b : GraphFlag k n), ∃ γ : B (S.vx b), π (J _ γ) = π e ∧
      PwA (i _ (y _ ⟨b, rfl⟩)) (chF π e) (MulAut.conjNormal (J _ γ) (i _ (y _ ⟨b, rfl⟩))) := fun e b => by
    have := am_loc (hic _) (hs _) (hJ _).2.1 (hJ _).2.2 (hL (S.vx b)).2.2.2.2.2.2.2 e ((S.ev _).symm ⟨b, rfl⟩)
    simpa only [Equiv.apply_symm_apply] using this
  have key2 : ∀ (e : E) (b : GraphFlag k n), ∃ a ∈ ExtensionNormaliser π (i (S.vx b)).range ⊓ ExtensionNormaliser π (Cyc (i _ (y _ ⟨b, rfl⟩))), π a = π e :=
    fun e b => by
      obtain ⟨γ, a1, a2⟩ := key e b
      exact ⟨J _ γ, ⟨fix_ne (hJ _).2.2 γ, (as_NE_cyc _ _).2 (procyclic_eq_of_profinitePow_unit (u := profiniteCyclotomicUnit (π e : padicAbsGaloisGroup p)) a2)⟩, a1⟩
  have h5 : E1 (grd y α β i t).gr = ⊤ := top_le_iff.1 fun e _ => Subgroup.mem_iInf.2 fun b => by
    obtain ⟨a, a1, a2⟩ := key2 e b
    obtain ⟨f, hf, -⟩ := am_onto a2
    rw [← hf]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right f.2) (Subgroup.mem_sup_left a1)
  have h6 := am_ker h3.1
  have h7 : ∀ v, Function.Injective (J v) := fun v => am_inj (hi v) (hJ v).2.1 (hJ v).2.2
  have h8 : ∀ v, (J v).range = VertexStabiliser₂ (grd y α β i t).gr v := fun v => am_rng (hs v) (hJ v).2.1 (hJ v).2.2
    (fun γ => ⟨h5 ▸ Subgroup.mem_top _, fix_ne (hJ v).2.2 γ⟩) (h6 v)
  refine ⟨⟨(hL 0).2.1, hG.1, hG.2.1, hS.1, am_cnt hS hc, hM, marking_of_exists_pow_conj fun e j => ?_⟩,
    ⟨h1, h4, hc, h2, h3.1, fun e b => ?_, by rw [h5]; exact isOpen_univ, by rw [h5]; infer_instance,
      fun v => ⟨?_, h6 v⟩, fun v => ?_⟩, h5, fun v => ⟨h7 v, h8 v⟩⟩
  · obtain ⟨γ, a1, a2⟩ := key e (Sum.inr j)
    obtain ⟨f, -, hf⟩ := am_onto a1
    obtain ⟨c, hc⟩ := isConj_iff.1 (hx j)
    have a3 := profinitePow_conj c a2
    rw [← hf] at a3
    refine ⟨c * f⁻¹ * (MulAut.conjNormal e c)⁻¹, ?_⟩
    rw [← hc, map_mul, map_mul, map_inv]
    convert a3 using 1
    group
  · obtain ⟨a, a1, a2⟩ := key2 e b
    obtain ⟨f, -, hf⟩ := am_onto a2
    exact ⟨b, f, fun d => by rw [hf]; exact (as_NE _ _).1 a1.1 d, fun d => by rw [hf]; exact (as_NE _ _).1 a1.2 d⟩
  · rw [h5, ← h8]
    refine le_antisymm (Subgroup.map_mono le_top) ?_
    rintro _ ⟨e, -, rfl⟩
    obtain ⟨γ, hγ⟩ := hs v (π e)
    exact ⟨J v γ, ⟨γ, rfl⟩, ((hJ v).2.1 γ).trans hγ⟩
  · exact am_quot (G := (grd y α β i t).gr) (i v).rangeRestrict (continuous_ofInjective_vertex (hic v) (hi v))
      (MonoidHom.ofInjective (hi v)).bijective (hJ v).1 (h7 v) (h8 v) (hJ v).2.1 (hJ v).2.2
      (fun j => Subtype.ext (imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _).symm)
      (isQuotient_of_maximalUnramifiedTower (S.ev v) (hL v).1 (hs v) (fun _ => rfl) (fun e he => ⟨⟨e, he⟩, rfl⟩) hε)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups

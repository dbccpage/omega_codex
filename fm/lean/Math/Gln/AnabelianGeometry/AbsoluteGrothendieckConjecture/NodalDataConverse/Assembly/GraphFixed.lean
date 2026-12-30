import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.ImageGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MaximalProcyclic

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem conjNormal_map_eq_map_conjNormal {Γ : Subgroup (padicAbsGaloisGroup p)} {B E : Type} [Group B] [Group E] {pr : B →* Γ} {π : E →* Γ}
    {i : pr.ker →* π.ker} {J : B →* E} (h : ∀ d : pr.ker, J d = i d) (γ : B) (d : pr.ker) :
    MulAut.conjNormal (J γ) (i d) = i (MulAut.conjNormal γ d) := Subtype.ext (by
  rw [MulAut.conjNormal_apply, ← h, ← h, MulAut.conjNormal_apply, map_mul, map_mul, map_inv])

theorem fix_ne {Γ : Subgroup (padicAbsGaloisGroup p)} {B E : Type} [Group B] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {pr : B →* Γ} {π : E →* Γ}
    {i : pr.ker →* π.ker} {J : B →* E} (h : ∀ d : pr.ker, J d = i d) (γ : B) : J γ ∈ ExtensionNormaliser π i.range := by
  rw [as_NE]
  refine fun d => ⟨?_, fun ⟨c, hc⟩ => ⟨MulAut.conjNormal γ⁻¹ c, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, (conjNormal_map_eq_map_conjNormal h γ c).symm⟩
  · rw [← conjNormal_map_eq_map_conjNormal h, hc, map_inv, map_inv]
    exact (MulAut.conjNormal (J γ)).symm_apply_apply d

theorem fix_main : Fix_Cut p := by
  classical
  intro hp Γ k n S B _ _ _ _ _ _ pr y Q E _ _ _ _ _ _ π i t J α β g α' β' x hH hG hi
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hG.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hH v).1.2.1
  have hJ := hG.2.2.2.2.1
  have hic := hG.2.2.2.1.1
  refine ⟨?_, fun v γ => fix_ne (hJ v).2.2 γ, fun v c hc hcu ⟨T, hT⟩ => ?_⟩
  · refine top_le_iff.1 fun e _ => Subgroup.mem_iInf.2 fun b => ?_
    obtain ⟨γ0, h0⟩ := (hH (S.vx b)).1.2.2.1 (π e)
    obtain ⟨u, hu, hu1, hu2⟩ := (hH (S.vx b)).1.2.2.2.2.2.1 ((S.ev _).symm ⟨b, rfl⟩)
    obtain ⟨s, hs⟩ := hu2 γ0
    simp only [Equiv.apply_symm_apply] at hu1 hs
    have h1 : IsPadicPower₄ p (y _ ⟨b, rfl⟩) (padicCyclotomicChar (pr _ γ0 : padicAbsGaloisGroup p) : ℤ_[p]ˣ)
        (MulAut.conjNormal ((s : B _)⁻¹ * γ0) (y _ ⟨b, rfl⟩)) := ⟨u, hu, hu1, Subtype.ext (by
      rw [MulAut.conjNormal_apply, show ∀ a c d : B (S.vx b), a⁻¹ * c * d * (a⁻¹ * c)⁻¹ = a⁻¹ * (c * d * c⁻¹) * a from
        fun a c d => by group, hs]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group)⟩
    have h2 : J _ ((s : B _)⁻¹ * γ0) ∈ ExtensionNormaliser π (Cyc (i _ (y _ ⟨b, rfl⟩))) := by
      rw [as_NE_cyc, conjNormal_map_eq_map_conjNormal (hJ _).2.2]
      exact cyc_eq_of_padicPower_unit (padicPower_map _ (hic _) h1)
    have h3 : e * (J _ ((s : B _)⁻¹ * γ0))⁻¹ ∈ π.ker := by
      have q : pr (S.vx b) s = 1 := s.2
      rw [MonoidHom.mem_ker, map_mul, map_inv, (hJ _).2.1, map_mul, map_inv, q, h0]
      group
    rw [← inv_mul_cancel_right e (J _ ((s : B _)⁻¹ * γ0))]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right h3)
      (Subgroup.mem_sup_left ⟨fix_ne (hJ _).2.2 _, h2⟩)
  · let φ := (MonoidHom.ofInjective (hi v)).symm
    have hφ : Continuous φ := continuous_ofInjective_vertex_symm (hic v) (hi v)
    have hφ' : Continuous φ.symm := continuous_ofInjective_vertex (hic v) (hi v)
    have : CompactSpace (i v).range := isCompact_iff_compactSpace.1 (isCompact_range (hic v))
    refine (hH v).2 (φ c) (as_max φ hφ hc) (fun ⟨j, s, hs⟩ => hcu ⟨j, φ.symm s, ?_⟩)
      ⟨T.image φ, fun γ c' hc' => ?_⟩
    · have := grp_map_mem φ.symm.toMonoidHom hφ' hs
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv] at this
      rw [show φ.symm (φ c) = c from φ.symm_apply_apply c] at this
      exact this
    · obtain ⟨w, hw, hw1⟩ := hT (J v γ) (fix_ne (hJ v).2.2 γ) (φ.symm c') (by
        have e1 : ((c : π.ker) : E) = J v (φ c) := by
          rw [(hJ v).2.2]
          exact congrArg (fun z : (i v).range => ((z : π.ker) : E)) (φ.symm_apply_apply c).symm
        rw [e1, ← map_inv, ← map_mul, ← map_mul, ← hc', (hJ v).2.2]
        rfl)
      refine ⟨φ w, Finset.mem_image_of_mem _ hw, ?_⟩
      have := conjCyc_map_of_continuous₂ φ.toMonoidHom hφ hw1
      simpa using this

end
end AbsoluteGrothendieck.NodalDataConverse

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Amalgamation.MarkingsAsPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.EdgelessCase.ExtensionTransport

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

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {π : E →* Γ}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem am_onto {e a : E} (h : π a = π e) : ∃ f : π.ker, (f : E) * a = e ∧
    ∀ d : π.ker, f⁻¹ * MulAut.conjNormal e d * f = MulAut.conjNormal a d := by
  refine ⟨⟨e * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩, inv_mul_cancel_right e a,
    fun d => Subtype.ext ?_⟩
  simp [mul_assoc]

theorem am_ker {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n} (hR : NoInclusionsBetweenVertexGroups G.D) (v : Fin (G.r + 1)) :
    VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype := by
  refine le_antisymm (fun a ha => ?_) ?_
  · refine ⟨⟨a, ha.2⟩, ?_, rfl⟩
    have := (hR v v (⟨a, ha.2⟩ : π.ker)⁻¹ fun d hd => by
      rw [inv_inv]
      exact ((as_NE _ _).1 ha.1.2 d).1 hd).2
    exact inv_mem_iff.1 this
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨(inc G v ⟨d, hd⟩).2, d.2⟩

variable {B : Type} [Group B] {pr : B →* Γ} {i : pr.ker →* π.ker} {J : B →* E}

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem am_inj (hi : Function.Injective i) (h1 : ∀ γ : B, π (J γ) = pr γ) (h2 : ∀ d : pr.ker, J d = i d) :
    Function.Injective J := (injective_iff_map_eq_one _).2 fun γ e1 => by
  have e2 : γ ∈ pr.ker := by rw [MonoidHom.mem_ker, ← h1, e1, map_one]
  have e3 : i ⟨γ, e2⟩ = i 1 := Subtype.ext (by rw [← h2, map_one]; exact e1)
  exact congrArg Subtype.val (hi e3)

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem am_rng (hs : Function.Surjective pr) (h1 : ∀ γ : B, π (J γ) = pr γ) (h2 : ∀ d : pr.ker, J d = i d)
    {A : Subgroup E} (hA : ∀ γ : B, J γ ∈ A) (hk : A ⊓ π.ker = i.range.map π.ker.subtype) : J.range = A := by
  refine le_antisymm (fun _ ⟨γ, h⟩ => h ▸ hA γ) fun a ha => ?_
  obtain ⟨γ, hγ⟩ := hs (π a)
  have e1 : a * (J γ)⁻¹ ∈ A ⊓ π.ker := Subgroup.mem_inf.2 ⟨A.mul_mem ha (A.inv_mem (hA γ)), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hγ, mul_inv_cancel]⟩
  rw [hk] at e1
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := e1
  exact ⟨d * γ, by rw [map_mul, h2, show ((i d : π.ker) : E) = _ from hd, inv_mul_cancel_right]⟩

theorem am_quot [T2Space E] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n}
    {v : Fin (G.r + 1)} (κ : pr.ker →* G.D v) (hκ : Continuous κ) (hb : Function.Bijective κ) (hJ : Continuous J)
    (hj : Function.Injective J) (hr : J.range = VertexStabiliser₂ G v) (h1 : ∀ γ : B, π (J γ) = pr γ)
    (h2 : ∀ d : pr.ker, J d = (κ d : π.ker)) {x : Fin (G.nv v) → pr.ker} (hx : ∀ j, κ (x j) = ProfiniteNodalTheorem.yG G v j) {g : ℕ}
    (h : IsQuotE p pr.ker.subtype pr x g True) : IsQuotE p (inc G v) (ProfiniteNodalTheorem.prV G v) (ProfiniteNodalTheorem.yG G v) g True := by
  let Θ : B ≃* VertexStabiliser₂ G v := (MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hr)
  have hΘ : ∀ γ : B, (Θ γ : E) = J γ := fun _ => rfl
  have hc : Continuous Θ.symm :=
    (show Continuous Θ.toEquiv from hJ.subtype_mk _).continuous_symm_of_equiv_compact_to_t2
  refine ProfiniteNodalTheorem.EdgelessGraphOfGroups.auxiliary_structure_property (Γ' := (prj π (VertexStabiliser₂ G v)).range) (fun _ ⟨a, ha⟩ => ha ▸ (π a).2) κ hκ hb Θ.symm.toMonoidHom hc
    Θ.symm.bijective (fun d => Θ.symm_apply_eq.2 (Subtype.ext (h2 d).symm)) (fun e => ?_) (Equiv.refl _)
    (fun j => hx j ▸ IsConj.refl _) h
  obtain ⟨γ, rfl⟩ := Θ.surjective e
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, ← h1]
  rfl

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
